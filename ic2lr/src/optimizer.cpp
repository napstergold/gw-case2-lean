// Adapted from the manuscript's support-reduction and profile simulations.
// All intervals are (lo, hi] on ranks 1,...,m, with rank zero a sentinel.
#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <vector>

#define R_NO_REMAP
#include <R.h>
#include <Rinternals.h>
#include <R_ext/Rdynload.h>
#include <R_ext/Visibility.h>

namespace {

using Real = long double;
using Vector = std::vector<Real>;
constexpr Real infinity = std::numeric_limits<Real>::infinity();

struct Cell {
    int lo;
    int hi;

    bool contains(int rank) const { return lo < rank && rank <= hi; }
};

struct Fit {
    const std::vector<Cell>& cells;
    int m;
    int split;
    Real left_total;
    Real right_total;
    std::vector<int> support;
    std::vector<int> index;
    Vector level;
    Vector cdf;
    Vector probability;
    Vector score;
    Real loglik = -infinity;
    Real gap = infinity;

    Fit(const std::vector<Cell>& rows, int ranks, int pin, Real value)
        : cells(rows), m(ranks), split(pin ? pin : ranks),
          left_total(pin ? value : 1), right_total(1 - left_total) {}

    bool active(int rank) const {
        return rank <= split ? left_total > 0 : right_total > 0;
    }

    void index_face() {
        index.assign(m + 1, 0);
        int j = 0;
        for (int rank = 1; rank <= m; ++rank) {
            if (j < int(support.size()) && support[j] == rank) ++j;
            index[rank] = j;
        }
    }

    // Normalize each side independently and use the exact pin as its end level.
    void make_face(const Vector& mass) {
        support.clear();
        level.assign(1, 0);
        auto append = [&](int first, int last, Real base, Real total, Real end) {
            if (total == 0) return;
            Real sum = 0;
            int last_atom = 0;
            for (int j = first; j <= last; ++j) {
                if (mass[j] > 0) {
                    sum += mass[j];
                    last_atom = j;
                }
            }
            if (last_atom == 0) {
                support.push_back(last);
                level.push_back(end);
                return;
            }
            Real cumulative = 0;
            for (int j = first; j <= last_atom; ++j) {
                if (mass[j] <= 0) continue;
                cumulative += mass[j];
                Real next = j == last_atom ? end : base + total * (cumulative / sum);
                if (next <= level.back()) continue;
                support.push_back(j);
                level.push_back(next);
            }
        };
        append(1, split, 0, left_total, left_total);
        append(split + 1, m, left_total, right_total, 1);
        index_face();
    }

    Vector masses() const {
        Vector result(m + 1);
        for (size_t j = 0; j < support.size(); ++j) {
            result[support[j]] = level[j + 1] - level[j];
        }
        return result;
    }

    bool feasible() const {
        for (const auto& cell : cells) {
            if (level[index[cell.hi]] <= level[index[cell.lo]]) return false;
        }
        return true;
    }

    bool initialize(const double* warm) {
        if (warm) {
            Vector mass(m + 1);
            Real previous = 0;
            for (int j = 1; j <= m; ++j) {
                if (active(j)) mass[j] = warm[j - 1] - previous;
                previous = warm[j - 1];
            }
            make_face(mass);
            if (feasible()) return true;
        }

        // Greedily stab the observed intervals on the allowed ranks, then
        // weight the seed atoms by how many cells use them.
        int first = left_total > 0 ? 1 : split + 1;
        int last = right_total > 0 ? m : split;
        std::vector<Cell> ordered;
        ordered.reserve(cells.size());
        for (auto cell : cells) {
            cell.lo = std::max(cell.lo, first - 1);
            cell.hi = std::min(cell.hi, last);
            if (cell.lo >= cell.hi) return false;
            ordered.push_back(cell);
        }
        std::sort(ordered.begin(), ordered.end(), [](Cell a, Cell b) {
            return a.hi < b.hi;
        });
        Vector mass(m + 1);
        int atom = 0;
        for (const auto& cell : ordered) {
            if (atom <= cell.lo) atom = cell.hi;
            ++mass[atom];
        }
        make_face(mass);
        if (!feasible()) throw std::runtime_error("Cannot represent a feasible fit at this level.");
        return true;
    }

    void certificate() {
        cdf.resize(m + 1);
        for (int j = 0; j <= m; ++j) cdf[j] = level[index[j]];
        probability.resize(cells.size());
        score.assign(m + 2, 0);
        loglik = 0;
        for (size_t i = 0; i < cells.size(); ++i) {
            const auto& cell = cells[i];
            Real q = cdf[cell.hi] - cdf[cell.lo];
            Real reciprocal = 1 / q;
            if (q <= 0 || !std::isfinite(reciprocal)) {
                throw std::runtime_error("Occupied-cell probability exceeds numerical resolution.");
            }
            probability[i] = q;
            loglik += std::log(q);
            score[cell.lo + 1] += reciprocal;
            score[cell.hi + 1] -= reciprocal;
        }
        for (int j = 1; j <= m; ++j) score[j] += score[j - 1];

        // log(x) <= x - 1 gives the global support-reduction gap. The linear
        // bound is maximized by putting each side's prescribed mass on its
        // highest-scoring atom. This evaluation uses floating-point arithmetic.
        Real upper = 0;
        if (left_total > 0) upper += left_total * best_score(1, split);
        if (right_total > 0) upper += right_total * best_score(split + 1, m);
        Real guard = 64 * std::numeric_limits<double>::epsilon() * (cells.size() + upper);
        gap = std::max(Real(0), upper - cells.size()) + guard;
    }

    Real best_score(int first, int last) const {
        return *std::max_element(score.begin() + first, score.begin() + last + 1);
    }

    // Newton on the occupied support, with fixed cumulative levels at the
    // endpoints and the pin. Each row adds an edge to the likelihood Hessian.
    void optimize_face(Real tolerance) {
        for (int iteration = 0; iteration < 40; ++iteration) {
            int count = int(support.size());
            int pinned = index[split];
            std::vector<int> variable(count + 1, -1);
            int k = 0;
            for (int j = 1; j < count; ++j) {
                if (j != pinned) variable[j] = k++;
            }
            // Bound dense Newton work on large faces. Vertex transfers still
            // use linear memory and can reach the same global gap.
            if (k == 0 || k > 160) return;
            Vector matrix(k * k), gradient(k);
            for (const auto& cell : cells) {
                int a = variable[index[cell.lo]];
                int b = variable[index[cell.hi]];
                Real inv = 1 / (level[index[cell.hi]] - level[index[cell.lo]]);
                Real weight = inv * inv;
                if (a == b) continue;
                if (a >= 0) {
                    gradient[a] -= inv;
                    matrix[a * k + a] += weight;
                }
                if (b >= 0) {
                    gradient[b] += inv;
                    matrix[b * k + b] += weight;
                }
                if (a >= 0 && b >= 0) matrix[b * k + a] -= weight;
            }
            Real largest = 0;
            Real scaled_gradient = 0;
            for (int j = 1; j < count; ++j) {
                int h = variable[j];
                if (h < 0) continue;
                largest = std::max(largest, matrix[h * k + h]);
                Real side_total = j < pinned ? left_total : right_total;
                scaled_gradient = std::max(scaled_gradient, side_total * std::abs(gradient[h]));
            }
            if (scaled_gradient <= tolerance / 8 || !std::isfinite(largest)) return;
            // A face can contain directions that leave all observed
            // probabilities unchanged. Regularize those directions only.
            for (int h = 0; h < k; ++h) {
                Real& diagonal = matrix[h * k + h];
                diagonal += 16 * std::numeric_limits<Real>::epsilon() * std::max(Real(1), diagonal);
            }
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j <= i; ++j) {
                    Real& entry = matrix[i * k + j];
                    for (int h = 0; h < j; ++h) {
                        entry -= matrix[i * k + h] * matrix[j * k + h];
                    }
                    if (i == j) {
                        if (!(entry > 0)) return;
                        entry = std::sqrt(entry);
                    } else {
                        entry /= matrix[j * k + j];
                    }
                }
            }
            Vector step = gradient;
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < i; ++j) step[i] -= matrix[i * k + j] * step[j];
                step[i] /= matrix[i * k + i];
            }
            for (int i = k - 1; i >= 0; --i) {
                for (int j = i + 1; j < k; ++j) step[i] -= matrix[j * k + i] * step[j];
                step[i] /= matrix[i * k + i];
            }
            Vector direction(count + 1);
            Real slope = 0;
            for (int j = 1; j < count; ++j) {
                if (variable[j] < 0) continue;
                direction[j] = step[variable[j]];
                slope += direction[j] * gradient[variable[j]];
            }
            if (!(slope > 0) || !std::isfinite(slope)) return;

            Real alpha = 1;
            for (int j = 1; j <= count; ++j) {
                Real decrease = direction[j - 1] - direction[j];
                if (decrease > 0) {
                    alpha = std::min(alpha, (level[j] - level[j - 1]) / decrease);
                }
            }
            Vector next(level.size());
            for (; alpha > 1e-14; alpha *= 0.5) {
                for (int j = 0; j <= count; ++j) next[j] = level[j] + alpha * direction[j];
                if (!std::is_sorted(next.begin(), next.end())) continue;
                Real improvement = 0;
                for (const auto& cell : cells) {
                    int a = index[cell.lo], b = index[cell.hi];
                    Real q = next[b] - next[a];
                    if (q <= 0) {
                        improvement = -infinity;
                        break;
                    }
                    Real p = level[b] - level[a];
                    improvement += std::log1p((q - p) / p);
                }
                if (improvement >= 0.01 * alpha * slope) break;
            }
            if (alpha <= 1e-14) return;
            level.swap(next);
            if (std::adjacent_find(level.begin(), level.end()) != level.end()) {
                make_face(masses());
            }
        }
    }

    bool exchange() {
        // Choose an improving transfer within one side. The segment optimum
        // is found from the monotone directional derivative.
        int gain = 0, lose = 0;
        Real potential = 0;
        Vector mass = masses();
        auto consider = [&](int first, int last) {
            int high = int(std::max_element(score.begin() + first, score.begin() + last + 1)
                           - score.begin());
            for (int j : support) {
                if (j < first || j > last) continue;
                Real improvement = mass[j] * (score[high] - score[j]);
                if (improvement > potential) {
                    gain = high;
                    lose = j;
                    potential = improvement;
                }
            }
        };
        if (left_total > 0) consider(1, split);
        if (right_total > 0) consider(split + 1, m);
        if (potential == 0) return false;

        Vector increase, decrease;
        for (size_t i = 0; i < cells.size(); ++i) {
            bool add = cells[i].contains(gain);
            bool remove = cells[i].contains(lose);
            if (add && !remove) increase.push_back(probability[i]);
            if (remove && !add) decrease.push_back(probability[i]);
        }
        auto derivative = [&](Real shift) {
            Real sum = 0;
            for (Real q : increase) sum += 1 / (q + shift);
            for (Real q : decrease) {
                if (q <= shift) return -infinity;
                sum -= 1 / (q - shift);
            }
            return sum;
        };
        if (!(derivative(0) > 0)) return false;
        Real lo = 0, hi = mass[lose];
        Real shift = hi;
        if (derivative(hi) < 0) {
            for (int j = 0; j < 48; ++j) {
                Real middle = (lo + hi) / 2;
                if (derivative(middle) > 0) lo = middle;
                else hi = middle;
            }
            shift = (lo + hi) / 2;
        }
        if (shift == 0) return false;
        auto previous = level;
        auto previous_support = support;
        mass[gain] += shift;
        mass[lose] -= shift;
        make_face(mass);
        if (feasible() && (level != previous || support != previous_support)) return true;
        level.swap(previous);
        support.swap(previous_support);
        index_face();
        return false;
    }

    bool decision(const double* free_cdf, Real free_gap, Real cutoff) const {
        if (!free_cdf || !std::isfinite(cutoff)) return false;
        Real lr = 0;
        for (size_t i = 0; i < cells.size(); ++i) {
            const auto& cell = cells[i];
            Real p = free_cdf[cell.hi - 1] - (cell.lo == 0 ? 0 : free_cdf[cell.lo - 1]);
            Real q = probability[i];
            if (std::abs(p - q) <= q / 2) lr += std::log1p((p - q) / q);
            else lr += std::log(p) - std::log(q);
        }
        lr *= 2;
        Real guard = 256 * std::numeric_limits<double>::epsilon() * (cells.size() + std::abs(lr));
        return lr + 2 * free_gap + guard <= cutoff || lr - 2 * gap - guard > cutoff;
    }

    void solve(Real tolerance, int limit, const double* warm, Real free_gap, Real cutoff) {
        if (!initialize(warm)) return;
        for (int iteration = 0; ; ++iteration) {
            certificate();
            if (gap <= tolerance || decision(warm, free_gap, cutoff)) return;
            optimize_face(tolerance);
            certificate();
            if (gap <= tolerance || decision(warm, free_gap, cutoff) ||
                iteration >= limit || !exchange()) return;
        }
    }
};

SEXP result(const Fit& fit) {
    bool feasible = std::isfinite(fit.loglik);
    SEXP ans = PROTECT(Rf_allocVector(VECSXP, 4));
    SEXP names = PROTECT(Rf_allocVector(STRSXP, 4));
    const char* fields[] = {"cdf", "probability", "loglik", "gap"};
    for (int i = 0; i < 4; ++i) SET_STRING_ELT(names, i, Rf_mkChar(fields[i]));
    Rf_setAttrib(ans, R_NamesSymbol, names);
    SEXP cdf = PROTECT(Rf_allocVector(REALSXP, feasible ? fit.m : 0));
    SEXP prob = PROTECT(Rf_allocVector(REALSXP, fit.probability.size()));
    if (feasible) {
        for (int j = 1; j <= fit.m; ++j) REAL(cdf)[j - 1] = double(fit.cdf[j]);
        for (size_t i = 0; i < fit.probability.size(); ++i) REAL(prob)[i] = double(fit.probability[i]);
    }
    SET_VECTOR_ELT(ans, 0, cdf);
    SET_VECTOR_ELT(ans, 1, prob);
    SET_VECTOR_ELT(ans, 2, Rf_ScalarReal(double(fit.loglik)));
    SET_VECTOR_ELT(ans, 3, Rf_ScalarReal(double(fit.gap)));
    UNPROTECT(4);
    return ans;
}

SEXP ic2_optimize(SEXP lo, SEXP hi, SEXP ranks, SEXP pin, SEXP level,
                 SEXP tolerance, SEXP limit, SEXP warm, SEXP free_gap, SEXP cutoff) {
    try {
        int m = Rf_asInteger(ranks);
        int split = Rf_asInteger(pin);
        std::vector<Cell> cells;
        cells.reserve(Rf_xlength(lo));
        for (R_xlen_t i = 0; i < Rf_xlength(lo); ++i) {
            cells.push_back({INTEGER(lo)[i], INTEGER(hi)[i]});
        }
        Fit fit(cells, m, split, Rf_asReal(level));
        fit.solve(Rf_asReal(tolerance), Rf_asInteger(limit),
                  Rf_xlength(warm) ? REAL(warm) : nullptr,
                  Rf_asReal(free_gap), Rf_asReal(cutoff));
        return result(fit);
    } catch (const std::exception& error) {
        Rf_error("%s", error.what());
    }
}

const R_CallMethodDef calls[] = {
    {"ic2_optimize", reinterpret_cast<DL_FUNC>(&ic2_optimize), 10},
    {nullptr, nullptr, 0}
};

} // namespace

extern "C" void attribute_visible R_init_ic2lr(DllInfo* info) {
    R_registerRoutines(info, nullptr, calls, nullptr, nullptr);
    R_useDynamicSymbols(info, FALSE);
    R_forceSymbols(info, TRUE);
}
