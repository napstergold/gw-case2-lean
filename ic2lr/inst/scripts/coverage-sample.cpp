// Materialize one accepted and one rejected sample per manuscript panel.
// Match the manuscript sampler's random engine, uniform conversion and draw order.
#include <cmath>
#include <iomanip>
#include <initializer_list>
#include <iostream>
#include <random>
#include <utility>

int main() {
    std::cout << std::setprecision(17) << "n,seed,u,v,status\n";
    for (auto sample : {std::pair{400, 74001000}, {400, 74001030},
                        {2000, 74002000}, {2000, 74002017},
                        {10000, 48100001}, {10000, 48100017}}) {
        auto [n, seed] = sample;
        std::mt19937_64 rng(seed);
        auto uniform = [&] { return std::ldexp(double(rng() >> 11), -53); };
        for (int i = 0; i < n; ++i) {
            double u = uniform(), v = uniform(), x = uniform();
            if (u > v) std::swap(u, v);
            std::cout << n << ',' << seed << ',' << u << ',' << v << ','
                      << (int(x > u) + int(x > v)) << '\n';
        }
    }
}
