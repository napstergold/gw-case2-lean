#' Banerjee-Wellner likelihood-ratio critical values
#'
#' Look up the Monte Carlo quantiles of the Banerjee-Wellner pivotal law.
#' Only levels in the published table are supported. A numerical cutoff can
#' also be supplied directly to `ic2_ci()`.
#'
#' @param conf.level Numeric vector of tabulated probabilities. The available
#'   levels are 0.05 through 0.95 in steps of 0.05 and 0.99.
#' @return The corresponding numerical critical values.
#' @references Banerjee, M. and Wellner, J. A. (2005). Score Statistics
#'   for Current Status Data: Comparisons with Likelihood Ratio and Wald
#'   Statistics, Table 1 (column D). <https://doi.org/10.2202/1557-4679.1001>.
#' @examples
#' ic2_critical_value(c(0.90, 0.95, 0.99))
#' @export
ic2_critical_value <- function(conf.level = 0.95) {
    tab <- utils::read.csv(system.file("extdata", "lr-quantiles.csv", package = "ic2lr",
                                       mustWork = TRUE))
    if (!numeric_vector(conf.level) || any(!is.finite(conf.level))) {
        stop("conf.level must contain finite tabulated probabilities.", call. = FALSE)
    }
    index <- match(round(conf.level, 12), tab$probability)
    if (anyNA(index)) {
        stop("conf.level must use tabulated probabilities.", call. = FALSE)
    }
    tab$critical_value[index]
}

#' Pointwise profile likelihood for a CDF level
#'
#' The likelihood-ratio statistic is twice the free minus the pinned total
#' log likelihood. The pinned fit is over all CDFs satisfying
#' `F(target) = level`. An off-grid target splits the corresponding cell.
#' The profile has zero likelihood when the constraint makes any observed
#' interval impossible.
#'
#' @param fit An object returned by `ic2_fit()`.
#' @param level Numeric scalar in `[0, 1]`.
#' @param target Finite target time. If it differs from the original target,
#'   a new free fit is constructed on the corresponding augmented grid.
#' @param cutoff Optional positive likelihood-ratio cutoff. The pinned solver
#'   may stop early once the numerical bounds determine the decision.
#' @return A list containing the iterate statistic, numerical `lower` and
#'   `upper` bounds for the optimized statistic, the feasible pinned `fit`
#'   (or `NULL` if impossible), and `accepted` (a logical decision or `NA`).
#'   With a cutoff, the iterate statistic itself can be inaccurate when the
#'   bound already decides acceptance. Use the bounds for comparisons.
#' @seealso \code{\link{ic2_ci}()}
#' @examples
#' fit <- ic2_fit(ic2_case2(c(1, 2, 3), c(4, 5, 6), 0:2), target = 3)
#' ic2_lr(fit, 0.4)$statistic
#' @export
ic2_lr <- function(fit, level, target = fit$target, cutoff = NULL) {
    fit <- fit_at_target(fit, target)
    if (!finite_scalar(level) || level < 0 || level > 1) {
        stop("level must be a number in [0, 1].", call. = FALSE)
    }
    if (!is.null(cutoff)) validate_cutoff(cutoff)
    profile_lr(fit, level, cutoff)
}

fit_at_target <- function(fit, target) {
    if (!inherits(fit, "ic2lr_fit") || !is.null(fit$pinned_level)) {
        stop("fit must be an unconstrained fit from ic2_fit().", call. = FALSE)
    }
    if (!finite_scalar(target)) stop("Supply a finite target.", call. = FALSE)
    if (is.null(fit$target) || target != fit$target) {
        return(ic2_fit(fit$cells, target, fit$upper, fit$opt_tol, fit$max_iter))
    }
    fit
}

validate_cutoff <- function(cutoff) {
    if (!finite_scalar(cutoff) || cutoff <= 0) {
        stop("cutoff must be a positive finite number.", call. = FALSE)
    }
}

profile_lr <- function(fit, level, cutoff) {
    pin <- match(fit$target, fit$time)
    result <- optimize_fit(fit, pin, level, fit$cdf,
                           if (is.null(cutoff)) Inf else cutoff)
    if (!is.finite(result$loglik)) {
        return(list(statistic = Inf, lower = Inf, upper = Inf, fit = NULL,
                    accepted = if (is.null(cutoff)) NA else FALSE))
    }
    p <- fit$probability
    q <- result$probability
    close <- abs(p - q) <= q / 2
    change <- log(p[!close]) - log(q[!close])
    raw_lr <- 2 * (sum(log1p((p[close] - q[close]) / q[close])) + sum(change))
    guard <- 64 * .Machine$double.eps * (length(p) + abs(raw_lr))
    lower <- max(0, raw_lr - 2 * result$gap - guard)
    upper <- max(0, raw_lr + 2 * fit$gap + guard)
    accepted <- if (is.null(cutoff)) NA else if (upper <= cutoff) TRUE else
        if (lower > cutoff) FALSE else NA
    if (result$gap > fit$opt_tol && is.na(accepted)) {
        warning(sprintf("Pinned fit reached gap %.3g above opt_tol %.3g.",
                        result$gap, fit$opt_tol), call. = FALSE)
    }
    pinned <- fit
    pinned[names(result)] <- result
    pinned$pinned_level <- level
    list(statistic = max(0, raw_lr), lower = lower, upper = upper,
         fit = pinned, accepted = accepted)
}

#' Invert the pointwise likelihood-ratio statistic
#'
#' Return brackets for the two endpoints of the asymptotic confidence interval
#' for `F(target)`. Inversion uses concavity of the profile log likelihood.
#'
#' @inheritParams ic2_lr
#' @inheritParams ic2_critical_value
#' @param tol Positive tolerance for the width of each endpoint bracket on
#'   the probability scale.
#' @return A list with the numerical outer interval `conf.int`, its inner
#'   counterpart `inner`, the width of each endpoint bracket, the fitted CDF
#'   level `estimate`, the `target`, and the critical `cutoff`.
#' @details The default cutoff is calibrated under the independent compact
#'   smooth nonseparated case-two or mixed-schedule designs in the manuscript.
#'   For mixed schedules this includes smooth first- and last-visit densities,
#'   a smooth adjacent-pair intensity positive on the target diagonal, and
#'   the visit-measure domination condition. These population conditions
#'   are the user's responsibility. The procedure supplies asymptotic,
#'   pointwise coverage, and finite-sample coverage can differ.
#' @examples
#' cells <- ic2_mixed(list(0.3, c(0.2, 0.6), c(0.4, 0.7, 0.9)), c(0, 1, 3))
#' ic2_ci(ic2_fit(cells, target = 0.5))$conf.int
#' @export
ic2_ci <- function(fit, target = fit$target, conf.level = 0.95, cutoff = NULL,
                   tol = 1e-5) {
    fit <- fit_at_target(fit, target)
    if (!finite_scalar(tol) || tol <= 0 || tol >= 1) {
        stop("tol must be a number strictly between 0 and 1.", call. = FALSE)
    }
    if (is.null(cutoff)) cutoff <- ic2_critical_value(conf.level)
    validate_cutoff(cutoff)

    estimate <- predict(fit, target)
    if (2 * fit$gap + 64 * .Machine$double.eps * nrow(fit$cells) > cutoff) {
        stop("The free-fit gap is too large to establish an accepted starting level.",
             call. = FALSE)
    }
    find_endpoint <- function(edge) {
        if (edge == estimate || isTRUE(profile_lr(fit, edge, cutoff)$accepted)) {
            return(c(outer = edge, inner = edge))
        }
        inner <- estimate
        outer <- edge
        while (abs(inner - outer) > tol) {
            mid <- (inner + outer) / 2
            if (mid == inner || mid == outer) break
            accepted <- profile_lr(fit, mid, cutoff)$accepted
            if (is.na(accepted)) {
                # An unresolved midpoint still permits tests on either side.
                near_outer <- (outer + mid) / 2
                near_inner <- (inner + mid) / 2
                if (near_outer == outer || near_inner == inner) break
                a <- profile_lr(fit, near_outer, cutoff)$accepted
                b <- profile_lr(fit, near_inner, cutoff)$accepted
                previous <- c(outer, inner)
                if (isFALSE(a)) outer <- near_outer
                if (isTRUE(b)) inner <- near_inner
                if (identical(previous, c(outer, inner))) break
            } else if (accepted) {
                inner <- mid
            } else {
                outer <- mid
            }
        }
        c(outer = outer, inner = inner)
    }
    left <- find_endpoint(0)
    right <- find_endpoint(1)
    width <- abs(c(left[1] - left[2], right[1] - right[2]))
    if (any(width > tol)) {
        warning("A profile decision remained unresolved at the requested endpoint tolerance.",
                call. = FALSE)
    }
    list(conf.int = c(lower = left[[1]], upper = right[[1]]),
         inner = c(lower = left[[2]], upper = right[[2]]), endpoint_width = width,
         estimate = estimate, target = target, cutoff = cutoff)
}
