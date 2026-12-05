#' Occupied cells for interval-censored observations
#'
#' Convert inspection observations to one interval (left, right] per
#' independent subject. Infinite bounds denote left or right censoring.
#'
#' @param u,v Numeric vectors of finite, strictly ordered inspection times.
#' @param status Integer codes: 0 for an event at or before `u`, 1 for an
#'   event in `(u, v]`, and 2 for an event after `v`. Supply one code per row.
#' @param visits Nonempty list of finite, strictly increasing numeric vectors.
#'   Each vector is one subject's complete inspection schedule.
#' @param cell Number of visits strictly before the event in each schedule,
#'   from zero through the number of visits. Use zero for an event at or before
#'   the first visit and the schedule length for an event after the last visit.
#' @return A data frame with numeric columns `left` and `right`.
#' @examples
#' ic2_case2(c(1, 2, 3), c(4, 5, 6), c(0, 1, 2))
#' ic2_mixed(list(2, c(1, 4), c(1, 3, 5)), c(0, 1, 3))
#' @export
ic2_case2 <- function(u, v, status) {
    if (!numeric_vector(u) || !numeric_vector(v) || !length(u) ||
        length(u) != length(v) || any(!is.finite(u) | !is.finite(v) | u >= v)) {
        stop("Supply finite inspection vectors of equal length with u < v.", call. = FALSE)
    }
    if (length(status) != length(u) || !integer_codes(status, 2)) {
        stop("Supply one status code (0, 1, or 2) per observation.", call. = FALSE)
    }
    data.frame(left = ifelse(status == 0, -Inf, ifelse(status == 1, u, v)),
               right = ifelse(status == 2, Inf, ifelse(status == 0, u, v)))
}

#' @rdname ic2_case2
#' @export
ic2_mixed <- function(visits, cell) {
    if (!is.list(visits) || !length(visits) ||
        !all(vapply(visits, function(x) {
            numeric_vector(x) && length(x) && all(is.finite(x)) &&
                !is.unsorted(x, strictly = TRUE)
        }, logical(1)))) {
        stop("Each schedule must be finite, nonempty and strictly increasing.", call. = FALSE)
    }
    if (length(cell) != length(visits) || !integer_codes(cell, lengths(visits))) {
        stop("Supply one valid cell index per schedule.", call. = FALSE)
    }
    rows <- lapply(seq_along(visits), function(i) {
        ends <- c(-Inf, visits[[i]], Inf)
        ends[cell[i] + c(1, 2)]
    })
    data.frame(left = vapply(rows, `[`, 0, 1), right = vapply(rows, `[`, 0, 2))
}

numeric_vector <- function(x) is.numeric(x) && !is.object(x) && is.null(dim(x))

integer_codes <- function(x, maximum) {
    numeric_vector(x) && all(is.finite(x) & x == floor(x) & x >= 0 & x <= maximum)
}

finite_scalar <- function(x) numeric_vector(x) && length(x) == 1L && is.finite(x)

#' Fit the interval-censoring NPMLE
#'
#' Maximize the sum of log probabilities assigned to the observed intervals.
#' The fitter uses the endpoints of occupied cells and, when supplied, the
#' target as its finite grid. It returns a right-continuous step representative
#' with masses at grid right endpoints. When `upper = Inf`, the last mass
#' represents an unresolved tail beyond the finite grid, and prediction at
#' `Inf` returns one. Alternative maximizing representatives may differ
#' between informative endpoints and, in some samples, at endpoints.
#'
#' @param cells Nonempty data frame with numeric `left` and `right` columns
#'   specifying intervals `(left, right]`. One row per independent subject.
#' @param target Optional finite time at which the CDF will be profiled.
#' @param upper Upper bound of the event-time support. All finite inspection
#'   endpoints and the target must lie strictly below a finite bound.
#' @param opt_tol Positive tolerance for the numerical upper bound on the
#'   optimization gap, in units of total log likelihood.
#' @param max_iter Positive maximum number of support exchanges per fit.
#' @return An object of class `ic2lr_fit`. Its numeric components include the
#'   atom locations (`time`), corresponding CDF levels (`cdf`), occupied-cell
#'   probabilities (`probability`), log likelihood (`loglik`), and the numerical
#'   optimality bound (`gap`). Use `predict()` to evaluate the step function.
#' @examples
#' cells <- ic2_case2(c(1, 2, 3), c(4, 5, 6), c(0, 1, 2))
#' fit <- ic2_fit(cells, target = 3)
#' predict(fit, c(1, 3, 5))
#' logLik(fit)
#' @export
ic2_fit <- function(cells, target = NULL, upper = Inf, opt_tol = 2e-6,
                    max_iter = 2000L) {
    if (!is.data.frame(cells) || !nrow(cells) ||
        !all(c("left", "right") %in% names(cells)) ||
        !numeric_vector(cells$left) || !numeric_vector(cells$right) ||
        anyNA(cells$left) || anyNA(cells$right) || any(cells$left >= cells$right)) {
        stop("Supply a nonempty data frame of numeric intervals with left < right.",
             call. = FALSE)
    }
    if (!numeric_vector(upper) || length(upper) != 1L || is.na(upper) || upper == -Inf) {
        stop("upper must be a finite time or Inf.", call. = FALSE)
    }
    if (!is.null(target) && (!finite_scalar(target) || target >= upper)) {
        stop("target must be finite and below upper.", call. = FALSE)
    }
    if (!finite_scalar(opt_tol) || opt_tol <= 0 || !finite_scalar(max_iter) ||
        max_iter < 1 || !integer_codes(max_iter, .Machine$integer.max)) {
        stop("Use a positive opt_tol and a positive integer max_iter.", call. = FALSE)
    }
    finite <- c(cells$left[is.finite(cells$left)], cells$right[is.finite(cells$right)])
    if (any(finite >= upper)) {
        stop("Finite inspection endpoints must be below upper.", call. = FALSE)
    }
    time <- sort(unique(c(finite, target, upper)))
    lower <- match(cells$left, time, nomatch = 0L)
    higher <- match(replace(cells$right, cells$right == Inf, upper), time)
    fit <- list(cells = cells[c("left", "right")], time = time, target = target,
                upper = upper, lower_rank = lower, upper_rank = higher,
                opt_tol = opt_tol, max_iter = as.integer(max_iter))
    result <- optimize_fit(fit)
    if (result$gap > opt_tol) {
        warning(sprintf("Free fit reached gap %.3g above opt_tol %.3g.",
                        result$gap, opt_tol), call. = FALSE)
    }
    structure(c(fit, result), class = "ic2lr_fit")
}

optimize_fit <- function(fit, pin = 0L, level = 0, warm = numeric(),
                         cutoff = Inf) {
    .Call(C_ic2_optimize, fit$lower_rank, fit$upper_rank, length(fit$time),
          pin, level, fit$opt_tol, fit$max_iter, warm,
          if (length(warm)) fit$gap else 0, cutoff)
}

#' @rdname ic2_fit
#' @param object A fitted `ic2lr_fit` object.
#' @param newdata Numeric times at which to evaluate the CDF.
#' @param ... Unused arguments.
#' @export
predict.ic2lr_fit <- function(object, newdata = object$time, ...) {
    if (!numeric_vector(newdata)) {
        stop("newdata must be a numeric vector of times.", call. = FALSE)
    }
    c(0, object$cdf)[findInterval(newdata, object$time) + 1L]
}

#' @rdname ic2_fit
#' @export
logLik.ic2lr_fit <- function(object, ...) {
    structure(object$loglik, nobs = nrow(object$cells), df = NA_integer_, class = "logLik")
}

#' @useDynLib ic2lr, .registration = TRUE, .fixes = "C_"
#' @importFrom stats logLik predict
"_PACKAGE"
