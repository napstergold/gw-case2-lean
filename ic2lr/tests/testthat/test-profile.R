test_that("free and pinned likelihoods match the binomial experiment", {
  cells <- ic2_case2(rep(0.5, 5), rep(0.8, 5), c(0, 0, 0, 1, 1))
  cells$left[4:5] <- 0.5
  fit <- ic2_fit(cells, target = 0.5)
  expect_equal(predict(fit, 0.5), 3 / 5, tolerance = 1e-7)
  expect_equal(as.numeric(logLik(fit)), 3 * log(0.6) + 2 * log(0.4),
               tolerance = 1e-7)
  profile <- ic2_lr(fit, 0.25)
  expect_equal(profile$statistic,
               2 * (3 * log(0.6 / 0.25) + 2 * log(0.4 / 0.75)),
               tolerance = 1e-7)
  expect_equal(ic2_lr(fit, 0)$statistic, Inf)
  expect_equal(ic2_lr(fit, 1)$statistic, Inf)

  ci <- ic2_ci(fit, tol = 1e-6)
  objective <- function(p) {
    2 * (3 * log(0.6 / p) + 2 * log(0.4 / (1 - p))) - ci$cutoff
  }
  exact <- c(uniroot(objective, c(1e-5, 0.6), tol = 1e-12)$root,
             uniroot(objective, c(0.6, 1 - 1e-5), tol = 1e-12)$root)
  expect_equal(unname(ci$conf.int), exact, tolerance = 2e-6)
  expect_true(all(ci$inner[1] <= ci$inner[2]))
  expect_true(all(ci$endpoint_width <= 1e-6))
})

test_that("off-grid profiling splits an occupied cell and allows plateaus", {
  cells <- data.frame(left = c(0, 0), right = c(1, 1))
  fit <- ic2_fit(cells, target = 0.5)
  expect_equal(as.numeric(logLik(fit)), 0)
  for (p in c(0, 0.25, 0.5, 1)) {
    result <- ic2_lr(fit, p)
    expect_equal(result$statistic, 0, tolerance = 1e-12)
    expect_equal(predict(result$fit, 0.5), p, tolerance = 1e-12)
  }
  expect_equal(unname(ic2_ci(fit)$conf.int), c(0, 1))
})

test_that("mixed schedules and occupied bounds yield the same full likelihood", {
  visits <- list(0.2, c(0.15, 0.45), c(0.1, 0.4, 0.9), c(0.3, 0.6))
  cells <- ic2_mixed(visits, c(0, 1, 3, 2))
  expect_equal(cells$left, c(-Inf, 0.15, 0.9, 0.6))
  expect_equal(cells$right, c(0.2, 0.45, Inf, Inf))
  direct <- data.frame(left = c(-Inf, 0.15, 0.9, 0.6),
                       right = c(0.2, 0.45, Inf, Inf))
  first <- ic2_fit(cells, target = 0.35, upper = 1)
  second <- ic2_fit(direct, target = 0.35, upper = 1)
  expect_equal(logLik(first), logLik(second))
  expect_equal(ic2_lr(first, 0.4)$statistic, ic2_lr(second, 0.4)$statistic)
  p <- predict(first, seq(0, 1, by = 0.05))
  expect_true(all(diff(p) >= 0))
  expect_equal(tail(p, 1), 1)
})

test_that("combining overlapping mixed cells uses the coupled likelihood", {
  cells <- data.frame(left = c(-Inf, 0, 1), right = c(1, 2, Inf))
  fit <- ic2_fit(cells, target = 1)
  expect_equal(as.numeric(logLik(fit)), log(0.25), tolerance = 1e-7)
  expect_equal(ic2_lr(fit, 0.25)$statistic, 2 * log(4 / 3), tolerance = 1e-7)
  expect_equal(ic2_critical_value(c(0.90, 0.95, 0.99)),
               c(1.610734, 2.286922, 3.865057))
})

test_that("malformed schedules and targets fail before optimization", {
  expect_error(ic2_case2(1, 1, 0), "u < v")
  expect_error(ic2_case2(0, 1, 3), "status")
  expect_error(ic2_mixed(list(c(1, 1)), 0), "increasing")
  expect_error(ic2_mixed(list(c(1, 2)), -1), "cell")
  expect_error(ic2_fit(data.frame(left = 1, right = 1)), "left < right")
  fit <- ic2_fit(ic2_case2(0, 1, 1))
  expect_error(ic2_lr(fit, 0.5), "target")
  expect_error(ic2_ci(fit, target = 0.5, conf.level = 0.999), "tabulated")
})

test_that("a constrained fit cannot serve as the free likelihood", {
  cells <- ic2_case2(rep(0.25, 3), rep(0.75, 3), c(0, 0, 1))
  fit <- ic2_fit(cells, target = 0.25)
  pinned <- ic2_lr(fit, 0.3)$fit
  expect_equal(predict(pinned, 0.25), 0.3)
  expect_error(ic2_lr(pinned, 0.4), "unconstrained")
  expect_error(ic2_ci(pinned), "unconstrained")
})

test_that("the free occupied-cell fit agrees with current-status PAVA", {
  time <- seq_len(12)
  observed <- c(0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1)
  fit <- ic2_fit(ic2_mixed(as.list(time), 1 - observed))
  expect_equal(predict(fit, time), stats::isoreg(time, observed)$yf,
               tolerance = 1e-7)
})
