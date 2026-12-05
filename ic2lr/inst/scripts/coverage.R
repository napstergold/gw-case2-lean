# Package simulation: Rscript coverage.R [n [runs [seed]]]
# Retained-panel audit: Rscript coverage.R --audit [repository]
# Exact paper replay: Rscript coverage.R --paper [repository]
# Package comparison on six original samples: Rscript coverage.R --compare [repository]
# The package simulation uses R's RNG for fresh samples from the same design.

cutoff <- 2.286922

coverage_row <- function(method, n, accepted) {
  runs <- length(accepted)
  covered <- sum(accepted, na.rm = TRUE)
  unresolved <- sum(is.na(accepted))
  lo <- hi <- NA_real_
  if (unresolved == 0L) {
    p <- covered / runs
    z <- stats::qnorm(0.975)
    d <- 1 + z^2 / runs
    center <- (p + z^2 / (2 * runs)) / d
    radius <- z * sqrt(p * (1 - p) / runs + z^2 / (4 * runs^2)) / d
    lo <- max(0, center - radius)
    hi <- min(1, center + radius)
  }
  data.frame(method, n, covered, runs, unresolved, coverage_min = covered / runs,
             coverage_max = (covered + unresolved) / runs, wilson_lo = lo,
             wilson_hi = hi)
}

verify_panel <- function(panel, n, runs, first_seed, statistic, decision) {
  accepted <- panel[[decision]]
  value <- panel[[statistic]]
  stopifnot(nrow(panel) == runs, all(panel$n == n),
            all(panel$seed == first_seed + seq_len(runs) - 1L),
            all(is.finite(value)), all(accepted %in% c(0L, 1L)),
            all(is.finite(panel$free_gap) & panel$free_gap >= 0),
            all(is.finite(panel$pinned_gap) & panel$pinned_gap >= 0))
  guard <- 1e-10
  stopifnot(all(ifelse(accepted == 1L, value + 2 * panel$free_gap + guard <= cutoff,
                      value - 2 * panel$pinned_gap - guard > cutoff)))
  coverage_row("Profile LR", n, accepted == 1L)
}

build_program <- function(source, executable, includes = character()) {
  compiler <- Sys.getenv("CXX", "c++")
  options <- c("-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror")
  for (dir in includes) options <- c(options, "-I", shQuote(dir))
  status <- system2(compiler, c(options, shQuote(source), "-o", shQuote(executable)))
  if (status != 0L) stop("Could not build ", basename(source))
}

paper_coverage <- function(repository, rebuild) {
  root <- normalizePath(repository, mustWork = TRUE)
  engine <- file.path(root, "attack_round4", "M2LR")
  paired <- file.path(root, "attack_round4", "M2E8")
  specs <- data.frame(n = c(400L, 2000L, 10000L), runs = c(256L, 256L, 1000L),
                      seed = c(74001000L, 74002000L, 48100001L))
  if (rebuild) {
    build <- tempfile("ic2lr-coverage-")
    dir.create(build)
    on.exit(unlink(build, recursive = TRUE))
    core <- file.path(engine, "coverage.cpp")
    paired_source <- file.path(paired, "coverage_wald.cpp")
    source_lines <- readLines(core)
    main <- grep("^int main\\(", source_lines)
    stopifnot(length(main) == 1L)
    writeLines(head(source_lines, main - 1L), file.path(build, "coverage_engine.inc"))
    small <- file.path(build, "coverage")
    large <- file.path(build, "coverage_wald")
    build_program(core, small)
    build_program(paired_source, large, c(build, engine))
    panels <- vector("list", nrow(specs))
    for (i in seq_len(nrow(specs))) {
      path <- file.path(build, paste0(specs$n[i], ".csv"))
      executable <- if (i < 3L) small else large
      arguments <- unlist(specs[i, ], use.names = FALSE)
      status <- system2("nice", c("-n", "15", shQuote(executable), arguments), stdout = path)
      if (status != 0L) stop("Paper simulation failed at n = ", specs$n[i])
      panels[[i]] <- utils::read.csv(path)
    }
  } else {
    small <- utils::read.csv(file.path(engine, "coverage.csv"))
    panels <- list(small[small$n == 400L, ], small[small$n == 2000L, ],
                   utils::read.csv(file.path(paired, "coverage_wald.csv")))
  }
  result <- vector("list", nrow(specs) + 1L)
  for (i in seq_len(nrow(specs))) {
    statistic <- if (i < 3L) "lr" else "lr_iterate"
    decision <- if (i < 3L) "covered" else "lr_covered"
    result[[i]] <- verify_panel(panels[[i]], specs$n[i], specs$runs[i], specs$seed[i],
                                statistic, decision)
  }
  large <- panels[[3L]]
  stopifnot(all(large$wald_covered %in% c(0L, 1L)),
            all(is.finite(large$fhat) & large$fhat > 0),
            all(is.finite(large$khat) & large$khat > 0),
            sum(large$lr_covered > large$wald_covered) == 31L,
            sum(large$lr_covered < large$wald_covered) == 46L)
  result[[4L]] <- coverage_row("Plug-in Wald", specs$n[3L], large$wald_covered == 1L)
  result <- do.call(rbind, result)
  stopifnot(all(result$covered == c(247L, 243L, 925L, 940L)))
  result
}

package_profile <- function(u, v, status) {
  cells <- ic2lr::ic2_case2(u, v, status)
  fit <- ic2lr::ic2_fit(cells, target = 0.5, upper = 1)
  ic2lr::ic2_lr(fit, level = 0.5, cutoff = cutoff)
}

compare_coverage <- function(repository) {
  root <- normalizePath(repository, mustWork = TRUE)
  build <- tempfile("ic2lr-coverage-compare-")
  dir.create(build)
  on.exit(unlink(build, recursive = TRUE))
  sampler <- file.path(root, "rpkg", "inst", "scripts", "coverage-sample.cpp")
  executable <- file.path(build, "coverage-sample")
  build_program(sampler, executable)
  sample_file <- file.path(build, "samples.csv")
  stopifnot(system2(executable, stdout = sample_file) == 0L)
  samples <- utils::read.csv(sample_file)
  small <- utils::read.csv(file.path(root, "attack_round4", "M2LR", "coverage.csv"))
  large <- utils::read.csv(file.path(root, "attack_round4", "M2E8", "coverage_wald.csv"))
  reference <- rbind(small, data.frame(n = large$n, seed = large$seed,
                     lr = large$lr_iterate, free_gap = large$free_gap,
                     pinned_gap = large$pinned_gap, covered = large$lr_covered))
  stopifnot(length(unique(samples$seed)) == 6L)
  result <- lapply(unique(samples$seed), function(seed) {
    d <- samples[samples$seed == seed, ]
    ref <- reference[reference$seed == seed, ]
    stopifnot(nrow(ref) == 1L, nrow(d) == ref$n, all(d$n == ref$n))
    start <- proc.time()[["elapsed"]]
    lr <- package_profile(d$u, d$v, d$status)
    elapsed <- proc.time()[["elapsed"]] - start
    ref_lo <- max(0, ref$lr - 2 * ref$pinned_gap - 1e-10)
    ref_hi <- ref$lr + 2 * ref$free_gap + 1e-10
    if (!identical(lr$accepted, ref$covered == 1L) ||
        ref_lo > lr$upper || lr$lower > ref_hi) {
      stop("Package and reference decisions or LR brackets disagree at seed ", seed)
    }
    data.frame(n = ref$n, seed, accepted = lr$accepted, package_lo = lr$lower,
               package_hi = lr$upper, paper_lo = ref_lo, paper_hi = ref_hi,
               elapsed_seconds = elapsed)
  })
  do.call(rbind, result)
}

package_coverage <- function(n, runs, seed) {
  set.seed(seed, kind = "Mersenne-Twister")
  accepted <- rep(NA, runs)
  for (i in seq_len(runs)) {
    a <- stats::runif(n)
    b <- stats::runif(n)
    x <- stats::runif(n)
    u <- pmin(a, b)
    v <- pmax(a, b)
    status <- as.integer(x > u) + as.integer(x > v)
    accepted[i] <- package_profile(u, v, status)$accepted
  }
  coverage_row("Package profile LR", n, accepted)
}

args <- commandArgs(trailingOnly = TRUE)
if (length(args) && args[1] %in% c("--audit", "--paper", "--compare")) {
  if (length(args) > 2L) stop("Usage: coverage.R --audit|--paper|--compare [repository]")
  root <- if (length(args) == 2L) args[2] else "."
  result <- if (args[1] == "--compare") compare_coverage(root) else
    paper_coverage(root, rebuild = args[1] == "--paper")
  print(result, row.names = FALSE)
} else {
  if (length(args) > 3L || any(!grepl("^[0-9]+$", args))) {
    stop("Usage: coverage.R [n [runs [seed]]]")
  }
  parameters <- c(400L, 16L, 74001000L)
  parameters[seq_along(args)] <- suppressWarnings(as.integer(args))
  if (anyNA(parameters) || any(parameters[1:2] < 1L)) {
    stop("n and runs must be positive and all arguments must fit in an integer")
  }
  print(do.call(package_coverage, as.list(parameters)), row.names = FALSE)
}
