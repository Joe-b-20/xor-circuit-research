# Benchmark report: standard.toml

Run directory: `<tmp>/bench9/std-v8-baseline-b`. Engines: `v8` = xorflux

Every final best below is a record that `circuits/check.py` re-verified. CPU = process CPU seconds of the search (recorder clock, interpolated between epochs); ties in the rank-sum test are midranked; A12 = P(row engine better) + P(tie)/2. `runs` = runs with a feasible result / runs; `none` = a completed run that found nothing within the cap (ranked below every feasible result, counted as not reaching any threshold; per-run rates exclude it).

## mc-cap3-root

map `aes-mixcolumns`, cap 3, start `root`, budget 180 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 99@3 99@3 97@3 98@3 98@3 | 98.0 | 97@3 | 99@3 | 78 | 177 | 4226 | 0 | 39 | 0 |

Runs whose final best has at most G gates:

| engine | ≤97 | ≤98 | ≤99 |
|---|---|---|---|
| v8 | 1 | 3 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 98 | 3/5 | 25.9 |
| best known | 97 | 1/5 | >180 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 29.9% / 1.9% / 0.0% / 0.01 / 0 |
| depth3.anneal | 0.0% / 13.7% / 5.4% / 144.03 / 15 |
| lns.rebuild | 0.8% / 9.5% / 25.3% / 2.45 / 2 |
| structural.cores | 0.0% / 3.5% / 39.0% / 40.24 / 0 |
| structural.translate | 0.0% / 3.5% / 28.9% / 41.12 / 0 |
| walk.expand | 0.3% / 2.4% / 6.7% / 1.84 / 0 |
| walk.remove1 | 69.0% / 65.5% / 8.2% / 0.20 / 0 |
| restarts per CPU-h | 0.0 {} |

## imc-cap6-nist95d9

map `aes-invmixcolumns`, cap 6, start `search/linear/seeds/aes-invmixcolumns/nist-g95-d9.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 105@6 105@6 107@6 106@6 105@6 | 105.0 | 105@6 | 107@6 | 208 | 469 | 1353 | 0 | 244 | 0 |

Runs whose final best has at most G gates:

| engine | ≤105 | ≤106 | ≤107 |
|---|---|---|---|
| v8 | 3 | 4 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 105 | 3/5 | 270.6 |
| best known | 104 | 0/5 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 0.8% / 2.5% / 0.0% / 2.35 / 0 |
| lns.rebuild | 4.1% / 21.2% / 39.1% / 3.75 / 51 |
| structural.cores | 0.1% / 2.8% / 72.7% / 40.47 / 0 |
| structural.translate | 0.0% / 2.8% / 5.7% / 41.94 / 1 |
| walk.expand | 0.7% / 5.3% / 10.7% / 5.61 / 25 |
| walk.remove1 | 94.3% / 65.3% / 13.1% / 0.51 / 90 |
| restarts per CPU-h | 0.0 {} |

## imc-cap5-nist96d8

map `aes-invmixcolumns`, cap 5, start `search/linear/seeds/aes-invmixcolumns/nist-g96-d8.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 135@5 162@5 134@5 153@5 140@5 | 140.0 | 134@5 | 162@5 | 322 | 391 | 3183 | 0 | 518 | 0 |

Runs whose final best has at most G gates:

| engine | ≤134 | ≤135 | ≤140 | ≤153 | ≤162 |
|---|---|---|---|---|---|
| v8 | 1 | 2 | 3 | 4 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 140 | 3/5 | 412.6 |
| best known | 118 | 0/5 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 51.3% / 2.2% / 0.0% / 0.01 / 0 |
| lns.rebuild | 1.5% / 17.7% / 31.5% / 3.48 / 34 |
| structural.cores | 0.0% / 2.8% / 60.6% / 40.65 / 0 |
| structural.translate | 0.0% / 3.4% / 7.9% / 42.38 / 12 |
| walk.expand | 0.3% / 4.4% / 5.3% / 4.45 / 12 |
| walk.remove1 | 46.8% / 69.6% / 9.8% / 0.45 / 199 |
| restarts per CPU-h | 0.0 {} |

## fox4-cap7-nist

map `fox-mu4`, cap 7, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 124@6 122@7 123@7 121@7 124@7 | 123.0 | 121@7 | 124@7 | 77 | 71 | 1432 | 2 | 151 | 0 |

Runs whose final best has at most G gates:

| engine | ≤121 | ≤122 | ≤123 | ≤124 |
|---|---|---|---|---|
| v8 | 1 | 2 | 3 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 123 | 3/5 | 412.3 |
| best known | 121 | 1/5 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 4.9% / 10.0% / 0.1% / 1.28 / 30 |
| lns.rebuild | 2.1% / 11.8% / 70.4% / 3.58 / 10 |
| structural.cores | 0.0% / 2.8% / 47.8% / 40.56 / 0 |
| structural.translate | 0.0% / 2.8% / 37.2% / 41.91 / 0 |
| walk.expand | 1.0% / 2.9% / 15.6% / 1.83 / 2 |
| walk.remove1 | 91.9% / 69.6% / 41.2% / 0.48 / 27 |
| restarts per CPU-h | 14.2 {"repair_expired": 12} |

## twofish-cap7-nist

map `twofish`, cap 7, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 109@7 110@7 109@7 109@7 109@7 | 109.0 | 109@7 | 110@7 | 59 | 59 | 1466 | 1 | 42 | 0 |

Runs whose final best has at most G gates:

| engine | ≤109 | ≤110 |
|---|---|---|
| v8 | 4 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 109 | 4/5 | 78.4 |
| best known | 109 | 4/5 | 78.4 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 7.6% / 8.4% / 0.1% / 0.74 / 11 |
| lns.rebuild | 2.7% / 14.0% / 67.2% / 3.47 / 7 |
| structural.cores | 0.1% / 3.2% / 37.0% / 40.50 / 0 |
| structural.translate | 0.1% / 3.2% / 20.1% / 41.69 / 1 |
| walk.expand | 0.7% / 2.9% / 15.8% / 2.62 / 1 |
| walk.remove1 | 88.8% / 68.3% / 35.0% / 0.52 / 4 |
| restarts per CPU-h | 28.4 {"repair_expired": 12} |

## fox8-cap10-nist

map `fox-mu8`, cap 10, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 873@10 547@10 535@10 523@10 521@10 | 535.0 | 521@10 | 873@10 | 137 | 143 | 484 | 13 | 212 | 0 |

Runs whose final best has at most G gates:

| engine | ≤521 | ≤523 | ≤535 | ≤547 | ≤873 |
|---|---|---|---|---|---|
| v8 | 1 | 2 | 3 | 4 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 535 | 3/5 | 606.2 |
| best known | 502 | 0/5 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 47.5% / 39.9% / 0.0% / 1.72 / 87 |
| lns.rebuild | 3.4% / 13.1% / 56.5% / 7.87 / 57 |
| structural.cores | 0.1% / 3.1% / 40.2% / 61.47 / 0 |
| structural.translate | 0.1% / 3.1% / 29.9% / 53.46 / 0 |
| walk.expand | 2.0% / 5.6% / 10.6% / 5.65 / 42 |
| walk.remove1 | 46.9% / 35.2% / 55.3% / 1.54 / 110 |
| restarts per CPU-h | 64.6 {"repair_expired": 54} |

## aria-cap8-nist

map `aria`, cap 8, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 384@5 384@5 384@5 384@5 384@5 | 384.0 | 384@5 | 384@5 | 18 | 18 | 722 | 0 | 39 | 0 |

Runs whose final best has at most G gates:

| engine | ≤384 |
|---|---|
| v8 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 384 | 5/5 | 4.8 |
| NIST | 387 | 5/5 | 0.0 |
| best known | 383 | 0/5 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 0.6% / 2.0% / 1.4% / 4.65 / 0 |
| lns.rebuild | 2.6% / 12.9% / 68.8% / 6.54 / 2 |
| walk.expand | 2.8% / 5.3% / 44.1% / 2.45 / 1 |
| walk.remove1 | 94.0% / 79.9% / 45.3% / 1.11 / 10 |
| restarts per CPU-h | 0.0 {} |
