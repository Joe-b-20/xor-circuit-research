# Benchmark report: standard.toml

Run directory: `<tmp>/bench9/std-v8-baseline`. Engines: `v8` = xorflux

Every final best below is a record that `circuits/check.py` re-verified. CPU = process CPU seconds of the search (recorder clock, interpolated between epochs); ties in the rank-sum test are midranked; A12 = P(row engine better) + P(tie)/2. `runs` = runs with a feasible result / runs; `none` = a completed run that found nothing within the cap (ranked below every feasible result, counted as not reaching any threshold; per-run rates exclude it).

## mc-cap4-july91

map `aes-mixcolumns`, cap 4, start `circuits/aes-mixcolumns/logs/aes-mixcolumns-xor89-depth4/seed.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 89@4 90@4 91@4 91@4 91@4 91@4 | 91.0 | 89@4 | 91@4 | 0 | 0 | 2827 | 0.0 | 32.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤89 | ≤90 | ≤91 |
|---|---|---|---|
| v8 | 1 | 2 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 91 | 6/6 | 0.0 |
| NIST | 90 | 2/6 | >600 |
| best known | 89 | 1/6 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 1.2% / 2.0% / 0.0% / 0.54 / 0 |
| lns.rebuild | 1.9% / 15.6% / 51.5% / 2.70 / 0 |
| structural.cores | 0.0% / 2.9% / 30.5% / 40.28 / 0 |
| structural.translate | 0.0% / 2.8% / 18.3% / 41.45 / 0 |
| walk.expand | 0.5% / 2.4% / 15.2% / 1.70 / 0 |
| walk.remove1 | 96.4% / 74.4% / 13.2% / 0.25 / 3 |
| restarts per CPU-h | 0.0 {} |

## mc-cap5-root

map `aes-mixcolumns`, cap 5, start `root`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 89@5 89@5 90@5 90@5 89@5 89@5 | 89.0 | 89@5 | 90@5 | 83 | 86 | 2280 | 3.5 | 92.5 | 0 |

Runs whose final best has at most G gates:

| engine | ≤89 | ≤90 |
|---|---|---|
| v8 | 4 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 89 | 4/6 | 344.8 |
| best known | 88 | 0/6 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 2.9% / 7.4% / 0.2% / 1.02 / 53 |
| lns.rebuild | 1.1% / 9.0% / 40.7% / 3.26 / 6 |
| structural.cores | 0.0% / 3.0% / 20.0% / 40.32 / 0 |
| structural.translate | 0.0% / 3.0% / 19.1% / 41.18 / 0 |
| walk.expand | 0.8% / 3.0% / 19.2% / 1.55 / 7 |
| walk.remove1 | 95.1% / 74.6% / 22.5% / 0.32 / 28 |
| restarts per CPU-h | 22.7 {"repair_expired": 23} |

## sbox-bottom-cap4

map `aes-sbox-bottom`, cap 4, start `target`, budget 120 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 29@4 30@4 30@4 29@4 29@4 29@4 | 29.0 | 29@4 | 30@4 | 134 | 104 | 6606 | 0.0 | 60.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤29 | ≤30 |
|---|---|---|
| v8 | 4 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 29 | 4/6 | 76.2 |
| NIST | 38 | 6/6 | 0.1 |
| best known | 29 | 4/6 | 76.2 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 38.3% / 2.2% / 0.0% / 0.01 / 0 |
| lns.rebuild | 0.8% / 10.8% / 25.9% / 1.76 / 5 |
| structural.cores | 0.0% / 4.4% / 38.6% / 33.99 / 0 |
| structural.translate | 0.0% / 3.8% / 23.4% / 27.50 / 0 |
| walk.expand | 0.4% / 3.3% / 5.8% / 1.16 / 2 |
| walk.remove1 | 60.4% / 75.6% / 12.7% / 0.17 / 19 |
| restarts per CPU-h | 0.0 {} |

## joltik-cap5-nist

map `joltik`, cap 5, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 44@5 44@5 44@5 44@5 44@5 44@5 | 44.0 | 44@5 | 44@5 | 35 | 24 | 2839 | 0.0 | 37.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤44 |
|---|---|
| v8 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 44 | 6/6 | 5.4 |
| best known | 44 | 6/6 | 5.4 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 1.8% / 4.7% / 0.5% / 0.85 / 11 |
| lns.rebuild | 1.2% / 9.4% / 41.2% / 2.52 / 6 |
| structural.cores | 0.0% / 3.1% / 46.7% / 39.39 / 0 |
| structural.translate | 0.0% / 3.0% / 21.2% / 37.98 / 0 |
| walk.expand | 0.6% / 2.7% / 20.8% / 1.48 / 0 |
| walk.remove1 | 96.3% / 77.0% / 30.3% / 0.26 / 9 |
| restarts per CPU-h | 5.9 {"repair_expired": 3} |

## clefia-m1-cap6-nist

map `clefia-m1`, cap 6, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 4/5 | 104@6 104@6 104@6 105@6 none | 104.0 | 104@6 | 105@6 | 12 | 0 | 1127 | 5.5 | 16.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤104 | ≤105 |
|---|---|---|
| v8 | 3 | 4 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 104 | 3/5 | 124.8 |
| best known | 103 | 0/5 | >300 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 15.2% / 19.7% / 0.0% / 1.12 / 1 |
| lns.rebuild | 3.1% / 13.2% / 59.9% / 3.65 / 2 |
| structural.cores | 0.1% / 3.3% / 34.6% / 40.41 / 0 |
| structural.translate | 0.1% / 3.1% / 22.5% / 41.28 / 0 |
| walk.expand | 0.8% / 3.2% / 23.0% / 3.63 / 0 |
| walk.remove1 | 80.7% / 57.4% / 35.7% / 0.61 / 2 |
| restarts per CPU-h | 64.9 {"repair_expired": 22} |
