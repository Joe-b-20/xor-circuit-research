# Benchmark report: early.toml

Run directory: `<tmp>/bench9/early`. Engines: `v8` = xorflux, `v9` = xorflux9 engine.backend=native, `v9p` = xorflux9 engine.backend=native restart.stall_seconds=0 restart.root_seconds=0 restart.stall_proposals=1500000 restart.root_proposals=6000000 restart.proposals_size_exponent=0.0 scheduler.half_life_proposals=1000000

Every final best below is a record that `circuits/check.py` re-verified. CPU = process CPU seconds of the search (recorder clock, interpolated between epochs); ties in the rank-sum test are midranked; A12 = P(row engine better) + P(tie)/2. `runs` = runs with a feasible result / runs; `none` = a completed run that found nothing within the cap (ranked below every feasible result, counted as not reaching any threshold; per-run rates exclude it).

## mc-cap4-july91

map `aes-mixcolumns`, cap 4, start `circuits/aes-mixcolumns/logs/aes-mixcolumns-xor89-depth4/seed.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 91@4 91@4 91@4 91@4 91@4 91@4 | 91.0 | 91@4 | 91@4 | 0 | 0 | 1569 | 0.0 | 32.0 | 0 |
| v9 | 6/6 | 91@4 90@4 91@4 90@4 90@4 90@4 | 90.0 | 90@4 | 91@4 | 6 | 6 | 9599 | 0.0 | 64.0 | 0 |
| v9p | 6/6 | 91@4 89@4 90@4 91@4 90@4 91@4 | 90.5 | 89@4 | 91@4 | 3 | 3 | 9931 | 1.0 | 48.5 | 0 |

Runs whose final best has at most G gates:

| engine | ≤89 | ≤90 | ≤91 |
|---|---|---|---|
| v8 | 0 | 0 | 6 |
| v9 | 0 | 4 | 6 |
| v9p | 1 | 3 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 91 | 6/6 | 0.0 | 6/6 | 0.0 | 6/6 | 0.0 |
| NIST | 90 | 0/6 | >600 | 4/6 | 269.6 | 3/6 | >600 |
| best known | 89 | 0/6 | >600 | 0/6 | >600 | 1/6 | >600 |

**v8 vs v9**: paired by seed 0 wins / 2 ties / 4 losses (sign test p = 0.125); rank-sum p = 0.061 (exact), A12 = 0.17; move-mix TV distance 0.026 (proposals), 0.026 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 3 ties / 3 losses (sign test p = 0.250); rank-sum p = 0.182 (exact), A12 = 0.25; move-mix TV distance 0.024 (proposals), 0.026 (CPU).

**v9 vs v9p**: paired by seed 2 wins / 2 ties / 2 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.53; move-mix TV distance 0.003 (proposals), 0.014 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 1.3% / 2.1% / 0.0% / 1.00 / 0 | 1.7% / 2.1% / 0.0% / 0.10 / 0 | 1.7% / 2.1% / 0.0% / 0.09 / 0 |
| lns.rebuild | 2.0% / 15.7% / 51.8% / 5.00 / 0 | 3.5% / 17.4% / 39.1% / 0.40 / 1 | 3.3% / 16.0% / 42.7% / 0.38 / 0 |
| structural.cores | 0.0% / 2.7% / 29.1% / 40.97 / 0 | 0.0% / 2.8% / 29.0% / 43.64 / 0 | 0.0% / 3.5% / 28.0% / 43.91 / 0 |
| structural.translate | 0.0% / 2.6% / 15.3% / 43.11 / 0 | 0.0% / 2.9% / 11.9% / 45.94 / 0 | 0.0% / 3.6% / 15.8% / 45.96 / 0 |
| walk.expand | 0.5% / 2.5% / 15.9% / 3.14 / 0 | 1.2% / 2.8% / 14.9% / 0.19 / 0 | 1.2% / 2.9% / 15.8% / 0.19 / 0 |
| walk.remove1 | 96.1% / 74.5% / 14.1% / 0.48 / 0 | 93.6% / 71.9% / 14.7% / 0.06 / 3 | 93.8% / 72.0% / 17.5% / 0.06 / 4 |
| restarts per CPU-h | 0.0 {} | 0.0 {} | 8.6 {"stall_proposals": 8} |

## mc-cap5-root

map `aes-mixcolumns`, cap 5, start `root`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 89@5 89@5 90@5 91@5 89@5 89@5 | 89.0 | 89@5 | 91@5 | 82 | 92 | 1186 | 2.0 | 101.5 | 0 |
| v9 | 6/6 | 88@5 89@5 89@5 88@5 89@5 89@5 | 89.0 | 88@5 | 89@5 | 85 | 91 | 8693 | 2.5 | 88.0 | 0 |
| v9p | 6/6 | 89@5 89@5 88@5 89@5 88@5 89@5 | 89.0 | 88@5 | 89@5 | 89 | 95 | 8822 | 6.5 | 147.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤88 | ≤89 | ≤90 | ≤91 |
|---|---|---|---|---|
| v8 | 0 | 4 | 5 | 6 |
| v9 | 2 | 6 | 6 | 6 |
| v9p | 2 | 6 | 6 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 89 | 4/6 | 290.2 | 6/6 | 31.1 | 6/6 | 89.9 |
| best known | 88 | 0/6 | >600 | 2/6 | >600 | 2/6 | >600 |

**v8 vs v9**: paired by seed 0 wins / 3 ties / 3 losses (sign test p = 0.250); rank-sum p = 0.152 (exact), A12 = 0.22; move-mix TV distance 0.029 (proposals), 0.096 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 3 ties / 3 losses (sign test p = 0.250); rank-sum p = 0.152 (exact), A12 = 0.22; move-mix TV distance 0.025 (proposals), 0.086 (CPU).

**v9 vs v9p**: paired by seed 2 wins / 2 ties / 2 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.50; move-mix TV distance 0.004 (proposals), 0.022 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 4.8% / 12.5% / 0.3% / 2.06 / 49 | 2.0% / 3.2% / 0.5% / 0.14 / 55 | 2.4% / 4.1% / 0.4% / 0.15 / 38 |
| lns.rebuild | 1.2% / 9.3% / 39.6% / 6.04 / 5 | 3.0% / 14.9% / 51.6% / 0.44 / 9 | 2.7% / 13.3% / 50.1% / 0.43 / 11 |
| structural.cores | 0.1% / 2.8% / 19.0% / 40.97 / 1 | 0.0% / 3.0% / 18.3% / 45.48 / 0 | 0.0% / 3.7% / 17.9% / 46.32 / 0 |
| structural.translate | 0.1% / 2.9% / 16.0% / 43.12 / 1 | 0.0% / 3.0% / 11.8% / 47.04 / 0 | 0.0% / 3.7% / 15.1% / 47.66 / 0 |
| walk.expand | 0.9% / 3.4% / 20.4% / 2.83 / 6 | 1.5% / 3.1% / 17.1% / 0.18 / 6 | 1.5% / 3.1% / 17.4% / 0.18 / 11 |
| walk.remove1 | 92.9% / 69.2% / 22.1% / 0.59 / 26 | 93.5% / 72.8% / 21.0% / 0.07 / 25 | 93.4% / 72.1% / 22.2% / 0.07 / 36 |
| restarts per CPU-h | 20.6 {"repair_expired": 19} | 16.2 {"repair_expired": 15} | 53.4 {"repair_expired": 45, "stall_proposals": 4} |

## mc-cap3-root

map `aes-mixcolumns`, cap 3, start `root`, budget 180 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 99@3 99@3 98@3 97@3 97@3 | 98.0 | 97@3 | 99@3 | 92 | 208 | 2217 | 0 | 35 | 0 |
| v9 | 5/5 | 97@3 98@3 98@3 99@3 98@3 | 98.0 | 97@3 | 99@3 | 108 | 226 | 9473 | 0 | 38 | 0 |
| v9p | 5/5 | 97@3 97@3 98@3 97@3 98@3 | 97.0 | 97@3 | 98@3 | 104 | 228 | 7686 | 0 | 67 | 0 |

Runs whose final best has at most G gates:

| engine | ≤97 | ≤98 | ≤99 |
|---|---|---|---|
| v8 | 2 | 3 | 5 |
| v9 | 1 | 4 | 5 |
| v9p | 3 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 98 | 3/5 | 9.6 | 4/5 | 35.3 | 5/5 | 10.6 |
| best known | 97 | 2/5 | >180 | 1/5 | >180 | 3/5 | 134.2 |

**v8 vs v9**: paired by seed 2 wins / 1 ties / 2 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.50; move-mix TV distance 0.295 (proposals), 0.140 (CPU).

**v8 vs v9p**: paired by seed 1 wins / 2 ties / 2 losses (sign test p = 1.000); rank-sum p = 0.444 (exact), A12 = 0.32; move-mix TV distance 0.292 (proposals), 0.128 (CPU).

**v9 vs v9p**: paired by seed 0 wins / 3 ties / 2 losses (sign test p = 0.500); rank-sum p = 0.365 (exact), A12 = 0.26; move-mix TV distance 0.008 (proposals), 0.027 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 33.4% / 1.7% / 0.0% / 0.03 / 0 | 4.1% / 1.9% / 0.0% / 0.04 / 0 | 4.3% / 1.8% / 0.0% / 0.04 / 0 |
| depth3.anneal | 0.0% / 29.8% / 6.4% / 373.82 / 16 | 0.0% / 15.9% / 10.2% / 302.42 / 13 | 0.0% / 17.0% / 11.2% / 308.74 / 14 |
| lns.rebuild | 1.0% / 9.2% / 27.2% / 4.72 / 2 | 3.4% / 14.2% / 26.0% / 0.39 / 2 | 3.7% / 15.3% / 26.3% / 0.41 / 2 |
| structural.cores | 0.0% / 3.3% / 33.8% / 41.73 / 0 | 0.0% / 3.9% / 30.8% / 42.97 / 0 | 0.0% / 4.0% / 31.7% / 42.83 / 0 |
| structural.translate | 0.0% / 3.4% / 26.9% / 43.58 / 0 | 0.0% / 3.8% / 24.1% / 44.78 / 0 | 0.0% / 4.1% / 26.9% / 44.36 / 0 |
| walk.expand | 0.4% / 2.6% / 6.5% / 3.52 / 0 | 1.0% / 2.5% / 7.2% / 0.22 / 0 | 1.2% / 2.7% / 7.4% / 0.22 / 0 |
| walk.remove1 | 65.1% / 50.0% / 8.6% / 0.39 / 0 | 91.5% / 57.8% / 8.5% / 0.06 / 2 | 90.7% / 55.1% / 8.4% / 0.06 / 4 |
| restarts per CPU-h | 0.0 {} | 0.0 {} | 0.0 {} |

## sbox-bottom-cap4

map `aes-sbox-bottom`, cap 4, start `target`, budget 120 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 29@4 29@4 30@4 29@4 29@4 29@4 | 29.0 | 29@4 | 30@4 | 155 | 120 | 3837 | 0.0 | 61.5 | 0 |
| v9 | 6/6 | 29@4 29@4 29@4 29@4 29@4 29@4 | 29.0 | 29@4 | 29@4 | 151 | 117 | 11472 | 0.0 | 64.0 | 0 |
| v9p | 6/6 | 29@4 29@4 29@4 30@4 29@4 29@4 | 29.0 | 29@4 | 30@4 | 141 | 110 | 10636 | 0.0 | 69.0 | 0 |

Runs whose final best has at most G gates:

| engine | ≤29 | ≤30 |
|---|---|---|
| v8 | 5 | 6 |
| v9 | 6 | 6 |
| v9p | 5 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 29 | 5/6 | 35.1 | 6/6 | 21.8 | 5/6 | 12.5 |
| NIST | 38 | 6/6 | 0.2 | 6/6 | 0.1 | 6/6 | 0.1 |
| best known | 29 | 5/6 | 35.1 | 6/6 | 21.8 | 5/6 | 12.5 |

**v8 vs v9**: paired by seed 0 wins / 5 ties / 1 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.42; move-mix TV distance 0.366 (proposals), 0.046 (CPU).

**v8 vs v9p**: paired by seed 1 wins / 4 ties / 1 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.50; move-mix TV distance 0.365 (proposals), 0.041 (CPU).

**v9 vs v9p**: paired by seed 1 wins / 5 ties / 0 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.58; move-mix TV distance 0.001 (proposals), 0.009 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 40.3% / 2.5% / 0.0% / 0.02 / 0 | 3.7% / 2.4% / 0.0% / 0.04 / 0 | 3.8% / 2.3% / 0.0% / 0.04 / 0 |
| lns.rebuild | 0.8% / 11.4% / 21.1% / 3.53 / 4 | 3.2% / 14.0% / 20.3% / 0.29 / 8 | 3.3% / 13.6% / 20.6% / 0.28 / 7 |
| structural.cores | 0.0% / 4.8% / 51.7% / 34.51 / 0 | 0.0% / 6.0% / 45.0% / 29.34 / 0 | 0.0% / 6.1% / 31.8% / 20.18 / 0 |
| structural.translate | 0.0% / 4.3% / 17.8% / 37.53 / 0 | 0.0% / 5.2% / 15.7% / 38.75 / 0 | 0.0% / 5.0% / 12.5% / 38.37 / 0 |
| walk.expand | 0.5% / 4.4% / 5.4% / 2.30 / 2 | 1.8% / 4.2% / 4.2% / 0.16 / 5 | 1.8% / 4.0% / 4.2% / 0.15 / 4 |
| walk.remove1 | 58.4% / 72.6% / 11.4% / 0.31 / 21 | 91.2% / 68.2% / 10.8% / 0.05 / 15 | 91.1% / 69.0% / 10.8% / 0.05 / 16 |
| restarts per CPU-h | 0.0 {} | 0.0 {} | 0.0 {} |

## joltik-cap5-nist

map `joltik`, cap 5, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 6/6 | 44@5 45@4 44@5 44@5 44@5 44@5 | 44.0 | 44@5 | 45@4 | 40 | 27 | 1604 | 0.0 | 42.5 | 0 |
| v9 | 6/6 | 44@5 44@5 44@4 44@5 44@4 44@4 | 44.0 | 44@4 | 44@5 | 48 | 27 | 10876 | 0.5 | 50.0 | 0 |
| v9p | 6/6 | 44@4 44@5 44@5 44@5 44@4 44@5 | 44.0 | 44@4 | 44@5 | 48 | 28 | 11169 | 2.0 | 54.5 | 0 |

Runs whose final best has at most G gates:

| engine | ≤44 | ≤45 |
|---|---|---|
| v8 | 5 | 6 |
| v9 | 6 | 6 |
| v9p | 6 | 6 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 44 | 5/6 | 4.4 | 6/6 | 1.3 | 6/6 | 2.4 |
| best known | 44 | 5/6 | 4.4 | 6/6 | 1.3 | 6/6 | 2.4 |

**v8 vs v9**: paired by seed 0 wins / 2 ties / 4 losses (sign test p = 0.125); rank-sum p = 0.121 (exact), A12 = 0.21; move-mix TV distance 0.036 (proposals), 0.141 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 3 ties / 3 losses (sign test p = 0.250); rank-sum p = 0.273 (exact), A12 = 0.28; move-mix TV distance 0.036 (proposals), 0.140 (CPU).

**v9 vs v9p**: paired by seed 2 wins / 3 ties / 1 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.58; move-mix TV distance 0.003 (proposals), 0.009 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 5.5% / 18.0% / 0.7% / 2.17 / 16 | 2.1% / 3.9% / 1.1% / 0.14 / 11 | 2.0% / 4.0% / 1.1% / 0.14 / 17 |
| lns.rebuild | 1.4% / 9.4% / 46.7% / 4.43 / 7 | 2.7% / 12.0% / 42.1% / 0.34 / 9 | 2.5% / 11.3% / 40.6% / 0.32 / 8 |
| structural.cores | 0.1% / 3.3% / 29.7% / 40.40 / 0 | 0.0% / 3.6% / 30.4% / 42.30 / 0 | 0.0% / 4.0% / 34.9% / 41.98 / 0 |
| structural.translate | 0.1% / 3.2% / 20.2% / 41.55 / 0 | 0.0% / 3.5% / 18.0% / 43.21 / 0 | 0.0% / 4.0% / 17.9% / 42.57 / 0 |
| walk.expand | 0.8% / 3.0% / 18.3% / 2.51 / 0 | 1.5% / 3.3% / 23.9% / 0.17 / 1 | 1.4% / 3.3% / 23.3% / 0.16 / 0 |
| walk.remove1 | 92.2% / 63.1% / 31.9% / 0.46 / 4 | 93.8% / 73.6% / 30.5% / 0.06 / 10 | 94.0% / 73.4% / 30.1% / 0.05 / 5 |
| restarts per CPU-h | 34.5 {"repair_expired": 16} | 21.7 {"repair_expired": 10} | 33.0 {"repair_expired": 13, "stall_proposals": 2} |

## imc-cap6-nist95d9

map `aes-invmixcolumns`, cap 6, start `search/linear/seeds/aes-invmixcolumns/nist-g95-d9.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 110@6 108@6 109@6 107@6 106@6 | 108.0 | 106@6 | 110@6 | 220 | 523 | 821 | 0 | 146 | 0 |
| v9 | 5/5 | 104@6 110@6 107@6 104@6 106@6 | 106.0 | 104@6 | 110@6 | 222 | 544 | 6950 | 0 | 180 | 0 |
| v9p | 5/5 | 107@6 104@6 106@6 105@6 105@6 | 105.0 | 104@6 | 107@6 | 231 | 543 | 6975 | 0 | 220 | 0 |

Runs whose final best has at most G gates:

| engine | ≤104 | ≤105 | ≤106 | ≤107 | ≤108 | ≤109 | ≤110 |
|---|---|---|---|---|---|---|---|
| v8 | 0 | 0 | 1 | 2 | 3 | 4 | 5 |
| v9 | 2 | 2 | 3 | 4 | 4 | 4 | 5 |
| v9p | 1 | 3 | 4 | 5 | 5 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 108 | 3/5 | 354.9 | 4/5 | 13.7 | 5/5 | 17.6 |
| best known | 104 | 0/5 | >600 | 2/5 | >600 | 1/5 | >600 |

**v8 vs v9**: paired by seed 1 wins / 1 ties / 3 losses (sign test p = 0.625); rank-sum p = 0.262 (exact), A12 = 0.26; move-mix TV distance 0.011 (proposals), 0.046 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.040 (exact), A12 = 0.08; move-mix TV distance 0.008 (proposals), 0.055 (CPU).

**v9 vs v9p**: paired by seed 2 wins / 0 ties / 3 losses (sign test p = 1.000); rank-sum p = 0.833 (exact), A12 = 0.44; move-mix TV distance 0.003 (proposals), 0.011 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 1.0% / 2.9% / 0.0% / 4.04 / 0 | 0.9% / 2.4% / 0.0% / 0.33 / 0 | 1.0% / 2.3% / 0.0% / 0.30 / 0 |
| lns.rebuild | 4.9% / 23.7% / 41.4% / 7.06 / 49 | 6.0% / 22.2% / 37.6% / 0.46 / 60 | 5.7% / 21.2% / 35.5% / 0.46 / 52 |
| structural.cores | 0.1% / 3.1% / 72.9% / 41.33 / 0 | 0.0% / 3.2% / 71.6% / 45.29 / 0 | 0.0% / 3.5% / 74.4% / 44.44 / 0 |
| structural.translate | 0.1% / 3.2% / 6.4% / 43.86 / 1 | 0.0% / 3.3% / 6.5% / 46.61 / 0 | 0.0% / 3.5% / 5.3% / 46.15 / 0 |
| walk.expand | 0.9% / 6.4% / 10.9% / 10.25 / 26 | 0.8% / 3.7% / 8.6% / 0.57 / 23 | 0.8% / 3.9% / 8.3% / 0.57 / 28 |
| walk.remove1 | 93.0% / 60.8% / 12.5% / 0.95 / 78 | 92.3% / 65.2% / 12.6% / 0.09 / 81 | 92.5% / 65.6% / 12.6% / 0.09 / 84 |
| restarts per CPU-h | 0.0 {} | 0.0 {} | 2.7 {"stall_proposals": 2} |

## imc-cap5-nist96d8

map `aes-invmixcolumns`, cap 5, start `search/linear/seeds/aes-invmixcolumns/nist-g96-d8.json`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 140@5 167@5 144@5 162@5 139@5 | 144.0 | 139@5 | 167@5 | 322 | 391 | 1952 | 0 | 489 | 0 |
| v9 | 5/5 | 131@5 152@5 127@5 151@5 133@5 | 133.0 | 127@5 | 152@5 | 372 | 473 | 7605 | 0 | 615 | 0 |
| v9p | 5/5 | 131@5 148@5 128@5 139@5 130@5 | 131.0 | 128@5 | 148@5 | 470 | 585 | 8271 | 0 | 790 | 0 |

Runs whose final best has at most G gates:

| engine | ≤127 | ≤128 | ≤130 | ≤131 | ≤133 | ≤139 | ≤140 | ≤144 | ≤148 | ≤151 | ≤152 | ≤162 | ≤167 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 3 | 3 | 3 | 3 | 4 | 5 |
| v9 | 1 | 1 | 1 | 2 | 3 | 3 | 3 | 3 | 3 | 4 | 5 | 5 | 5 |
| v9p | 0 | 1 | 2 | 3 | 3 | 4 | 4 | 4 | 5 | 5 | 5 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 144 | 3/5 | 174.4 | 3/5 | 122.9 | 4/5 | 24.5 |
| best known | 118 | 0/5 | >600 | 0/5 | >600 | 0/5 | >600 |

**v8 vs v9**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.222 (exact), A12 = 0.24; move-mix TV distance 0.445 (proposals), 0.052 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.063 (exact), A12 = 0.14; move-mix TV distance 0.444 (proposals), 0.048 (CPU).

**v9 vs v9p**: paired by seed 1 wins / 1 ties / 3 losses (sign test p = 0.625); rank-sum p = 0.595 (exact), A12 = 0.38; move-mix TV distance 0.003 (proposals), 0.013 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 51.6% / 2.3% / 0.0% / 0.02 / 0 | 7.1% / 2.5% / 0.0% / 0.04 / 0 | 7.3% / 2.4% / 0.0% / 0.04 / 0 |
| lns.rebuild | 1.5% / 17.4% / 29.6% / 6.19 / 28 | 5.4% / 22.2% / 28.9% / 0.50 / 38 | 5.3% / 21.6% / 27.0% / 0.49 / 52 |
| structural.cores | 0.0% / 3.3% / 61.9% / 42.05 / 1 | 0.0% / 3.5% / 58.5% / 45.89 / 0 | 0.0% / 3.8% / 53.1% / 45.57 / 0 |
| structural.translate | 0.0% / 3.8% / 7.3% / 44.14 / 9 | 0.0% / 3.7% / 6.8% / 48.03 / 6 | 0.0% / 3.9% / 5.2% / 48.37 / 5 |
| walk.expand | 0.3% / 5.1% / 4.8% / 7.69 / 11 | 1.2% / 5.0% / 4.1% / 0.49 / 28 | 1.0% / 4.4% / 5.4% / 0.51 / 23 |
| walk.remove1 | 46.5% / 68.0% / 9.2% / 0.77 / 180 | 86.2% / 63.1% / 8.0% / 0.09 / 216 | 86.3% / 63.9% / 8.8% / 0.09 / 225 |
| restarts per CPU-h | 0.0 {} | 0.0 {} | 1.4 {"stall_proposals": 1} |

## fox4-cap7-nist

map `fox-mu4`, cap 7, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 123@7 123@7 124@7 124@7 123@7 | 123.0 | 123@7 | 124@7 | 83 | 76 | 942 | 3 | 115 | 0 |
| v9 | 5/5 | 122@7 122@7 124@6 122@7 123@6 | 122.0 | 122@7 | 124@6 | 96 | 84 | 8658 | 3 | 136 | 0 |
| v9p | 5/5 | 121@7 121@6 122@7 121@7 123@7 | 121.0 | 121@6 | 123@7 | 100 | 90 | 8982 | 3 | 164 | 0 |

Runs whose final best has at most G gates:

| engine | ≤121 | ≤122 | ≤123 | ≤124 |
|---|---|---|---|---|
| v8 | 0 | 0 | 3 | 5 |
| v9 | 0 | 3 | 4 | 5 |
| v9p | 3 | 4 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 123 | 3/5 | 537.1 | 4/5 | 107.2 | 5/5 | 67.8 |
| best known | 121 | 0/5 | >600 | 0/5 | >600 | 3/5 | 521.5 |

**v8 vs v9**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.056 (exact), A12 = 0.12; move-mix TV distance 0.040 (proposals), 0.084 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 1 ties / 4 losses (sign test p = 0.125); rank-sum p = 0.032 (exact), A12 = 0.06; move-mix TV distance 0.041 (proposals), 0.087 (CPU).

**v9 vs v9p**: paired by seed 1 wins / 0 ties / 4 losses (sign test p = 0.375); rank-sum p = 0.175 (exact), A12 = 0.22; move-mix TV distance 0.001 (proposals), 0.006 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 6.4% / 12.8% / 0.1% / 2.16 / 26 | 2.5% / 5.0% / 0.3% / 0.20 / 37 | 2.5% / 4.7% / 0.3% / 0.20 / 33 |
| lns.rebuild | 2.3% / 12.6% / 71.4% / 5.82 / 8 | 2.9% / 13.3% / 71.4% / 0.46 / 11 | 2.9% / 13.0% / 70.7% / 0.46 / 14 |
| structural.cores | 0.1% / 3.0% / 46.4% / 41.22 / 0 | 0.0% / 3.3% / 36.1% / 52.01 / 0 | 0.0% / 3.7% / 37.8% / 50.17 / 0 |
| structural.translate | 0.1% / 3.2% / 29.3% / 43.35 / 0 | 0.0% / 3.5% / 28.4% / 53.48 / 1 | 0.0% / 3.7% / 27.7% / 51.37 / 0 |
| walk.expand | 1.2% / 3.3% / 15.7% / 2.95 / 3 | 1.4% / 2.7% / 15.1% / 0.20 / 2 | 1.5% / 2.7% / 14.1% / 0.19 / 2 |
| walk.remove1 | 89.9% / 65.1% / 40.7% / 0.78 / 24 | 93.2% / 72.1% / 39.4% / 0.08 / 25 | 93.1% / 72.2% / 41.2% / 0.08 / 27 |
| restarts per CPU-h | 15.6 {"repair_expired": 12} | 18.4 {"repair_expired": 14} | 27.3 {"repair_expired": 19, "stall_proposals": 2} |

## twofish-cap7-nist

map `twofish`, cap 7, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 109@7 109@7 109@7 109@7 109@7 | 109.0 | 109@7 | 109@7 | 57 | 42 | 942 | 1 | 34 | 0 |
| v9 | 5/5 | 109@7 109@7 109@7 109@7 109@7 | 109.0 | 109@7 | 109@7 | 64 | 51 | 7267 | 1 | 50 | 0 |
| v9p | 5/5 | 109@7 109@7 109@7 109@7 109@7 | 109.0 | 109@7 | 109@7 | 64 | 51 | 8284 | 3 | 48 | 0 |

Runs whose final best has at most G gates:

| engine | ≤109 |
|---|---|
| v8 | 5 |
| v9 | 5 |
| v9p | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 109 | 5/5 | 138.8 | 5/5 | 14.3 | 5/5 | 13.2 |
| best known | 109 | 5/5 | 138.8 | 5/5 | 14.3 | 5/5 | 13.2 |

**v8 vs v9**: paired by seed 0 wins / 5 ties / 0 losses (sign test p = 1.000); rank-sum p = 1.000 (all tied), A12 = 0.50; move-mix TV distance 0.062 (proposals), 0.076 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 5 ties / 0 losses (sign test p = 1.000); rank-sum p = 1.000 (all tied), A12 = 0.50; move-mix TV distance 0.052 (proposals), 0.071 (CPU).

**v9 vs v9p**: paired by seed 0 wins / 5 ties / 0 losses (sign test p = 1.000); rank-sum p = 1.000 (all tied), A12 = 0.50; move-mix TV distance 0.012 (proposals), 0.014 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 9.5% / 10.9% / 0.0% / 1.34 / 7 | 3.4% / 3.9% / 0.1% / 0.12 / 13 | 4.5% / 4.4% / 0.1% / 0.10 / 7 |
| lns.rebuild | 2.6% / 14.1% / 64.9% / 6.25 / 7 | 3.5% / 14.6% / 67.5% / 0.44 / 4 | 3.6% / 15.0% / 66.2% / 0.42 / 12 |
| structural.cores | 0.1% / 3.5% / 41.1% / 41.38 / 0 | 0.0% / 3.7% / 35.5% / 46.99 / 0 | 0.0% / 3.9% / 38.4% / 46.35 / 0 |
| structural.translate | 0.1% / 3.4% / 17.5% / 43.30 / 0 | 0.0% / 3.9% / 15.6% / 48.78 / 0 | 0.0% / 4.2% / 16.9% / 48.08 / 0 |
| walk.expand | 0.8% / 3.2% / 15.8% / 4.63 / 1 | 1.1% / 2.5% / 16.3% / 0.25 / 1 | 1.0% / 2.5% / 15.9% / 0.24 / 1 |
| walk.remove1 | 86.9% / 65.0% / 34.6% / 0.87 / 5 | 92.0% / 71.4% / 35.1% / 0.08 / 6 | 90.8% / 70.1% / 34.3% / 0.08 / 4 |
| restarts per CPU-h | 20.9 {"repair_expired": 8} | 25.9 {"repair_expired": 10} | 90.0 {"repair_expired": 35} |

## clefia-m1-cap6-nist

map `clefia-m1`, cap 6, start `target`, budget 300 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 3/5 | 105@6 104@6 104@6 none none | 105.0 | 104@6 | 105@6 | 37 | 25 | 626 | 8 | 19 | 0 |
| v9 | 5/5 | 104@6 103@6 103@6 104@6 104@6 | 104.0 | 103@6 | 104@6 | 37 | 25 | 7392 | 42 | 21 | 0 |
| v9p | 5/5 | 104@6 103@6 103@6 103@6 103@6 | 103.0 | 103@6 | 104@6 | 27 | 14 | 7198 | 82 | 31 | 0 |

Runs whose final best has at most G gates:

| engine | ≤103 | ≤104 | ≤105 |
|---|---|---|---|
| v8 | 0 | 2 | 3 |
| v9 | 2 | 5 | 5 |
| v9p | 4 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 105 | 3/5 | 243.1 | 5/5 | 37.7 | 5/5 | 49.4 |
| best known | 103 | 0/5 | >300 | 2/5 | >300 | 4/5 | 144.9 |

**v8 vs v9**: paired by seed 0 wins / 1 ties / 4 losses (sign test p = 0.125); rank-sum p = 0.079 (exact), A12 = 0.12; move-mix TV distance 0.226 (proposals), 0.228 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.024 (exact), A12 = 0.04; move-mix TV distance 0.084 (proposals), 0.122 (CPU).

**v9 vs v9p**: paired by seed 0 wins / 3 ties / 2 losses (sign test p = 0.500); rank-sum p = 0.524 (exact), A12 = 0.30; move-mix TV distance 0.142 (proposals), 0.117 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 36.5% / 39.4% / 0.0% / 1.72 / 3 | 14.2% / 17.1% / 0.0% / 0.13 / 4 | 28.4% / 28.2% / 0.0% / 0.11 / 8 |
| lns.rebuild | 3.1% / 11.8% / 57.2% / 6.09 / 3 | 3.3% / 12.3% / 57.5% / 0.42 / 3 | 3.1% / 11.3% / 59.3% / 0.41 / 4 |
| structural.cores | 0.1% / 3.6% / 30.5% / 40.28 / 0 | 0.0% / 3.6% / 33.4% / 48.09 / 0 | 0.0% / 4.0% / 33.9% / 48.31 / 0 |
| structural.translate | 0.1% / 3.3% / 15.9% / 42.59 / 0 | 0.0% / 3.8% / 16.4% / 49.31 / 0 | 0.0% / 3.9% / 19.4% / 49.44 / 0 |
| walk.expand | 1.0% / 3.8% / 24.3% / 5.80 / 1 | 1.2% / 3.3% / 23.1% / 0.31 / 0 | 1.2% / 3.2% / 23.5% / 0.31 / 0 |
| walk.remove1 | 59.1% / 38.1% / 36.0% / 1.03 / 3 | 81.4% / 59.9% / 36.6% / 0.08 / 5 | 67.4% / 49.3% / 37.6% / 0.08 / 2 |
| restarts per CPU-h | 97.2 {"repair_expired": 23} | 512.7 {"repair_expired": 201} | 1082.4 {"repair_expired": 429} |

## fox8-cap10-nist

map `fox-mu8`, cap 10, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 917@10 564@10 534@10 533@10 531@10 | 534.0 | 531@10 | 917@10 | 79 | 79 | 261 | 6 | 103 | 0 |
| v9 | 5/5 | 702@10 526@10 516@10 512@10 515@10 | 516.0 | 512@10 | 702@10 | 190 | 197 | 2475 | 22 | 367 | 0 |
| v9p | 5/5 | 736@10 538@10 522@10 512@10 509@10 | 522.0 | 509@10 | 736@10 | 210 | 216 | 2581 | 22 | 352 | 0 |

Runs whose final best has at most G gates:

| engine | ≤509 | ≤512 | ≤515 | ≤516 | ≤522 | ≤526 | ≤531 | ≤533 | ≤534 | ≤538 | ≤564 | ≤702 | ≤736 | ≤917 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 3 | 3 | 4 | 4 | 4 | 5 |
| v9 | 0 | 1 | 2 | 3 | 3 | 4 | 4 | 4 | 4 | 4 | 4 | 5 | 5 | 5 |
| v9p | 1 | 2 | 2 | 2 | 3 | 3 | 3 | 3 | 3 | 4 | 4 | 4 | 5 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 534 | 3/5 | 437.6 | 4/5 | 52.6 | 3/5 | 39.6 |
| best known | 502 | 0/5 | >600 | 0/5 | >600 | 0/5 | >600 |

**v8 vs v9**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.095 (exact), A12 = 0.16; move-mix TV distance 0.254 (proposals), 0.201 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 0 ties / 5 losses (sign test p = 0.062); rank-sum p = 0.310 (exact), A12 = 0.28; move-mix TV distance 0.254 (proposals), 0.203 (CPU).

**v9 vs v9p**: paired by seed 3 wins / 1 ties / 1 losses (sign test p = 0.625); rank-sum p = 1.000 (exact), A12 = 0.50; move-mix TV distance 0.001 (proposals), 0.003 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 49.0% / 36.8% / 0.0% / 3.02 / 57 | 23.9% / 20.3% / 0.0% / 0.32 / 200 | 24.0% / 20.1% / 0.0% / 0.32 / 149 |
| lns.rebuild | 3.6% / 14.5% / 54.5% / 16.17 / 44 | 4.6% / 14.0% / 60.6% / 1.16 / 85 | 4.6% / 14.1% / 60.6% / 1.17 / 92 |
| structural.cores | 0.2% / 2.9% / 32.2% / 76.32 / 0 | 0.0% / 5.0% / 34.5% / 308.41 / 0 | 0.0% / 5.2% / 36.4% / 303.17 / 0 |
| structural.translate | 0.2% / 2.7% / 20.7% / 66.47 / 0 | 0.0% / 4.7% / 23.1% / 256.54 / 0 | 0.0% / 4.7% / 20.7% / 230.67 / 0 |
| walk.expand | 2.2% / 6.6% / 10.5% / 12.24 / 40 | 2.1% / 3.5% / 8.7% / 0.65 / 53 | 2.1% / 3.5% / 8.4% / 0.64 / 51 |
| walk.remove1 | 44.9% / 36.4% / 56.7% / 3.26 / 88 | 69.4% / 52.5% / 51.7% / 0.29 / 176 | 69.3% / 52.5% / 52.2% / 0.29 / 203 |
| restarts per CPU-h | 27.1 {"repair_expired": 21} | 159.3 {"repair_expired": 118} | 165.7 {"repair_expired": 123} |

## aria-cap8-nist

map `aria`, cap 8, start `target`, budget 600 s, mode quick

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 5/5 | 384@5 384@5 384@5 384@5 384@5 | 384.0 | 384@5 | 384@5 | 18 | 19 | 349 | 0 | 38 | 0 |
| v9 | 5/5 | 384@5 383@8 383@8 383@8 383@7 | 383.0 | 383@7 | 384@5 | 25 | 25 | 3619 | 0 | 60 | 0 |
| v9p | 5/5 | 384@5 383@7 384@5 383@7 383@8 | 383.0 | 383@7 | 384@5 | 24 | 24 | 3867 | 0 | 58 | 0 |

Runs whose final best has at most G gates:

| engine | ≤383 | ≤384 |
|---|---|---|
| v8 | 0 | 5 |
| v9 | 4 | 5 |
| v9p | 3 | 5 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s | v9 reached | v9 median CPU-s | v9p reached | v9p median CPU-s |
|---|---|---|---|---|---|---|---|
| weaker median | 384 | 5/5 | 5.2 | 5/5 | 0.8 | 5/5 | 1.4 |
| NIST | 387 | 5/5 | 0.0 | 5/5 | 0.0 | 5/5 | 0.0 |
| best known | 383 | 0/5 | >600 | 4/5 | 378.9 | 3/5 | 416.1 |

**v8 vs v9**: paired by seed 0 wins / 1 ties / 4 losses (sign test p = 0.125); rank-sum p = 0.048 (exact), A12 = 0.10; move-mix TV distance 0.009 (proposals), 0.014 (CPU).

**v8 vs v9p**: paired by seed 0 wins / 2 ties / 3 losses (sign test p = 0.250); rank-sum p = 0.167 (exact), A12 = 0.20; move-mix TV distance 0.012 (proposals), 0.010 (CPU).

**v9 vs v9p**: paired by seed 2 wins / 1 ties / 2 losses (sign test p = 1.000); rank-sum p = 1.000 (exact), A12 = 0.50; move-mix TV distance 0.002 (proposals), 0.006 (CPU).

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 | v9 | v9p |
|---|---|---|---|
| depth.repair | 0.8% / 2.8% / 1.9% / 10.28 / 1 | 0.9% / 2.1% / 0.9% / 0.55 / 1 | 0.9% / 2.0% / 0.9% / 0.50 / 0 |
| lns.rebuild | 3.1% / 14.2% / 67.5% / 13.62 / 2 | 3.3% / 13.9% / 68.8% / 0.99 / 0 | 3.4% / 14.3% / 68.7% / 0.98 / 4 |
| walk.expand | 3.5% / 6.1% / 43.9% / 5.16 / 3 | 4.1% / 5.7% / 41.0% / 0.33 / 3 | 4.2% / 5.9% / 40.5% / 0.33 / 4 |
| walk.remove1 | 92.6% / 76.9% / 45.6% / 2.46 / 7 | 91.7% / 78.2% / 45.3% / 0.20 / 15 | 91.5% / 77.8% / 45.2% / 0.20 / 12 |
| restarts per CPU-h | 0.0 {} | 1.3 {"repair_expired": 1} | 1.3 {"repair_expired": 1} |

## mc-campaign6/cap4

map `aes-mixcolumns`, cap 4, start `circuits/aes-mixcolumns/logs/aes-mixcolumns-xor89-depth4/seed.json`, budget 600 s, mode campaign

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 1/1 | 90@4 | 90.0 | 90@4 | 90@4 | 2 | 2 | 2413 | 0 | 128 | 0 |

Runs whose final best has at most G gates:

| engine | ≤90 |
|---|---|
| v8 | 1 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 90 | 1/1 | 292.7 |
| best known | 89 | 0/1 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 1.2% / 2.1% / 0.0% / 0.79 / 0 |
| lns.rebuild | 1.7% / 14.2% / 50.5% / 3.86 / 0 |
| structural.cores | 0.0% / 3.3% / 28.6% / 41.11 / 0 |
| structural.translate | 0.0% / 3.1% / 14.8% / 42.74 / 0 |
| walk.expand | 0.5% / 2.5% / 15.9% / 2.25 / 0 |
| walk.remove1 | 96.6% / 74.7% / 14.3% / 0.35 / 1 |
| restarts per CPU-h | 0.0 {} |

## mc-campaign6/cap5

map `aes-mixcolumns`, cap 5, start `root`, budget 600 s, mode campaign

| engine | runs | final bests | median gates | min | max | improv./CPU-h | gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | check failures |
|---|---|---|---|---|---|---|---|---|---|---|---|
| v8 | 1/1 | 89@5 | 89.0 | 89@5 | 89@5 | 117 | 18 | 1963 | 8 | 293 | 0 |

Runs whose final best has at most G gates:

| engine | ≤89 |
|---|---|
| v8 | 1 |

CPU seconds to reach a threshold (median over runs; `>` = fewer than half reached it):

| threshold | gates | v8 reached | v8 median CPU-s |
|---|---|---|---|
| weaker median | 89 | 1/1 | 82.5 |
| best known | 88 | 0/1 | >600 |

Search profile (pooled over runs): proposal share / CPU share / acceptance / ms per proposal / worker-best improvements:

| move | v8 |
|---|---|
| depth.repair | 2.6% / 6.2% / 0.4% / 1.13 / 23 |
| lns.rebuild | 1.1% / 9.3% / 42.5% / 3.97 / 9 |
| structural.cores | 0.0% / 3.0% / 21.4% / 40.47 / 0 |
| structural.translate | 0.0% / 3.1% / 16.4% / 42.06 / 0 |
| walk.expand | 0.8% / 3.1% / 19.6% / 1.76 / 3 |
| walk.remove1 | 95.3% / 75.4% / 21.9% / 0.38 / 20 |
| restarts per CPU-h | 16.2 {"repair_expired": 8} |

