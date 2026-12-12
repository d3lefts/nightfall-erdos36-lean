# NIGHTFALL · Erdős minimum overlap · 1b

**Research log v2 · 12 December 2026 · Computational certificate**

The enclosed equal-cell profile gives an upper bound of **0.380854895500517157**, rounded upward at 18 decimal places. Its exact maximum is

    13224609343046821613071484119988683 / 34723485241451659765797694201659392

This improves on the exact [Ivers #710](https://github.com/teorth/optimizationproblems/pull/710) value by about 1.34347 × 10⁻⁹ and the original [Wright #709](https://github.com/teorth/optimizationproblems/pull/709) value by about 1.34573 × 10⁻⁹. The comparison is specific to these witnesses. The accompanying Lean project now proves the continuous bound. Independent third-party review remains pending. No claim of optimality or global priority is made.

## Replay

Extract the archive and run the following commands in its directory. Only the Python standard library is needed. The saved output in receipt.txt was generated with CPython 3.12.16.

    python3 -B replay.py
    python3 -B tests.py

The replay checks the construction digest against claim.json, verifies all heights and the exact mass, compares both calculations at every shift, checks the peak, fraction and upward rounding, and compares with the published fractions. The tests compare both routes with literal sums on all legal profiles with D = 2 and 1 ≤ N ≤ 8, then exercise six invalid inputs. To also recompute both comparison fractions from their original data, provide the files in this order.

    python3 -B replay.py /path/to/709/construction.json /path/to/710/refined.json

The optional inputs are pinned by SHA-256 in replay.py. The shift sign for Ivers is reversed here, so −707 here equals +707 in #710.

## Why the finite check covers all real shifts

Divide [−1,1] into N = 6,848 intervals of length 2/N. On cell i set f = Hᵢ/D and g = 1 − f, with D = 2⁵⁴. Extend both functions by zero outside [−1,1]. The integer inequalities 0 ≤ Hᵢ ≤ D and identity 2ΣHᵢ = ND ensure the range condition and unit integral of each function.

Write M(x) = ∫ f(t)g(t+x) dt. For x = −2k/N, translating one grid onto the other yields M(x) = 2T(k)/(ND²), where

    T(k) = Σ H[i] (D − H[i−k])     over 0 ≤ i, i−k < N.

For a fractional shift k + θ with 0 ≤ θ ≤ 1, each source interval meets the two adjacent translated cells for lengths (1−θ)2/N and θ2/N, counting missing cells as zero. Thus M is the linear interpolation of the two grid values. It vanishes for |x| ≥ 2. The 2N−1 interior grid values and the two zero endpoints suffice. The maximum T is 423187498977498291618287491839637856 at exactly k = −336 and +336.

The packed product in verify.py convolves the heights with the reversed complements using a radix strictly larger than ND². Consequently no coefficient carries. The separate calculation in audit.py subtracts an integer autocorrelation from D times the appropriate prefix or suffix sum. Neither method uses floating point to evaluate the bound.

## Search and provenance

The seed was [Devin Wright’s 54,784-cell NIGHTFALL certificate](https://github.com/d3lefts/d3lefts/tree/5e8f9971b0c38d433e019375ab58c914f4184f90/research/erdos-minimum-overlap/2026-12-11), a refinement of QUANTÆGIS following Corollary Labs. The [Lucas (Luke) Ivers archive](https://doi.org/10.5281/zenodo.25111372) was used for comparison after construction. OpenAI ChatGPT conducted the new search and author-side computational checks for NIGHTFALL.

Averaging blocks of eight cells alone worsened the peak. The search then minimized a common upper limit on the signed overlaps under box and mass constraints. It repeatedly linearized near-maximum overlaps, used a primal-dual predictor-corrector solve, and corrected for the quadratic residual. An early restricted set missed a peak near lag 275, motivating expansion from 4,754 to 5,308 candidate shifts and full scans for acceptance. The final heights were clipped to [0,1], rounded on the D grid and repaired to exact mass by distributing the integer discrepancy over cells with heights between 0.1 and 0.9.

This package reproduces the witness and its verification. It does not include the exploratory optimizer. For other minimax correlation problems, test the same reduced-grid search with a full shift scan after every accepted step. The next experiment here is to split cells while constraining both signed peak shifts and retesting every intermediate lag.
