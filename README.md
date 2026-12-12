# A 6,848-cell upper bound for the Erdős minimum overlap constant

Devin Wright · NIGHTFALL · 12 December 2026

For the [continuous minimum overlap problem, entry 1b](https://github.com/teorth/optimizationproblems/blob/420acaf953f77b6d17b9d6ea78f8141d03e77cf7/constants/1b.md), the result is

$$
C_{1b}\leq\frac{13224609343046821613071484119988683}{34723485241451659765797694201659392}
<0.380854895500517157.
$$

## Statement and scope

For a measurable function $f$ supported on $[-1,1]$ with values in $[0,1]$ and integral one, let $g$ equal $1-f$ on the interval and zero elsewhere. The goal is to make the largest overlap $\int_{-1}^1 f(t)g(t+x)\,dt$ as small as possible. The admissible shift range is $[-2,2]$.

[Challenge.lean](Challenge.lean) states two results independently of the implementation. [Solution.lean](Solution.lean) proves them.

- `Nightfall.continuous` produces a single admissible pair of functions whose overlap is at most the fraction above for **every** real shift, including the endpoints and shifts with no overlap. The statement uses standard objects from mathlib.
- `Nightfall.upper_bound` shows that any universal lower guarantee for the supremum of the overlap of all admissible profiles is at most this fraction and strictly below the displayed decimal. Applying this to the largest such guarantee gives the stated bound.

This is an upper bound only. Optimality, lower bounds, priority and equivalence with discrete asymptotic formulations are outside the proof. The numerical margin over the [Ivers profile](https://doi.org/10.5281/zenodo.25111372) is about 1.34 × 10⁻⁹. That comparison is separate from the formal theorem. The small grid makes this instance inexpensive to replay with exact arithmetic.

## Construction

Group consecutive sets of eight cells of the [54,784-cell NIGHTFALL profile](https://github.com/d3lefts/d3lefts/tree/5e8f9971b0c38d433e019375ab58c914f4184f90/research/erdos-minimum-overlap/2026-12-11), a refinement of QUANTÆGIS following Corollary Labs. Reoptimize the heights and enforce exact mass on the denominator $2^{54}$ grid. The [search notes and data](certificate-data/README.md) document this process. The Ivers profile was used for comparison after construction. The search code is unnecessary for the proof and is omitted.

Lean checks 107 pairs of 64-cell blocks and 214 output blocks using 128 bits per coefficient. The radix is strictly larger than the worst-case coefficient. Hence no carries corrupt adjacent coefficients. All 13,695 signed overlaps are bounded by the integer cap 423187498977498291618287491839637856 before normalization. The overlap varies affinely between consecutive grid shifts because each translated cell overlaps at most two original cells there, with complementary linear weights. This proves the uniform bound even at non-grid shifts. The code uses J. P. Samar’s [block convolution and real-variable proofs](https://github.com/jsamar/erdos36-upper-bound-lean4/tree/aed3a50787937b0f6822c9d0280a14ed90318d84). The new witness, its certificate instance and the two target statements are specific to this project.

## Verification

Use the pinned Lean 4.36.0 toolchain with Lake, Git and Python 3.12. On Linux with the bundled checkers, run the following command to regenerate the proof export and check it.

    bash replay.sh

For the finite check alone, only the Python standard library is required.

    python3 -B generate.py --check
    python3 -B certificate-data/replay.py

Comparator uses [comparator.json](comparator.json). The two intentional placeholders in Challenge specify the obligations. The proved Solution declarations have no placeholders and use only propext, Classical.choice and Quot.sound. The author-side checks do not constitute independent review. The committed Lean literals determine the witness even if the generator is never run.

## Credits and review

The Lean development is licensed under Apache-2.0. See [NOTICE](NOTICE) for adaptations of Samar’s work and [the inherited MIT notice](certificate-data/LICENSE) for the earlier inputs.

Devin Wright provided this disclosure for the result.

> OpenAI ChatGPT assisted with the numerical search, certificate preparation, Lean formalization, verification and submission text. I personally reviewed and verified the mathematical claims, references and supporting information. Independent third-party replay is welcome.
