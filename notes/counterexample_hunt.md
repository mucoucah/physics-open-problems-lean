# Counterexample hunt for integer-charge convexity: heuristic notes (NOT a proof, NOT a claim)

Status: exploratory numerics only. Nothing in this file is formally verified, and nothing here
is claimed as new.

## 1. The far-apart identical-atom regime (heuristic)

Di Marino–Lewin–Nenna (arXiv:2409.08632) break convexity with six far-apart nuclei of small
fractional charge. The simplest integer-charge analogue uses `M` hydrogen nuclei at positions
`L·y_1, …, L·y_M` with `L → ∞`. For `N ≤ M` electrons, the expected configurations are `N`
neutral atoms and `k = M - N` bare protons. Heuristically, in atomic units,

    E(N) = -N/2 + C(M - N)/L + o(1/L),
    C(k) = min over k-subsets {i_1..i_k} of the sites of Σ_{a<b} 1/|y_{i_a} - y_{i_b}|.

The error terms are polarisation (`O(L⁻⁴)`), dispersion (`O(L⁻⁶)`) and exchange (exponentially
small). They are standard, but we have NOT checked them rigorously. The leading `-N/2` term is
affine in `N`, so the sign of the second difference of `E` at `N` is that of
`C(k+1) - 2C(k) + C(k-1)` with `k = M - N`. A convexity violation at order `1/L` would therefore
need the *restricted-site minimal Coulomb energy* `k ↦ C(k)` to fail to be discrete-convex.

## 2. Numerical search (Dec 5 2026)

The script is `restricted_coulomb_search.py`. It ran random starts with greedy hill-climbing for
`M = 4..8` sites in `ℝ³` (diameter normalised to 1; 150–300 starts per `M`, 400 steps each). The
objective was the most negative relative second difference `min_{k≥2} Δ²C(k)/C(k+1)`.

Result: **no violation was found**. The smallest value found stays positive: about `+0.014`,
at `M = 8`, `k = 7`. This suggests, but does not prove, that this naive integer-charge analogue
does not break convexity at leading order. That is consistent with the problem being open for
integer charges. We do not claim it explains why the Di Marino–Lewin–Nenna construction needs
fractional charges.

With unequal integer charges, ties between different ionisation patterns are generically absent,
because ionisation energies of different atoms do not coincide. The `1/L` Coulomb correction then
cannot reorder them at large `L`. So far-apart constructions seem to reduce to identical-atom
combinatorics like the above. This remark is also heuristic.

## 3. What a rigorous (certified) counterexample would need

A claimed violation `2E(N) > E(N-1) + E(N+1)` for a concrete molecule needs:

1. **Rigorous upper bounds** on `E(N-1)` and `E(N+1)`. These are variational: explicit
   antisymmetric trial states, with all integrals (kinetic, attraction, repulsion) enclosed by
   interval arithmetic.
2. **A rigorous lower bound** on `E(N)` that exceeds the average of those upper bounds. This is the
   hard part. It needs certified lower-bound methods (Temple/Lehmann–Goerisch type, which need a
   certified bound on the next spectral point, or a domain-decomposition/IMS argument). Very few
   certified lower bounds exist for `N ≥ 2` Coulomb systems.
3. In the far-apart regime, an explicit, rigorous `o(1/L)` control of all error terms (localisation
   error, polarisation, exchange) for a concrete `L`.
4. For a Lean-checked counterexample: every one of these bounds formalized. This is far beyond what
   LiebThirring currently provides, and would be a major project.

A non-certified numerical violation (e.g. from quantum-chemistry codes) would not count as a
disproof.
