# physics-open-problems-lean

Lean 4 formal **statements** of two open problems in mathematical physics, plus formally verified
**sanity results** about those statements. **Neither open problem is solved here.** Everything
proved in this repository is a known (mostly elementary) fact; what is new is the Lean formalization.

| Problem | Lean statement | Status |
|---|---|---|
| Convexity in the electron number of the ground-state energy of atoms and molecules with **integer** nuclear charges | `PhysicsOpen.Coulomb.Statement` (all molecules), `PhysicsOpen.Coulomb.StatementAtoms` (single atoms) | **Open** |
| Weak crystallization of the 3D Lennard-Jones system (the energy per particle in the thermodynamic limit is attained by a periodic set) | `PhysicsOpen.LennardJones.Statement` | **Open** |

Results marked **partial** or **conditional** are not solutions. All proofs use only the standard axioms `propext`, `Classical.choice`, `Quot.sound` (checked with
`#print axioms`). There is no `sorry`, no `axiom`, no `native_decide` and no `decide := true`. The
statements are `def Statement : Prop := ...`, which avoids the word `sorry` entirely.

## Layout and versions

* Root project (statements and Lennard-Jones sanity results): Lean `v4.33.1`, Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`. This is the pin used by formal-conjectures commit `9097e2f9`.
  * `PhysicsOpen/Convexity.lean`: the convexity statement. The definitions are copied from
    LiebThirring; see Credits.
  * `PhysicsOpen/LennardJones.lean`: the Lennard-Jones statement.
  * `PhysicsOpen/LennardJonesSanity.lean`: sanity results.
  * `PhysicsOpen/LennardJonesLimit.lean`: stability, existence of the thermodynamic limit, convergence
    of all lattice sums, and the resulting exact reformulation of the statement.
  * `PhysicsOpen/LennardJonesUpper.lean`: every periodic set has energy per particle `≥ e∞`
    (the easy half of the weak crystallization question), and the sharpened reformulation `statement_iff_le`.
  * `PhysicsOpen/RestrictedCoulombSmall.lean`: **partial** result on the restricted-site minimal Coulomb
    energy `C(k)` used in `notes/counterexample_hunt.md` (small cases only; see section 1).
  * `PhysicsOpen/AxiomsCheck.lean`: prints `#print axioms` for the new theorems during the build.
* `stage2-liebthirring/`: a separate project at Lean `v4.35.0-rc2` that depends on the
  LiebThirring library (commit `8bf4656`). It holds the results about the convexity statement.
  * `PhysicsOpenLT/Convexity.lean`: a copy of the statement file. Only a comment header is added.
  * `PhysicsOpenLT/AtomSuperadditivity.lean`: superadditivity of the atomic energy, and convexity at `N = 1`.
  * `PhysicsOpenLT/Bridge.lean`: proves the copied definitions equal LiebThirring's (`rfl`), and transfers
    library facts to the statement.
  * `PhysicsOpenLT/MoleculeSuperadditivity.lean`: superadditivity of the electronic energy of any
    molecule, and the `N = 1` case of `Statement`.
  * `PhysicsOpenLT/AtomLargeN.lean`: atomic convexity for `N ≥ 2Z` (from Lieb's bound), the full
    hydrogen case `Z = 1`, and the reduction of `StatementAtoms` to `Z ≥ 2`, `2 ≤ N ≤ 2Z - 1`.
  * `PhysicsOpenLT/HeliumReductions.lean`: **partial**, conditional reductions of the two open helium cases
    (`Z = 2`, `N = 2, 3`) to non-binding of the helium anion and dianion (section 1).
  * `PhysicsOpenLT/AxiomsCheck.lean`: prints `#print axioms` for these theorems during the build.

Build: `lake exe cache get && lake build` in the root, and `lake build` in `stage2-liebthirring/`.

## 1. Convexity of the ground-state energy in the number of electrons

**Problem.** Lewin (C. R. Physique 26 (2025) 369–380, Open Problem 2) defines `E(V,N)` for `N`
spin-1/2 electrons in the potential `V(x) = -Σ_m z_m/|x-R_m|` of nuclei with charges `z_m ∈ ℕ`.
The question is whether `E(V,N) - E(V,N-1) ≤ E(V,N+1) - E(V,N)` for every `N`. He writes that the problem
"remains completely open for physical nuclei of integer charge". Di Marino, Lewin and Nenna
(arXiv:2409.08632) gave the first counterexample with small *fractional* charges (six nuclei, `N = 3`).
Simon's list (Problem 10A) asks the question for atoms. Carvalho Corso (arXiv:2611.40980,
v1 30 Nov 2026) proved convexity for one-dimensional fermions with convex non-increasing
interactions; that does not cover the three-dimensional Coulomb problem formalized here.

**Lean statement** (`PhysicsOpen/Convexity.lean`):

```lean
def Statement : Prop :=
  ∀ (M : ℕ) (z : Fin M → ℕ), 1 ≤ M → (∀ m, 1 ≤ z m) →
    ∀ (R : Fin M → Position) (hR : Function.Injective R) (N : ℕ), 1 ≤ N →
      molecularEnergy N M z R hR + molecularEnergy N M z R hR ≤
        molecularEnergy (N - 1) M z R hR + molecularEnergy (N + 1) M z R hR

def StatementAtoms : Prop :=
  ∀ (Z : ℕ), 1 ≤ Z → ∀ (N : ℕ), 1 ≤ N →
    atomEnergy N Z + atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z
```

Here `molecularEnergy N M z R hR = groundStateEnergy N 2 M z R hR` is the infimum of the energy
quadratic form over normalized antisymmetric `L²` states with `q = 2` spin values and finite kinetic energy.
The definitions are Armstrong–Loher's.

**Modelling choices** (also stated in the file):
1. *Units.* The definitions use `-Δ` (that is, `ħ²/2m = 1`) with Coulomb coupling 1, while the source uses atomic units
   (`-½Δ`). The dilation `x ↦ x/2` gives `H_au(z,R) ≅ 2·H_{-Δ}(z,2R)`. Since `Statement`
   quantifies over all positions, and convexity is invariant under multiplication by 2, the two
   questions are equivalent. This step is pen-and-paper and **not** formalized.
2. *Variational definition.* We take the infimum over the form domain. Lewin defines
   `E(V,N) = inf_Ψ ⟨Ψ|H|Ψ⟩ = min σ(H)` over the operator domain. These agree because the operator
   domain is a form core. This is standard, but **not** formalized (Mathlib has no spectrum of unbounded operators).
3. *Nuclear repulsion and `E(0)`.* `groundStateEnergy` includes the constant nuclear repulsion
   `U(z,R)`, so `E(0) = U`. `Bridge.lean` proves this, and proves that `Statement` is *equivalent* to the
   source's inequality for the real-valued electronic energy with `E(0) = 0` (`statement_iff_electronic`).
4. *Finiteness.* All energies are finite, neither `⊤` nor `⊥` (`molecularEnergy_ne_top/ne_bot`,
   from LiebThirring's stability-of-matter results). The `EReal` inequality therefore carries no junk values.

**Proved about it** (all known results, formalized):

| Lean name | Content | Origin |
|---|---|---|
| `PhysicsOpen.Coulomb.statementAtoms_of_statement` | `Statement → StatementAtoms` | trivial |
| `PhysicsOpen.Coulomb.groundStateEnergy_eq_lib` | the copied definitions equal LiebThirring's (`rfl`) | — |
| `PhysicsOpen.Coulomb.molecularEnergy_ne_top`, `_ne_bot` | energies are finite | LiebThirring |
| `PhysicsOpen.Coulomb.molecularEnergy_zero`, `electronicEnergy_zero` | `E(0) = U(z,R)`, electronic `E(0) = 0` | LiebThirring |
| `PhysicsOpen.Coulomb.statement_iff_electronic` | `Statement` ⇔ the source's real inequality | new (easy) |
| `PhysicsOpen.Coulomb.atomEnergy_antitone` | `N ↦ E_atom(N)` is nonincreasing | LiebThirring |
| `PhysicsOpenLT.atomicGroundStateEnergy_superadditive` | `E(k) + E(N-k) ≤ E(N)` for one nucleus, any real `Z ≥ 0`, any spin `q ≥ 1` | known, elementary; formalized here |
| `PhysicsOpenLT.atomicGroundStateEnergy_convex_at_one`, `PhysicsOpen.Coulomb.statementAtoms_at_one` | the **`N = 1` case** of `StatementAtoms`: `E(1) - E(0) ≤ E(2) - E(1)` for every atom | known, elementary; formalized here |

| `PhysicsOpenLT.groundStateEnergy_superadditive` | `E(k) + E(N-k) ≤ E(N) + U` for **any molecule** (any `M`, charges `z ≥ 0`, distinct positions, `q ≥ 1`) | known, elementary; formalized here |
| `PhysicsOpen.Coulomb.statement_at_one` | the **`N = 1` case of `Statement`** for every molecule | known, elementary; formalized here |
| `PhysicsOpen.Coulomb.atomEnergy_succ_eq` | `E(N+1) = E(N)` for an atom when `N ≥ 2Z` | Lieb 1984 via LiebThirring |
| `PhysicsOpen.Coulomb.statementAtoms_of_two_mul_le` | atomic convexity at every `N ≥ 2Z` | known consequence of Lieb's bound; formalized here |
| `PhysicsOpen.Coulomb.statementAtoms_hydrogen` | **`StatementAtoms` holds completely for `Z = 1`** (hydrogen and its ions, every `N ≥ 1`) | known consequence of Lieb's bound; formalized here |
| `PhysicsOpen.Coulomb.statementAtoms_iff_middle` | `StatementAtoms` ⇔ convexity for `Z ≥ 2`, `2 ≤ N ≤ 2Z - 1` only | formal reduction |

**Partial, conditional results** (new in this commit; neither is a solution):

| Lean name | Content |
|---|---|
| `PhysicsOpen.Coulomb.Helium.targetN2_of_noBinding3` | **If** `E(3,2) = E(2,2)` (He⁻ does not bind), **then** convexity holds for helium at `N = 2` |
| `PhysicsOpen.Coulomb.Helium.targetN3_of_noBinding4` | **If** `E(4,2) = E(3,2)` (He²⁻ does not bind), **then** convexity holds for helium at `N = 3` (He⁻ is not needed) |
| `PhysicsOpen.Coulomb.Helium.helium_convex_of_noBinding` | with both equalities, `StatementAtoms` holds for `Z = 2` at every `N ≥ 1` (uses the `N = 1` case and Lieb's bound for `N ≥ 4`) |

The two non-binding equalities are **hypotheses, not proved here, and not formalized anywhere that we use**.
They are *claimed* by recent unrefereed preprints, which we have read in abstract only and whose
proofs and unit conventions we have not checked against our definitions: H. Liang, *Absence of
binding for the helium anion*, arXiv:2611.19370 (claims `E(3,2) = E(2,2)`); A. Shelley and
D. M. Tartakovsky, *A bound helium dianion does not exist*, hexagon:2611.00041 (claims `E(4,2) = E(3,2)`;
computer-assisted, AI-assisted, no independent check recorded); A. Shelley, C. Yang and D. M. Tartakovsky,
*Sharp ionization bounds for helium and lithium*, hexagon:2611.00325. Nothing in the Lean code uses them.
So the helium cases remain open as far as this repository is concerned.

Restricted-site minimal Coulomb energy (`PhysicsOpen/RestrictedCoulombSmall.lean`, **partial**). For any finite
site set with symmetric nonnegative weights `w` (in particular the Coulomb weights `1/|y_a - y_b|` of distinct points),
`C(k) = min_{|S| = k} Σ_{a<b ∈ S} w a b` satisfies `C(k+1) - 2C(k) + C(k-1) ≥ 0` for `k ≤ 3`
(`second_diff_nonneg_small`), for `k = M - 1` (`second_diff_nonneg_top`), hence for every `k` when `M ≤ 5`
(`second_diff_nonneg_of_card_le_five`). **Not proved:** `4 ≤ k ≤ M - 2` for `M ≥ 6`. For arbitrary
symmetric `0/1` weights it is false (`M = 7`, `k = 5`, second difference `-1`; an explicit 7-vertex graph, checked by enumerating all subsets; the weights are not
distances of points), so a proof for Coulomb weights must use geometry. Numerical searches in
`notes/` found no violation for points. This concerns only the heuristic far-apart reduction in
`notes/counterexample_hunt.md`, not `Statement` itself.

What remains open for atoms is therefore exactly `Z ≥ 2`, `2 ≤ N ≤ 2Z - 1` (for helium `Z = 2`:
`N = 2, 3`), and for molecules every `N ≥ 2`. The known counterexample for fractional charges is
at `N = 3`. A heuristic note on why the far-apart construction of Di Marino–Lewin–Nenna does not
obviously transfer to integer charges is in `notes/counterexample_hunt.md` (numerics only, no claim).

## 2. Weak crystallization of the 3D Lennard-Jones system

**Problem.** Take `V(r) = 4(r⁻¹² - r⁻⁶)` and `E_N = inf Σ_{i<j} V(|x_i - x_j|)` over `N` points of `ℝ³`. The
limit `e_∞ = lim E_N/N` exists (Blanc–Lewin, *The crystallization conjecture: a review*, EMS Surv.
Math. Sci. 2015, arXiv:1504.01153, Section 1.3). The question is whether `e_∞` is the energy per particle of a periodic
set: finitely many translates of a full-rank lattice. The review calls the crystallization problem for
such potentials "completely open in dimension three".

**Lean statement** (`PhysicsOpen/LennardJones.lean`):

```lean
def Statement : Prop :=
  ∃ S : PeriodicSet, S.Summable' ∧
    Tendsto (fun N : ℕ => E N / (N : ℝ)) atTop (𝓝 S.energyPerParticle)
```

This asserts both that the limit exists, which is known, and that it is attained by a periodic set, which is open.
`StatementGivenLimit` is the literal form "if `E_N/N → e` then some periodic set has energy `e`",
and `statementGivenLimit_of_statement` proves that `Statement` implies it.

**Modelling choices.** Configurations have pairwise distinct points, because Lean's `0⁻¹ = 0` would otherwise
give collisions a finite energy. `E N` is a real infimum, and `E_ge` shows it is bounded below, so it is genuine.
The periodic-set energy is a `tsum`, and summability is required explicitly, because `tsum` of a non-summable
family is `0` in Lean.

**Proved** (known facts, formalized; `PhysicsOpen/LennardJonesSanity.lean`):
`neg_one_le_V` (`V ≥ -1`), `V_well` (`V(2^{1/6}) = -1`), `E_ge` (`E_N ≥ -#pairs`, which is inequality (7) of the review),
`E_eq_of_le_four` (`E_N = -(number of pairs)` for `N ≤ 4`, attained by a regular tetrahedron of side `2^{1/6}`),
`E_two = -1`, `E_three = -3`, `E_four = -6`, and `cubic : PeriodicSet` (the type is inhabited).

**Proved** (known theorems, formalized here;
`PhysicsOpen/LennardJonesLimit.lean`):

| Lean name | Content |
|---|---|
| `E_subadditive` | `E(n+m) ≤ E(n) + E(m)` (`V ≤ 0` beyond distance 1, so far-apart clusters glue for free) |
| `E_ge_linear` | **stability**: `E(N) ≥ -C0² · N`, explicit `C0 = 125 Σ_k k⁻³` (volume-packing bound + shell sum) |
| `tendsto_E_div` | **the thermodynamic limit exists**: `E(N)/N → e∞` (Fekete, Mathlib's `Subadditive.tendsto_lim`) |
| `eInf_le`, `neg_C0_sq_le_eInf`, `eInf_le_neg_three_halves` | `eInf_le : e∞ ≤ E(N)/N` (`e∞ = inf E(N)/N` follows since `e∞` is the limit), and `-C0² ≤ e∞ ≤ -3/2` |
| `PeriodicSet.summable` | the lattice sums converge for **every** periodic set (Mathlib's `ZLattice.summable_norm_sub_zpow`) |
| `statement_iff` | hence `Statement ⇔ ∃ S : PeriodicSet, S.energyPerParticle = e∞` |
| `statementGivenLimit_iff` | the literal weak form is equivalent to `Statement` |
| `eInf_le_energyPerParticle` | **every** periodic set `S` has `e∞ ≤ S.energyPerParticle` (patches of `S` are admissible configurations; Tannery/dominated convergence) |
| `statement_iff_le` | hence `Statement ⇔ ∃ S : PeriodicSet, S.energyPerParticle ≤ e∞` |

So the formal statement now carries no analytic side conditions: what remains open is exactly
whether the infimum `e∞` is the energy per particle of some periodic set. Crystallization itself is
untouched.

The new upper bound `eInf_le_energyPerParticle` only says that no periodic set beats `e∞`, which is
the easy direction (a periodic set can be truncated to finite configurations). The open problem is the
other direction: that some periodic set **attains** `e∞`. `statement_iff_le` records that this is
equivalent to finding a periodic set with energy per particle `≤ e∞`.

## What is *not* done (good next steps)

* A Lean proof of the dilation equivalence between `-Δ` and atomic units, and of form-domain = operator-domain infima.
* ~~Convexity at `N = 1` for molecules~~ (done, `MoleculeSuperadditivity.lean`).
* The remaining atomic cases `Z ≥ 2`, `2 ≤ N ≤ 2Z - 1` are the open problem itself.
* ~~Summability of the lattice sums for every periodic set, and existence of the limit `E_N/N` in Lean~~
  (done, see `LennardJonesLimit.lean`). ~~`e∞ ≤ S.energyPerParticle` for every periodic set `S`~~
  (done, `LennardJonesUpper.lean`). Next: the 1D Lennard-Jones crystallization theorem as a sanity check.
* The helium non-binding equalities `E(3,2) = E(2,2)` and `E(4,2) = E(3,2)` (conditional reductions are in
  `HeliumReductions.lean`), and the range `4 ≤ k ≤ M - 2`, `M ≥ 6`, for the restricted Coulomb energy.

## Credits and licence

* **Scott Armstrong and Amélie Loher**, LiebThirring (Apache-2.0),
  <https://github.com/scottnarmstrong/LiebThirring>. Our definitions are copied from their audited
  challenge file, and the stage-2 results rest on their library. Two proofs are adapted from theirs.
  See `NOTICE`.
* Problem sources: M. Lewin, *Some open mathematical problems concerning charged quantum particles*,
  C. R. Physique 26 (2025) 369–380, doi:10.5802/crphys.249; S. Di Marino, M. Lewin, L. Nenna,
  *Ground state energy is not always convex in the number of electrons*, arXiv:2409.08632;
  X. Blanc, M. Lewin, *The crystallization conjecture: a review*, arXiv:1504.01153.
* Licence: Apache-2.0 (see `LICENSE` and `NOTICE`).

Nothing here claims a solution of either open problem.
