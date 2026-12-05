import Mathlib

/-!
# Crystallization of the 3D Lennard-Jones system, weak (energy-per-particle) form

Formal STATEMENT only (no proof is claimed). Open problem; see `README.md`.
Source: X. Blanc and M. Lewin, *The crystallization conjecture: a review*,
EMS Surv. Math. Sci. 2 (2015), arXiv:1504.01153.

## Modelling choices (read before reviewing)
* `V r = 4 (r⁻¹² - r⁻⁶)` (well depth 1 at `r = 2^{1/6}`), applied to Euclidean distances.
* `E N` is the infimum over configurations of `N` PAIRWISE DISTINCT points (at a collision the
  physical energy is `+∞`; Lean's `0⁻¹ = 0` junk would otherwise give a wrong finite value).
  It is a real infimum (`⨅` in `ℝ`), which is the true infimum only when the energies are bounded
  below; `LennardJonesSanity.lean` proves the bound `E N ≥ -N(N-1)/2`, so no junk value occurs.
* A periodic set is a finite union `⋃ⱼ (aⱼ + L)` of translates of a full-rank lattice
  `L ⊂ ℝ³` (`IsZLattice`) with distinct orbits. Its energy per particle is
  `(1/m) Σⱼ ½ Σ_{y ∈ P, y ≠ aⱼ} V(|aⱼ - y|)`, written with `tsum`. Lean's `tsum` is `0` on a
  non-summable family, so `Statement` explicitly ASKS for summability (this is proved for every
  periodic set in `LennardJonesLimit.lean`, `PeriodicSet.summable`).
* `Statement` asserts BOTH that `E N / N` converges and that the limit equals the energy per
  particle of some periodic set. Existence of the limit is a known theorem for stable, short-range
  potentials (Blanc–Lewin 2015 review, Section 1.3: Fekete's subadditive lemma, with
  `e_∞ = inf_N E(N)/N`; the review states that the Lennard-Jones potential is stable), so
  `Statement` is the energy-level question "is `e_∞` attained by a periodic set?". This is our own
  reformulation, a weaker variant of the crystallization conjecture of Blanc–Lewin (whose Sec. 2.1
  asks for convergence of the minimizers' empirical measures to a periodic measure); it is not
  stated in the review in this form. `StatementGivenLimit` is the literal weak form; it is implied
  by `Statement` (proved below).
-/

open Filter Topology

namespace PhysicsOpen.LennardJones

/-- Three-dimensional Euclidean space. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin 3)

/-- Lennard-Jones pair potential `4 (r^-12 - r^-6)`. -/
noncomputable def V (r : ℝ) : ℝ := 4 * (r ^ (-12 : ℤ) - r ^ (-6 : ℤ))

/-- Energy of `N` particles, each unordered pair counted once. -/
noncomputable def configEnergy {N : ℕ} (x : Fin N → Pt) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, V (dist (x i) (x j))

/-- `E N`: infimum of the energy over configurations of `N` pairwise distinct points. -/
noncomputable def E (N : ℕ) : ℝ :=
  ⨅ x : {x : Fin N → Pt // Function.Injective x}, configEnergy x.1

/-- A periodic set: finitely many (`m ≥ 1`) distinct orbits `a j + L` of a full-rank lattice `L`. -/
structure PeriodicSet where
  /-- The lattice of periods. -/
  L : Submodule ℤ Pt
  [disc : DiscreteTopology L]
  [lat : IsZLattice ℝ L]
  /-- Number of orbits (points per cell). -/
  m : ℕ
  m_pos : 0 < m
  /-- Orbit representatives. -/
  a : Fin m → Pt
  distinct : ∀ j k, j ≠ k → a j - a k ∉ L

namespace PeriodicSet

/-- The point set `⋃ j, a j + L`. -/
def pts (S : PeriodicSet) : Set Pt := {y | ∃ j, y - S.a j ∈ S.L}

/-- The other points of the set, seen from the representative `a j`. -/
abbrev others (S : PeriodicSet) (j : Fin S.m) : Type := {y : Pt // y ∈ S.pts ∧ y ≠ S.a j}

/-- Energy per particle: `(1/m) Σ_j (1/2) Σ_{y ∈ P \ {a j}} V(|a j - y|)`. -/
noncomputable def energyPerParticle (S : PeriodicSet) : ℝ :=
  (1 / (S.m : ℝ)) * ∑ j : Fin S.m, (1 / 2 : ℝ) * ∑' y : S.others j, V (dist (S.a j) y.1)

/-- The lattice sums defining the energy per particle converge absolutely. -/
def Summable' (S : PeriodicSet) : Prop :=
  ∀ j : Fin S.m, Summable (fun y : S.others j => V (dist (S.a j) y.1))

end PeriodicSet

/-- **Open problem (weak crystallization, 3D Lennard-Jones; Blanc–Lewin 2015).**
The thermodynamic energy per particle `lim E N / N` is attained by a periodic set. -/
def Statement : Prop :=
  ∃ S : PeriodicSet, S.Summable' ∧
    Tendsto (fun N : ℕ => E N / (N : ℝ)) atTop (𝓝 S.energyPerParticle)

/-- Literal weak form: IF `E N / N → e`, THEN some periodic set has energy per particle `e`. -/
def StatementGivenLimit : Prop :=
  ∀ e : ℝ, Tendsto (fun N : ℕ => E N / (N : ℝ)) atTop (𝓝 e) →
    ∃ S : PeriodicSet, S.Summable' ∧ S.energyPerParticle = e

theorem statementGivenLimit_of_statement (h : Statement) : StatementGivenLimit := by
  obtain ⟨S, hS, hlim⟩ := h
  intro e he
  exact ⟨S, hS, tendsto_nhds_unique hlim he⟩

end PhysicsOpen.LennardJones
