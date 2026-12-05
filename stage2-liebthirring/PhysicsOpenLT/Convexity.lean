import Mathlib

-- NOTE: identical (apart from these comment lines) to `PhysicsOpen/Convexity.lean` from the root project (site pin), kept
-- here so that `Bridge.lean` can relate it to the LiebThirring library at the LiebThirring pin.

/-!
# Convexity of the Coulomb ground-state energy in the number of electrons (integer charges)

Formal STATEMENT only (no proof is claimed). Open problem; see `README.md`.

## CREDIT
The definitions in the section `Copied` are copied verbatim (names, bodies and docstrings) from
`LiebThirringAudit/Challenge/StabilityOfMatter.lean` of
  Scott Armstrong and Amélie Loher, *Stability of Matter in Lean* (LiebThirring),
  https://github.com/scottnarmstrong/LiebThirring, commit 8bf4656f07f5aaa227b0b850d77b16976915bbd4,
  licensed under the Apache License 2.0 (see `LICENSE` and `NOTICE` in this repository).
Only two things were changed: the namespace (to `PhysicsOpen.Coulomb`) and the removal of the
`@[expose]` attribute, which has no effect outside Lean's `module` system. The problem statement in the last
section (`Statement`, `StatementAtoms`, `molecularEnergy`) is new.

## Units and modelling choices (read before reviewing)
* Units of the copied definitions: kinetic term `-Δ` (that is `ħ²/(2m) = 1`), Coulomb coupling 1.
  The kinetic energy is the Fourier integral `∫ (2π)²|ξ|² |ψ̂(ξ)|²` (Mathlib's `𝓕` convention),
  which equals `∫ |∇ψ|²`.
* The source problem (Di Marino–Lewin–Nenna, arXiv:2409.08632) is written in atomic units
  (`-½Δ`). The two are related by the dilation `x ↦ x/2`: `H_au(z, R) ≅ 2 · H_(-Δ)(z, 2R)`
  as operators (unitarily equivalent), so `E_au(z, R, N) = 2 · E_(-Δ)(z, 2R, N)`.
  Because `Statement` quantifies over ALL distinct positions `R`, and convexity in `N` is
  invariant under multiplication by `2 > 0`, the two versions of the question are equivalent.
  This equivalence is NOT formalized here (pen-and-paper; reviewers should check it).
* The energy is the VARIATIONAL infimum of the quadratic form over normalized antisymmetric states
  with finite kinetic energy (the form domain). Lewin (C. R. Physique 26 (2025) 369-380, Section
  2.1.1) defines `E(V,N) = inf_Ψ ⟨Ψ|H(V,N)|Ψ⟩ = min σ(H(V,N))`, the infimum over the operator
  domain; the operator domain is a core for the form, so the two infima agree (standard; NOT
  formalized here, and Mathlib has no spectrum for unbounded operators).
* `groundStateEnergy` includes the nuclear repulsion `U(z,R)` as an `N`-independent constant, so
  `E(0) = U(z,R)` instead of the source's `E(V,0) = 0`. Adding a constant does not change convexity.
  (LiebThirring proves `groundStateEnergy 0 q M z R hR = U(z,R)`; see `stage2-liebthirring/`.)
* Spin: `q = 2` spin states per electron (spin-1/2), fermionic antisymmetry in space and spin jointly.
* Values live in `EReal`. LiebThirring proves they are finite (neither `⊤` nor `⊥`) for `q ≥ 1`
  and distinct nuclei, so the additive form of the inequality below carries no junk values.
* The inequality is written additively, `E(N) + E(N) ≤ E(N-1) + E(N+1)`, which for finite values
  is exactly `E(N) - E(N-1) ≤ E(N+1) - E(N)`.
-/

open MeasureTheory WithLp
open scoped ENNReal NNReal SchwartzMap

namespace PhysicsOpen.Coulomb

/-! ## Copied (Armstrong–Loher, Apache-2.0; verbatim except namespace) -/

/-- Euclidean three-dimensional position space, with Lebesgue measure. -/
def Position  : Type :=
  EuclideanSpace ℝ (Fin 3)

attribute [reducible] Position

/-- Euclidean space of N electron positions, with its product Lebesgue measure. -/
def Configuration (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin 3)

attribute [reducible] Configuration

/-- One of q spin labels for each of N electrons. -/
def SpinLabels (N q : ℕ) : Type :=
  Fin N → Fin q

attribute [reducible] SpinLabels

/-- Complex spin amplitudes with the Euclidean norm (sum over spin). -/
def SpinAmplitudes (N q : ℕ) : Type :=
  EuclideanSpace ℂ (SpinLabels N q)

attribute [reducible] SpinAmplitudes

/-- Square-integrable spin-valued wavefunctions modulo almost-everywhere equality. -/
def State (N q : ℕ) : Type :=
  Lp (SpinAmplitudes N q) 2 (volume : Measure (Configuration N))

attribute [reducible] State

/-- Position of electron i in a configuration. -/
def particlePosition {N : ℕ} (x : Configuration N) (i : Fin N) : Position :=
  toLp 2 (fun a => x (i, a))

/-- Permutation of electron positions. -/
def permutePositions {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : Configuration N) : Configuration N :=
  toLp 2 (fun ia => x (σ ia.1, ia.2))

/-- The same permutation acting on spin labels. -/
def permuteSpins {N q : ℕ} (σ : Equiv.Perm (Fin N))
    (s : SpinLabels N q) : SpinLabels N q :=
  fun i => s (σ i)

/-- Fermionic sign rule almost everywhere, for every permutation and spin label. -/
def antisymmetric {N q : ℕ} (ψ : State N q) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂(volume : Measure (Configuration N)),
    ∀ s : SpinLabels N q,
      ψ (permutePositions σ x) (permuteSpins σ s) =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ψ x s

/-- Extended kinetic energy, the Fourier integral of (2π)²|ξ|²|ψ̂(ξ)|². -/
noncomputable def kineticEnergy {N q : ℕ} (ψ : State N q) : ℝ≥0∞ :=
  ∫⁻ ξ : Configuration N,
    ENNReal.ofReal ((2 * Real.pi) ^ 2) * (‖ξ‖₊ : ℝ≥0∞) ^ 2 *
      (‖(Lp.fourierTransformₗᵢ (Configuration N) (SpinAmplitudes N q) ψ) ξ‖₊ : ℝ≥0∞) ^ 2

/-- Coulomb kernel 1/|x-y| in [0,∞], with value ∞ at x = y. -/
noncomputable def coulombKernel (x y : Position) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖x - y‖)⁻¹

/-- Electron repulsion, with each unordered pair counted once. -/
noncomputable def electronRepulsion {N : ℕ} (x : Configuration N) : ℝ≥0∞ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    coulombKernel (particlePosition x i) (particlePosition x j)

/-- Positive magnitude of electron–nucleus attraction for charges z. -/
noncomputable def attraction {N M : ℕ} (z : Fin M → ℝ≥0)
    (R : Fin M → Position) (x : Configuration N) : ℝ≥0∞ :=
  ∑ i : Fin N, ∑ k : Fin M,
    (z k : ℝ≥0∞) * coulombKernel (particlePosition x i) (R k)

/-- Nuclear repulsion, with each unordered pair counted once. -/
noncomputable def nuclearRepulsion {M : ℕ} (z : Fin M → ℝ≥0)
    (R : Fin M → Position) : ℝ≥0∞ :=
  ∑ k : Fin M, ∑ l ∈ Finset.univ.filter (fun l : Fin M => k < l),
    ((z k : ℝ≥0∞) * (z l : ℝ≥0∞)) * coulombKernel (R k) (R l)

/-- Unnormalized antisymmetric states with finite Fourier kinetic energy. -/
def FormDomain (N q : ℕ) : Type :=
  {ψ : State N q // antisymmetric ψ ∧ kineticEnergy ψ < ⊤}

attribute [reducible] FormDomain

/-- The real quadratic energy for distinct fixed nuclei, without normalization. -/
noncomputable def realEnergy {N q M : ℕ} (z : Fin M → ℝ≥0)
    (R : Fin M → Position) (_hR : Function.Injective R) (ψ : FormDomain N q) : ℝ :=
  (kineticEnergy (ψ : State N q)).toReal +
    (∫⁻ x : Configuration N,
      electronRepulsion x * (‖(ψ : State N q) x‖₊ : ℝ≥0∞) ^ 2).toReal +
    (nuclearRepulsion z R).toReal * ‖(ψ : State N q)‖ ^ 2 -
    (∫⁻ x : Configuration N,
      attraction z R x * (‖(ψ : State N q) x‖₊ : ℝ≥0∞) ^ 2).toReal

/-- Infimum over all normalized form-domain states; an empty set has value `⊤`. -/
noncomputable def groundStateEnergy (N q M : ℕ) (z : Fin M → ℝ≥0)
    (R : Fin M → Position) (hR : Function.Injective R) : EReal :=
  ⨅ ψ : {ψ : FormDomain N q // ‖(ψ : State N q)‖ = 1},
    (realEnergy z R hR ψ.val : EReal)

/-! ## The open problem (new) -/

/-- Total ground-state energy (electronic energy plus the constant nuclear repulsion) of `N`
spin-1/2 electrons (`q = 2`) around `M` static nuclei with integer charges `z` at distinct
positions `R`, in the units `-Δ`, Coulomb coupling 1. -/
noncomputable def molecularEnergy (N M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : EReal :=
  groundStateEnergy N 2 M (fun m => ((z m : ℕ) : ℝ≥0)) R hR

/-- **Open problem (Lewin, C. R. Physique 26 (2025), Open Problem 2, integer-charge case;
Di Marino–Lewin–Nenna, arXiv:2409.08632).**
For every molecule with `M ≥ 1` nuclei of positive INTEGER charges at distinct positions, and every
`N ≥ 1`, the ground-state energy is convex in the electron number at `N`:
`E(N) - E(N-1) ≤ E(N+1) - E(N)`.
A proof of `Statement` or of `¬ Statement` settles the formal question.
(The version with arbitrary positive real charges is false: arXiv:2409.08632.) -/
def Statement : Prop :=
  ∀ (M : ℕ) (z : Fin M → ℕ), 1 ≤ M → (∀ m, 1 ≤ z m) →
    ∀ (R : Fin M → Position) (hR : Function.Injective R) (N : ℕ), 1 ≤ N →
      molecularEnergy N M z R hR + molecularEnergy N M z R hR ≤
        molecularEnergy (N - 1) M z R hR + molecularEnergy (N + 1) M z R hR

/-- Ground-state energy of `N` spin-1/2 electrons around ONE nucleus of integer charge `Z` at the
origin (an atom or ion), units `-Δ`. -/
noncomputable def atomEnergy (N Z : ℕ) : EReal :=
  molecularEnergy N 1 (fun _ => Z) (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)

/-- **The single-atom case, `M = 1` (also open).** A proof of this is a PARTIAL result for
`Statement`, not a complete answer. -/
def StatementAtoms : Prop :=
  ∀ (Z : ℕ), 1 ≤ Z → ∀ (N : ℕ), 1 ≤ N →
    atomEnergy N Z + atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z

/-- Placing the single nucleus at the origin loses nothing: `Statement` with `M = 1` is
`StatementAtoms` up to a translation (translation invariance is NOT formalized here). The trivial
direction is formal: -/
theorem statementAtoms_of_statement (h : Statement) : StatementAtoms := by
  intro Z hZ N hN
  exact h 1 (fun _ => Z) le_rfl (fun _ => hZ) (fun _ => 0) _ N hN

end PhysicsOpen.Coulomb
