import PhysicsOpenLT.AtomLargeN

/-!
# Helium cases of atomic convexity: PARTIAL reductions only

NOT a proof of `TargetN2` or `TargetN3` (the open helium cases of `StatementAtoms`).
Proved here (standard axioms only):

* `targetN2_of_noBinding3`: `TargetN2` follows from `atomEnergy 3 2 = atomEnergy 2 2`
  (the helium anion He⁻ does not bind).
* `targetN3_of_noBinding4`: `TargetN3` follows from `atomEnergy 4 2 = atomEnergy 3 2`
  (the helium dianion He²⁻ does not bind) ALONE; non-binding of He⁻ is not needed for `N = 3`.
* `targetN2_and_targetN3_of_noBinding`: both, from the two non-binding equalities.
* `helium_convex_of_noBinding`: with both equalities, `StatementAtoms` holds for helium at every `N ≥ 1`.

The two non-binding equalities are physics theorems that are NOT formalized here or in
LiebThirring (Lieb's bound, formalized there, only gives `atomEnergy 5 2 = atomEnergy 4 2`).
Literature (preprints, not peer reviewed; their statements were read but their proofs and units were
NOT checked against this file's definitions):
H. Liang, *Absence of binding for the helium anion*, arXiv:2611.19370 (E(3,2) = E(2,2));
A. Shelley, D. M. Tartakovsky, *A bound helium dianion does not exist*, hexagon:2611.00041
(computer-assisted, E(4,2) = E(3,2)); A. Shelley, C. Yang, D. M. Tartakovsky, *Sharp Ionization
Bounds for Helium and Lithium*, hexagon:2611.00325.

CREDIT: LiebThirring (Scott Armstrong, Amélie Loher, Apache-2.0) via this repository's
`atomEnergy_antitone`; problem: Lewin, C. R. Physique 26 (2025), Open Problem 2; Simon's
Problem 10A. The preprints above are cited as context only; nothing in this file uses them.
Apache-2.0.
-/

namespace PhysicsOpen.Coulomb.Helium

open PhysicsOpen.Coulomb

/-- Atomic convexity for helium (`Z = 2`) at `N = 2`. -/
def TargetN2 : Prop := atomEnergy 2 2 + atomEnergy 2 2 ≤ atomEnergy 1 2 + atomEnergy 3 2

/-- Atomic convexity for helium (`Z = 2`) at `N = 3`. -/
def TargetN3 : Prop := atomEnergy 3 2 + atomEnergy 3 2 ≤ atomEnergy 2 2 + atomEnergy 4 2

theorem targetN2_of_noBinding3 (h : atomEnergy 3 2 = atomEnergy 2 2) : TargetN2 := by
  unfold TargetN2
  rw [h, add_comm (atomEnergy 1 2)]
  exact add_le_add le_rfl (atomEnergy_antitone 2 (by norm_num : 1 ≤ 2))

theorem targetN3_of_noBinding4 (h : atomEnergy 4 2 = atomEnergy 3 2) : TargetN3 := by
  unfold TargetN3
  rw [h, add_comm (atomEnergy 2 2)]
  exact add_le_add le_rfl (atomEnergy_antitone 2 (by norm_num : 2 ≤ 3))

theorem targetN2_and_targetN3_of_noBinding (h3 : atomEnergy 3 2 = atomEnergy 2 2)
    (h4 : atomEnergy 4 2 = atomEnergy 3 2) : TargetN2 ∧ TargetN3 :=
  ⟨targetN2_of_noBinding3 h3, targetN3_of_noBinding4 h4⟩

/-- Both non-binding equalities (He⁻ and He²⁻) would give the full helium case of `StatementAtoms`:
`N = 1` is known, `N = 2, 3` are the two lemmas above, and `N ≥ 4 = 2Z` is Lieb's bound. -/
theorem helium_convex_of_noBinding (h3 : atomEnergy 3 2 = atomEnergy 2 2)
    (h4 : atomEnergy 4 2 = atomEnergy 3 2) (N : ℕ) (hN : 1 ≤ N) :
    atomEnergy N 2 + atomEnergy N 2 ≤ atomEnergy (N - 1) 2 + atomEnergy (N + 1) 2 := by
  by_cases h1 : N = 1
  · subst h1; exact statementAtoms_at_one 2
  by_cases h2 : N = 2
  · subst h2; exact targetN2_of_noBinding3 h3
  by_cases h3' : N = 3
  · subst h3'; exact targetN3_of_noBinding4 h4
  exact statementAtoms_of_two_mul_le 2 N (by norm_num) (by omega)

end PhysicsOpen.Coulomb.Helium
