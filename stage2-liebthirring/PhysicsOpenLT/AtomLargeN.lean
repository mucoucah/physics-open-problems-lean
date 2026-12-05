import PhysicsOpenLT.Bridge
import LiebThirring.Ionization.BindingBound

/-!
# Convexity for atoms when `N ≥ 2Z`, and the complete hydrogen case `Z = 1`

* `atomEnergy_succ_eq`: for `N ≥ 2Z` an atom cannot bind one more electron,
  `E(N + 1) = E(N)` (Lieb's bound `N < 2Z + 1`, Lieb 1984, as formalized in LiebThirring's
  `electron_count_lt_of_atomic_binding`, plus their monotonicity theorem).
* `statementAtoms_of_two_mul_le`: hence convexity `E(N) - E(N-1) ≤ E(N+1) - E(N)` holds at every
  `N ≥ 2Z` (the right side is `0`, the left side is `≤ 0` by monotonicity).
* `statementAtoms_hydrogen`: for `Z = 1` this covers every `N ≥ 2`; with the `N = 1` case
  (`statementAtoms_at_one`) the atomic statement holds for hydrogen and all its ions, for ALL `N`.

STATUS: KNOWN. This is an immediate consequence of Lieb's 1984 bound; it is NOT progress on the
open problem, whose remaining atomic cases are `Z ≥ 2`, `2 ≤ N ≤ 2Z - 1`. New here: only the Lean
formalization, which reduces `StatementAtoms` to those finitely many `N` per `Z`
(`statementAtoms_iff_middle`).

CREDIT: Lieb's bound and monotonicity are theorems of the LiebThirring library of Scott Armstrong
and Amélie Loher (https://github.com/scottnarmstrong/LiebThirring, commit 8bf4656, Apache-2.0).
-/

open scoped ENNReal NNReal

namespace PhysicsOpen.Coulomb

theorem atomEnergy_succ_le (Z N : ℕ) : atomEnergy (N + 1) Z ≤ atomEnergy N Z :=
  atomEnergy_antitone Z (Nat.le_succ N)

/-- No binding beyond `2Z` electrons: `E(N + 1) = E(N)` for `N ≥ 2Z` (Lieb's bound). -/
theorem atomEnergy_succ_eq (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 2 * Z ≤ N) :
    atomEnergy (N + 1) Z = atomEnergy N Z := by
  refine le_antisymm (atomEnergy_succ_le Z N) (not_lt.1 fun h => ?_)
  have hb : LiebThirring.atomicGroundStateEnergy (N + 1) 2 (Z : ℝ≥0) <
      LiebThirring.atomicGroundStateEnergy (N + 1 - 1) 2 (Z : ℝ≥0) := by
    rw [Nat.add_sub_cancel]; exact h
  have hlt := LiebThirring.electron_count_lt_of_atomic_binding 2 (by norm_num) (N + 1)
    (Z : ℝ≥0) (by exact_mod_cast hZ) hb
  have hN' : (2 * (Z : ℝ)) ≤ N := by exact_mod_cast hN
  push_cast at hlt
  linarith

/-- Convexity holds for every atom at every `N ≥ 2Z`. -/
theorem statementAtoms_of_two_mul_le (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 2 * Z ≤ N) :
    atomEnergy N Z + atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z := by
  rw [atomEnergy_succ_eq Z N hZ hN]
  exact add_le_add (atomEnergy_antitone Z (Nat.sub_le N 1)) le_rfl

/-- **Hydrogen (`Z = 1`): the atomic convexity statement holds for every `N ≥ 1`.** -/
theorem statementAtoms_hydrogen (N : ℕ) (hN : 1 ≤ N) :
    atomEnergy N 1 + atomEnergy N 1 ≤ atomEnergy (N - 1) 1 + atomEnergy (N + 1) 1 := by
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h; exact statementAtoms_at_one 1
  · exact statementAtoms_of_two_mul_le 1 N le_rfl (by omega)

/-- `StatementAtoms` is equivalent to its finitely-many-`N`-per-`Z` core:
`Z ≥ 2` and `2 ≤ N ≤ 2Z - 1`. -/
theorem statementAtoms_iff_middle : StatementAtoms ↔
    ∀ Z : ℕ, 2 ≤ Z → ∀ N : ℕ, 2 ≤ N → N < 2 * Z →
      atomEnergy N Z + atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z := by
  constructor
  · intro h Z hZ N hN _
    exact h Z (by omega) N (by omega)
  · intro h Z hZ N hN
    rcases Nat.eq_or_lt_of_le hN with h1 | h1
    · subst h1; exact statementAtoms_at_one Z
    · by_cases hlt : N < 2 * Z
      · rcases Nat.eq_or_lt_of_le hZ with hz | hz
        · subst hz; omega
        · exact h Z hz N h1 hlt
      · exact statementAtoms_of_two_mul_le Z N hZ (by omega)

end PhysicsOpen.Coulomb
