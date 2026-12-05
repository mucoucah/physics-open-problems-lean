import PhysicsOpenLT.Convexity
import PhysicsOpenLT.AtomSuperadditivity

/-!
# Bridge: the statement's copied definitions are LiebThirring's definitions

`PhysicsOpen.Coulomb` copies LiebThirring's definitions verbatim; here we check by `rfl` that the
copies are definitionally equal to the library's, and transfer library facts to the statement:

* `molecularEnergy_ne_top`, `molecularEnergy_ne_bot`: all energies are finite (LiebThirring's
  `groundStateEnergy_ne_top_ne_bot`, which rests on their stability-of-matter theorem).
* `molecularEnergy_zero`: `E(0)` is the nuclear repulsion (LiebThirring's `groundStateEnergy_vacuum`).
* `statement_iff_electronic`: `Statement` is EXACTLY the source's inequality
  `E(N) - E(N-1) ≤ E(N+1) - E(N)` for the real-valued ELECTRONIC energy with `E(0) = 0`
  (this settles the `N = 0` convention and the EReal-junk question).
* `atomEnergy_antitone`: atomic energies are nonincreasing in `N` (LiebThirring).
* `statementAtoms_at_one`: the `N = 1` case of `StatementAtoms`, from `AtomSuperadditivity`.
-/

open scoped ENNReal NNReal

namespace PhysicsOpen.Coulomb

theorem groundStateEnergy_eq_lib (N q M : ℕ) (z : Fin M → ℝ≥0) (R : Fin M → Position)
    (hR : Function.Injective R) :
    groundStateEnergy N q M z R hR = LiebThirring.groundStateEnergy N q M z R hR := rfl

theorem nuclearRepulsion_eq_lib {M : ℕ} (z : Fin M → ℝ≥0) (R : Fin M → Position) :
    nuclearRepulsion z R = LiebThirring.nuclearRepulsion z R := rfl

theorem atomEnergy_eq_lib (N Z : ℕ) :
    atomEnergy N Z = LiebThirring.atomicGroundStateEnergy N 2 (Z : ℝ≥0) := rfl

theorem molecularEnergy_ne_top (N M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : molecularEnergy N M z R hR ≠ ⊤ :=
  (LiebThirring.groundStateEnergy_ne_top_ne_bot 2 (by norm_num) N M _ R hR).1

theorem molecularEnergy_ne_bot (N M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : molecularEnergy N M z R hR ≠ ⊥ :=
  (LiebThirring.groundStateEnergy_ne_top_ne_bot 2 (by norm_num) N M _ R hR).2

/-- Nuclear repulsion `U(z,R)` as a real number. -/
noncomputable def nuclearU (M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position) : ℝ :=
  (nuclearRepulsion (fun m => ((z m : ℕ) : ℝ≥0)) R).toReal

theorem molecularEnergy_zero (M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : molecularEnergy 0 M z R hR = (nuclearU M z R : EReal) :=
  LiebThirring.groundStateEnergy_vacuum 2 (by norm_num) M _ R hR

/-- The real-valued ELECTRONIC ground-state energy (total minus nuclear repulsion). -/
noncomputable def electronicEnergy (N M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : ℝ :=
  (molecularEnergy N M z R hR).toReal - nuclearU M z R

/-- The source's convention `E(V,0) = 0` holds for the electronic energy. -/
theorem electronicEnergy_zero (M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) : electronicEnergy 0 M z R hR = 0 := by
  rw [electronicEnergy, molecularEnergy_zero, EReal.toReal_coe, sub_self]

theorem ereal_convex_iff {x y w : EReal} (hx : x ≠ ⊤) (hx' : x ≠ ⊥) (hy : y ≠ ⊤) (hy' : y ≠ ⊥)
    (hw : w ≠ ⊤) (hw' : w ≠ ⊥) (c : ℝ) :
    x + x ≤ y + w ↔ (x.toReal - c) - (y.toReal - c) ≤ (w.toReal - c) - (x.toReal - c) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, x = a := ⟨x.toReal, (EReal.coe_toReal hx hx').symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, y = b := ⟨y.toReal, (EReal.coe_toReal hy hy').symm⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, w = d := ⟨w.toReal, (EReal.coe_toReal hw hw').symm⟩
  simp only [EReal.toReal_coe]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- `Statement` is exactly the source's question for the real electronic energy with `E(0) = 0`. -/
theorem statement_iff_electronic : Statement ↔
    ∀ (M : ℕ) (z : Fin M → ℕ), 1 ≤ M → (∀ m, 1 ≤ z m) →
      ∀ (R : Fin M → Position) (hR : Function.Injective R) (N : ℕ), 1 ≤ N →
        electronicEnergy N M z R hR - electronicEnergy (N - 1) M z R hR ≤
          electronicEnergy (N + 1) M z R hR - electronicEnergy N M z R hR := by
  unfold Statement electronicEnergy
  refine forall_congr' fun M => forall_congr' fun z => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun R => forall_congr' fun hR =>
      forall_congr' fun N => forall_congr' fun _ => ?_
  exact ereal_convex_iff (molecularEnergy_ne_top _ _ _ _ _) (molecularEnergy_ne_bot _ _ _ _ _)
    (molecularEnergy_ne_top _ _ _ _ _) (molecularEnergy_ne_bot _ _ _ _ _)
    (molecularEnergy_ne_top _ _ _ _ _) (molecularEnergy_ne_bot _ _ _ _ _) _

/-- Atomic energies are nonincreasing in the electron number (LiebThirring's theorem). -/
theorem atomEnergy_antitone (Z : ℕ) : Antitone (fun N => atomEnergy N Z) :=
  LiebThirring.atomicGroundStateEnergy_antitone 2 (by norm_num) (Z : ℝ≥0)

/-- **The `N = 1` instance of `StatementAtoms`** (known; formalized). -/
theorem statementAtoms_at_one (Z : ℕ) :
    atomEnergy 1 Z + atomEnergy 1 Z ≤ atomEnergy 0 Z + atomEnergy 2 Z :=
  PhysicsOpenLT.atomicGroundStateEnergy_convex_at_one 2 (by norm_num) (Z : ℝ≥0)

end PhysicsOpen.Coulomb
