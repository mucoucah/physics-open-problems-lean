import Mathlib

/-!
# Convexity of the restricted-site minimal Coulomb energy: small cases (PARTIAL)

Setting (`notes/counterexample_hunt.md`): sites `y_a`, weights `w a b = 1/|y_a - y_b|`,
`C(k) = min_{|S| = k} Σ_{a<b ∈ S} w a b`. Question: is `C(k+1) - 2 C(k) + C(k-1) ≥ 0`?

Proved here for EVERY symmetric weight `w ≥ 0` on a finite site set (so in particular for the
Coulomb weights of any distinct points, in any dimension):
* `convex_at_small`: the inequality holds for `k ≤ 3`;
* `convex_at_top`: it holds for `k = M - 1` (`M` = number of sites);
* hence `convex_of_card_le_five`: for `M ≤ 5` sites `C` is discrete-convex on all of `1 ≤ k ≤ M-1`.
Not proved: `4 ≤ k ≤ M - 2` for `M ≥ 6`. For arbitrary weights `≥ 0` it is FALSE there (a 0/1 weight example with
`M = 7`, `k = 5` exists); any proof for Coulomb weights must use
the geometry. NOT a resolution of this question.

The energy of a site set is written as the symmetric half double sum
`E S = ½ Σ_{a ∈ S} Σ_{b ∈ S, b ≠ a} w a b`, equal to `Σ_{a<b ∈ S} w a b` when `w` is symmetric
(`E_eq_sum_lt`).

CREDIT: problem sources: M. Lewin, C. R. Physique 26 (2025), Open Problem 2; Di Marino–Lewin–Nenna
(2024); context `notes/counterexample_hunt.md` of mucoucah/physics-open-problems-lean (Thiago Campos).
`E_erase` follows the pattern of `Φ_erase` in that repository's `LennardJonesLimit.lean`. Mathlib.
Licence Apache-2.0.
-/

open Finset

namespace PhysicsOpen.RestrictedCoulomb

variable {α : Type*} [DecidableEq α] (w : α → α → ℝ)

/-- Energy of a finite site set: `½ Σ_{a ∈ S} Σ_{b ∈ S \ {a}} w a b`. -/
noncomputable def E (S : Finset α) : ℝ := (1 / 2 : ℝ) * ∑ a ∈ S, ∑ b ∈ S.erase a, w a b

variable {w}

theorem E_erase (hsymm : ∀ a b, w a b = w b a) (S : Finset α) {x : α} (hx : x ∈ S) :
    E w S = E w (S.erase x) + ∑ b ∈ S.erase x, w x b := by
  unfold E
  rw [← Finset.add_sum_erase S _ hx]
  have h1 : ∀ p ∈ S.erase x, ∑ q ∈ S.erase p, w p q =
      w p x + ∑ q ∈ (S.erase x).erase p, w p q := by
    intro p hp
    have hxp : x ∈ S.erase p := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hp).symm, hx⟩
    rw [← Finset.add_sum_erase _ _ hxp, Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ p ∈ S.erase x, w p x = ∑ q ∈ S.erase x, w x q :=
    Finset.sum_congr rfl (fun p _ => hsymm p x)
  rw [h2]; ring

theorem E_nonneg (hw : ∀ a b, 0 ≤ w a b) (S : Finset α) : 0 ≤ E w S := by
  unfold E
  have : 0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, w a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b
  linarith

/-- `Σ_{x ∈ S} E(S \ {x}) = (|S| - 2) E(S)`. -/
theorem sum_E_erase (hsymm : ∀ a b, w a b = w b a) (S : Finset α) :
    ∑ x ∈ S, E w (S.erase x) = ((S.card : ℝ) - 2) * E w S := by
  have h : ∀ x ∈ S, E w (S.erase x) = E w S - ∑ b ∈ S.erase x, w x b := by
    intro x hx; rw [E_erase hsymm S hx]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ S, ∑ b ∈ S.erase x, w x b = 2 * E w S := by unfold E; ring
  rw [h2]; ring

/-- Averaging: some `x ∈ S` has `|S| · E(S \ {x}) ≤ (|S| - 2) E(S)`. -/
theorem exists_erase_le (hsymm : ∀ a b, w a b = w b a) (S : Finset α) (hS : S.Nonempty) :
    ∃ x ∈ S, (S.card : ℝ) * E w (S.erase x) ≤ ((S.card : ℝ) - 2) * E w S := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  obtain ⟨x, hx, hle⟩ := Finset.exists_le_of_sum_le hS
    (f := fun x => E w (S.erase x)) (g := fun _ => ((S.card : ℝ) - 2) * E w S / S.card)
    (by
      rw [sum_E_erase hsymm, Finset.sum_const, nsmul_eq_mul]
      field_simp
      rfl)
  refine ⟨x, hx, ?_⟩
  have := (le_div_iff₀ hc).1 hle
  linarith

/-- **Small `k`:** if `|A| + 2 = |B| ≤ 4`, some `k`-set `K` (`k = |A| + 1`) has
`2 E(K) ≤ E(A) + E(B)`. -/
theorem convex_at_small (hw : ∀ a b, 0 ≤ w a b) (hsymm : ∀ a b, w a b = w b a)
    (A B : Finset α) (hAB : A.card + 2 = B.card) (hB : B.card ≤ 4) :
    ∃ K : Finset α, K.card = A.card + 1 ∧ 2 * E w K ≤ E w A + E w B := by
  have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hle⟩ := exists_erase_le hsymm B hBne
  refine ⟨B.erase x, by rw [Finset.card_erase_of_mem hx]; omega, ?_⟩
  have hEA := E_nonneg hw A
  have hEB := E_nonneg hw B
  have hEK := E_nonneg hw (B.erase x)
  have hc : (2 : ℝ) ≤ B.card := by exact_mod_cast (show 2 ≤ B.card by omega)
  have hc4 : (B.card : ℝ) ≤ 4 := by exact_mod_cast hB
  -- `|B| E(K) ≤ (|B| - 2) E(B)` and `2 (|B| - 2) ≤ |B|` give `2 E(K) ≤ E(B)`.
  have h1 : (B.card : ℝ) * (2 * E w (B.erase x)) ≤ B.card * E w B := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc4) hEB]
  have h2 : 2 * E w (B.erase x) ≤ E w B := le_of_mul_le_mul_left h1 (by linarith)
  linarith

/-- **Nested case:** if `A ⊆ B` and `|B| = |A| + 2`, two `k`-sets between them do the job. -/
theorem convex_of_subset (hw : ∀ a b, 0 ≤ w a b) (hsymm : ∀ a b, w a b = w b a)
    (A B : Finset α) (hsub : A ⊆ B) (hAB : A.card + 2 = B.card) :
    ∃ K₁ K₂ : Finset α, K₁.card = A.card + 1 ∧ K₂.card = A.card + 1 ∧
      E w K₁ + E w K₂ ≤ E w A + E w B := by
  have hd : (B \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨u, v, huv, hBA⟩ := Finset.card_eq_two.1 hd
  have hu : u ∈ B \ A := by rw [hBA]; simp
  have hv : v ∈ B \ A := by rw [hBA]; simp
  have huA : u ∉ A := (Finset.mem_sdiff.1 hu).2
  have hvA : v ∉ A := (Finset.mem_sdiff.1 hv).2
  have hB : B = insert u (insert v A) := by
    rw [← Finset.sdiff_union_of_subset hsub, hBA]
    ext y; simp
  have hu' : u ∉ insert v A := by simp [huv, huA]
  refine ⟨insert u A, insert v A, by rw [Finset.card_insert_of_notMem huA],
    by rw [Finset.card_insert_of_notMem hvA], ?_⟩
  have e1 : E w (insert u A) = E w A + ∑ b ∈ A, w u b := by
    rw [E_erase hsymm _ (Finset.mem_insert_self u A), Finset.erase_insert huA]
  have e2 : E w (insert v A) = E w A + ∑ b ∈ A, w v b := by
    rw [E_erase hsymm _ (Finset.mem_insert_self v A), Finset.erase_insert hvA]
  have e3 : E w B = E w (insert v A) + ∑ b ∈ insert v A, w u b := by
    rw [hB, E_erase hsymm _ (Finset.mem_insert_self u _), Finset.erase_insert hu']
  rw [Finset.sum_insert hvA] at e3
  have := hw u v
  linarith

/-- **Top case `k = M - 1`:** with `B` the whole site set, `A ⊆ B` automatically. -/
theorem convex_at_top [Fintype α] (hw : ∀ a b, 0 ≤ w a b) (hsymm : ∀ a b, w a b = w b a)
    (A : Finset α) (hA : A.card + 2 = Fintype.card α) :
    ∃ K₁ K₂ : Finset α, K₁.card = A.card + 1 ∧ K₂.card = A.card + 1 ∧
      E w K₁ + E w K₂ ≤ E w A + E w Finset.univ :=
  convex_of_subset hw hsymm A Finset.univ (Finset.subset_univ A) (by rw [Finset.card_univ, hA])

/-- **At most five sites:** the "exchange" form of discrete convexity at every `k`. -/
theorem convex_of_card_le_five [Fintype α] (hw : ∀ a b, 0 ≤ w a b) (hsymm : ∀ a b, w a b = w b a)
    (hM : Fintype.card α ≤ 5) (A B : Finset α) (hAB : A.card + 2 = B.card) :
    ∃ K₁ K₂ : Finset α, K₁.card = A.card + 1 ∧ K₂.card = A.card + 1 ∧
      E w K₁ + E w K₂ ≤ E w A + E w B := by
  by_cases hB : B.card ≤ 4
  · obtain ⟨K, hK, hle⟩ := convex_at_small hw hsymm A B hAB hB
    exact ⟨K, K, hK, hK, by linarith⟩
  · have hBu : B = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ B
      omega
    subst hBu
    exact convex_of_subset hw hsymm A _ (Finset.subset_univ A) hAB

/-! ## The minimal energy `C(k)` and the second difference -/

/-- `C(k) = min_{|S| = k} E(S)` (a real infimum over a finite nonempty family when
`k ≤ #sites`). -/
noncomputable def C [Fintype α] (w : α → α → ℝ) (k : ℕ) : ℝ :=
  ⨅ S : {S : Finset α // S.card = k}, E w S.1

theorem C_le [Fintype α] (S : Finset α) : C w S.card ≤ E w S :=
  ciInf_le (Set.finite_range _).bddBelow (⟨S, rfl⟩ : {T : Finset α // T.card = S.card})

theorem exists_C_eq [Fintype α] (k : ℕ) (hk : k ≤ Fintype.card α) :
    ∃ S : Finset α, S.card = k ∧ E w S = C w k := by
  have : Nonempty {S : Finset α // S.card = k} := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := k)
      (by rwa [Finset.card_univ])
    exact ⟨⟨S, hS⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite (f := fun S : {S : Finset α // S.card = k} => E w S.1)
  exact ⟨S.1, S.2, hS⟩

/-- **Second difference `C(k+1) - 2C(k) + C(k-1) ≥ 0` for `M ≤ 5` sites, every `1 ≤ k ≤ M-1`.** -/
theorem second_diff_nonneg_of_card_le_five [Fintype α] (hw : ∀ a b, 0 ≤ w a b)
    (hsymm : ∀ a b, w a b = w b a) (hM : Fintype.card α ≤ 5) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k + 1 ≤ Fintype.card α) :
    0 ≤ C w (k + 1) - 2 * C w k + C w (k - 1) := by
  obtain ⟨A, hA, hEA⟩ := exists_C_eq (w := w) (k - 1) (by omega)
  obtain ⟨B, hB, hEB⟩ := exists_C_eq (w := w) (k + 1) hk
  obtain ⟨K₁, K₂, h1, h2, hle⟩ := convex_of_card_le_five hw hsymm hM A B (by omega)
  have c1 := C_le (w := w) K₁
  have c2 := C_le (w := w) K₂
  rw [h1, hA, Nat.sub_add_cancel hk1] at c1
  rw [h2, hA, Nat.sub_add_cancel hk1] at c2
  linarith

/-- Same at `k ≤ 3`, any number of sites. -/
theorem second_diff_nonneg_small [Fintype α] (hw : ∀ a b, 0 ≤ w a b)
    (hsymm : ∀ a b, w a b = w b a) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hk : k + 1 ≤ Fintype.card α) :
    0 ≤ C w (k + 1) - 2 * C w k + C w (k - 1) := by
  obtain ⟨A, hA, hEA⟩ := exists_C_eq (w := w) (k - 1) (by omega)
  obtain ⟨B, hB, hEB⟩ := exists_C_eq (w := w) (k + 1) hk
  obtain ⟨K, hK, hle⟩ := convex_at_small hw hsymm A B (by omega) (by omega)
  have c := C_le (w := w) K
  rw [hK, hA, Nat.sub_add_cancel hk1] at c
  linarith

/-- Same at `k = M - 1`, any number of sites. -/
theorem second_diff_nonneg_top [Fintype α] (hw : ∀ a b, 0 ≤ w a b)
    (hsymm : ∀ a b, w a b = w b a) (k : ℕ) (hk1 : 1 ≤ k) (hk : k + 1 = Fintype.card α) :
    0 ≤ C w (k + 1) - 2 * C w k + C w (k - 1) := by
  obtain ⟨A, hA, hEA⟩ := exists_C_eq (w := w) (k - 1) (by omega)
  obtain ⟨K₁, K₂, h1, h2, hle⟩ := convex_at_top hw hsymm A (by omega)
  have c1 := C_le (w := w) K₁
  have c2 := C_le (w := w) K₂
  have cU := C_le (w := w) (Finset.univ : Finset α)
  rw [h1, hA, Nat.sub_add_cancel hk1] at c1
  rw [h2, hA, Nat.sub_add_cancel hk1] at c2
  have hU : (Finset.univ : Finset α).card = k + 1 := by rw [Finset.card_univ, hk]
  -- `C(k+1)` is attained only by `univ`
  have hCU : C w (k + 1) = E w Finset.univ := by
    obtain ⟨B, hB, hEB⟩ := exists_C_eq (w := w) (k + 1) hk.le
    have : B = Finset.univ := Finset.eq_univ_of_card B (by rw [hB, hk])
    rw [← hEB, this]
  linarith

/-! ## Coulomb weights -/

omit [DecidableEq α] in
/-- The Coulomb weights `1/|y_a - y_b|` are nonnegative and symmetric (for points in any metric
space), so all results above apply to this question. -/
theorem coulomb_weights {X : Type*} [MetricSpace X] (y : α → X) :
    (∀ a b, 0 ≤ (dist (y a) (y b))⁻¹) ∧ (∀ a b, (dist (y a) (y b))⁻¹ = (dist (y b) (y a))⁻¹) :=
  ⟨fun _ _ => inv_nonneg.2 dist_nonneg, fun a b => by rw [dist_comm]⟩

/-- With a linear order on the sites, `E` is the sum over pairs `a < b` (as in the notes). -/
theorem E_eq_sum_lt [LinearOrder α] (hsymm : ∀ a b, w a b = w b a) (S : Finset α) :
    E w S = ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), w a b := by
  unfold E
  have hsplit : ∀ a ∈ S, ∑ b ∈ S.erase a, w a b =
      ∑ b ∈ S.filter (fun b => b < a), w a b + ∑ b ∈ S.filter (fun b => a < b), w a b := by
    intro a _
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hb⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨hb, h⟩
      · rintro (⟨hb, h⟩ | ⟨hb, h⟩)
        · exact ⟨ne_of_lt h, hb⟩
        · exact ⟨ne_of_gt h, hb⟩
    · exact Finset.disjoint_left.2 fun b h1 h2 =>
        lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hcomm : ∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a), w a b =
      ∑ b ∈ S, ∑ a ∈ S.filter (fun a => b < a), w a b := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
      simp (config := { contextual := true }) [Finset.mem_sigma, Finset.mem_filter]
  rw [hcomm]
  have : ∑ b ∈ S, ∑ a ∈ S.filter (fun a => b < a), w a b =
      ∑ b ∈ S, ∑ a ∈ S.filter (fun a => b < a), w b a :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hsymm a b
  rw [this]; ring

end PhysicsOpen.RestrictedCoulomb
