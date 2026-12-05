import PhysicsOpen.LennardJonesSanity

/-!
# 3D Lennard-Jones: thermodynamic limit, stability, lattice sums (KNOWN results, formalized)

Proved here, with standard axioms only:

* `E_subadditive`: `E(n + m) ≤ E(n) + E(m)` (glue two clusters at distance `≥ 1`, where the
  Lennard-Jones potential is attractive, `V_nonpos`).
* `E_ge_linear`: **stability** `E(N) ≥ -C0² · N` for an explicit constant `C0`
  (`Φ_ge`: delete the point realising the minimal distance `r`; its interaction is
  `≥ 4 r⁻¹² - 4 C0 r⁻⁶ ≥ -C0²` by a volume-packing bound `card_mul_le` and a shell sum
  `shell_sum`).
* `tendsto_E_div`: **existence of the thermodynamic limit** `E(N)/N → e∞` (Fekete's lemma,
  Mathlib's `Subadditive.tendsto_lim`), with `eInf_le : e∞ ≤ E N / N` (`e∞ = inf_N E(N)/N`
  follows since `e∞` is the limit) and `-C0² ≤ e∞ ≤ -3/2` (`neg_C0_sq_le_eInf`,
  `eInf_le_neg_three_halves`).
* `PeriodicSet.summable`: for EVERY periodic set the lattice sums defining the energy per particle
  converge absolutely (Mathlib's `ZLattice.summable_norm_sub_zpow`, by Andrew Yang).
* `statement_iff`: hence the open problem `Statement` is EXACTLY "some periodic set has energy per
  particle `e∞`", and `statementGivenLimit_iff`: the literal weak form is equivalent to it.

STATUS: all of this is KNOWN (stability and existence of the limit for stable potentials: see the
Blanc–Lewin review arXiv:1504.01153, Section 1.3, which uses Fekete's lemma and states that the
Lennard-Jones potential is stable in dimension `d ≤ 5`). It is NOT progress on
crystallization itself, which remains open in dimension three. New here: the Lean formalization,
which removes every analytic side condition from the formal statement.

The stability proof is the standard "nearest-neighbour + packing" argument, written for this
repository; no code was copied.
-/

open Filter Topology Finset
open scoped Classical

namespace PhysicsOpen.LennardJones

/-! ## Finite point sets -/

/-- Energy of a finite point set (symmetric double sum, each pair counted once overall). -/
noncomputable def Φ (s : Finset Pt) : ℝ := (1 / 2 : ℝ) * ∑ p ∈ s, ∑ q ∈ s.erase p, V (dist p q)

theorem Φ_empty : Φ ∅ = 0 := by simp [Φ]

theorem Φ_erase (s : Finset Pt) {a : Pt} (ha : a ∈ s) :
    Φ s = Φ (s.erase a) + ∑ q ∈ s.erase a, V (dist a q) := by
  unfold Φ
  rw [← Finset.add_sum_erase s _ ha]
  have h1 : ∀ p ∈ s.erase a, ∑ q ∈ s.erase p, V (dist p q) =
      V (dist p a) + ∑ q ∈ (s.erase a).erase p, V (dist p q) := by
    intro p hp
    have hap : a ∈ s.erase p := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hp).symm, ha⟩
    rw [← Finset.add_sum_erase _ _ hap, Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ p ∈ s.erase a, V (dist p a) = ∑ q ∈ s.erase a, V (dist a q) :=
    Finset.sum_congr rfl (fun p _ => by rw [dist_comm])
  rw [h2]; ring

theorem V_nonpos {r : ℝ} (h : 1 ≤ r) : V r ≤ 0 := by
  have hu : r ^ (-6 : ℤ) = (r ^ 6)⁻¹ := by simp [zpow_neg]
  have h6 : 1 ≤ r ^ 6 := one_le_pow₀ h
  have h1 : (r ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h6
  have h0 : 0 ≤ (r ^ 6)⁻¹ := by positivity
  rw [V_eq, hu]; nlinarith

theorem V_ge_neg (r : ℝ) : -4 * r ^ (-6 : ℤ) ≤ V r := by
  rw [V_eq]; nlinarith [sq_nonneg (r ^ (-6 : ℤ))]

/-- Gluing two sets whose cross distances are all `≥ 1` does not raise the energy
(the Lennard-Jones potential is attractive beyond distance `1`). -/
theorem Φ_union_le (s t : Finset Pt) (hd : ∀ p ∈ s, ∀ q ∈ t, 1 ≤ dist p q) :
    Φ (s ∪ t) ≤ Φ s + Φ t := by
  induction t using Finset.induction_on with
  | empty => simp [Φ_empty]
  | insert a t hat ih =>
    have hd' : ∀ p ∈ s, ∀ q ∈ t, 1 ≤ dist p q :=
      fun p hp q hq => hd p hp q (Finset.mem_insert_of_mem hq)
    have has : a ∉ s := by
      intro h
      have := hd a h a (Finset.mem_insert_self a t)
      norm_num at this
    have hmem : a ∈ s ∪ insert a t := Finset.mem_union_right _ (Finset.mem_insert_self a t)
    have herase : (s ∪ insert a t).erase a = s ∪ t := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hx
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨fun e => has (e ▸ h), Or.inl h⟩
        · exact ⟨fun e => hat (e ▸ h), Or.inr (Or.inr h)⟩
    have hdisj : Disjoint s t := Finset.disjoint_left.2 fun x hx hxt => by
      have := hd' x hx x hxt
      norm_num at this
    have hins : (insert a t).erase a = t := Finset.erase_insert hat
    rw [Φ_erase _ hmem, herase, Φ_erase (insert a t) (Finset.mem_insert_self a t), hins,
      Finset.sum_union hdisj]
    have hneg : ∑ q ∈ s, V (dist a q) ≤ 0 :=
      Finset.sum_nonpos fun q hq => V_nonpos (by
        rw [dist_comm]; exact hd q hq a (Finset.mem_insert_self a t))
    linarith [ih hd']

theorem Φ_map_add (t : Finset Pt) (v : Pt) :
    Φ (t.map (Equiv.addRight v).toEmbedding) = Φ t := by
  unfold Φ
  rw [Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.map_erase, Finset.sum_map]
  simp [dist_add_right]

/-! ## From labelled configurations to point sets -/

theorem sum_erase_eq_two_mul {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
      ∑ j ∈ Finset.Iio i, f i j + ∑ j ∈ Finset.Ioi i, f i j := by
    intro i
    have : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi]
      exact lt_or_lt_iff_ne.symm
    rw [this, Finset.sum_union (Finset.disjoint_left.2 fun j h1 h2 =>
      lt_asymm (Finset.mem_Iio.1 h1) (Finset.mem_Ioi.1 h2))]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  have hcomm : ∑ i, ∑ j ∈ Finset.Iio i, f i j = ∑ j, ∑ i ∈ Finset.Ioi j, f i j :=
    Finset.sum_comm' (fun i j => by simp [Finset.mem_Iio, Finset.mem_Ioi])
  rw [hcomm]
  have : ∑ j, ∑ i ∈ Finset.Ioi j, f i j = ∑ j, ∑ i ∈ Finset.Ioi j, f j i :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hf i j
  rw [this]; ring

theorem configEnergy_eq_Φ {N : ℕ} (x : Fin N → Pt) (hx : Function.Injective x) :
    configEnergy x = Φ (Finset.univ.map ⟨x, hx⟩) := by
  unfold Φ configEnergy
  rw [Finset.sum_map]
  have : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∑ q ∈ (Finset.univ.map ⟨x, hx⟩).erase (x i), V (dist (x i) q) =
        ∑ j ∈ Finset.univ.erase i, V (dist (x i) (x j)) := by
    intro i _
    have he : (Finset.univ.map ⟨x, hx⟩).erase (x i) = (Finset.univ.erase i).map ⟨x, hx⟩ := by
      rw [Finset.map_erase]; rfl
    rw [he, Finset.sum_map]; rfl
  simp only [Function.Embedding.coeFn_mk] at this ⊢
  rw [Finset.sum_congr rfl this, sum_erase_eq_two_mul (fun i j => V (dist (x i) (x j)))
    (fun i j => by rw [dist_comm])]
  ring

theorem E_le_Φ (s : Finset Pt) : E s.card ≤ Φ s := by
  let x : Fin s.card → Pt := fun i => (s.equivFin.symm i : Pt)
  have hx : Function.Injective x := fun i j h => s.equivFin.symm.injective (Subtype.ext h)
  have hmap : Finset.univ.map ⟨x, hx⟩ = s := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hp; exact ⟨s.equivFin ⟨p, hp⟩, by simp [x]⟩
  calc E s.card ≤ configEnergy x := E_le x hx
    _ = Φ s := by rw [configEnergy_eq_Φ x hx, hmap]

/-! ## Subadditivity -/

theorem E_subadditive : Subadditive E := by
  intro n m
  have key : ∀ x : {x : Fin n → Pt // Function.Injective x},
      ∀ y : {y : Fin m → Pt // Function.Injective y},
      E (n + m) ≤ configEnergy x.1 + configEnergy y.1 := by
    intro x y
    set s := Finset.univ.map ⟨x.1, x.2⟩
    set t := Finset.univ.map ⟨y.1, y.2⟩
    set A : ℝ := ∑ p ∈ s, ‖p‖ + ∑ q ∈ t, ‖q‖ + 1
    have hA : 1 ≤ A := by
      have h1 : 0 ≤ ∑ p ∈ s, ‖p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2 : 0 ≤ ∑ q ∈ t, ‖q‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    set v : Pt := EuclideanSpace.single 0 (2 * A)
    have hv : ‖v‖ = 2 * A := by
      simp only [v, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    set t' := t.map (Equiv.addRight v).toEmbedding
    have hd : ∀ p ∈ s, ∀ q ∈ t', 1 ≤ dist p q := by
      intro p hp q' hq'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]
      have hp' : ‖p‖ ≤ ∑ p ∈ s, ‖p‖ := Finset.single_le_sum (f := fun p => ‖p‖)
        (fun _ _ => norm_nonneg _) hp
      have hq'' : ‖q‖ ≤ ∑ q ∈ t, ‖q‖ := Finset.single_le_sum (f := fun q => ‖q‖)
        (fun _ _ => norm_nonneg _) hq
      have htri : ‖v‖ ≤ ‖p - (q + v)‖ + ‖p‖ + ‖q‖ := by
        have e : v = -(p - (q + v)) + p - q := by abel
        calc ‖v‖ = ‖-(p - (q + v)) + p - q‖ := by rw [← e]
          _ ≤ ‖-(p - (q + v)) + p‖ + ‖q‖ := norm_sub_le _ _
          _ ≤ ‖-(p - (q + v))‖ + ‖p‖ + ‖q‖ := by gcongr; exact norm_add_le _ _
          _ = ‖p - (q + v)‖ + ‖p‖ + ‖q‖ := by rw [norm_neg]
      rw [dist_eq_norm]
      linarith
    have hdisj : Disjoint s t' := Finset.disjoint_left.2 fun p hp hpt => by
      have := hd p hp p hpt
      norm_num at this
    have hcard : (s ∪ t').card = n + m := by
      rw [Finset.card_union_of_disjoint hdisj]
      simp [s, t', t]
    calc E (n + m) = E (s ∪ t').card := by rw [hcard]
      _ ≤ Φ (s ∪ t') := E_le_Φ _
      _ ≤ Φ s + Φ t' := Φ_union_le s t' hd
      _ = configEnergy x.1 + configEnergy y.1 := by
        rw [Φ_map_add, configEnergy_eq_Φ x.1 x.2, configEnergy_eq_Φ y.1 y.2]
  have h1 : ∀ y : {y : Fin m → Pt // Function.Injective y},
      E (n + m) - configEnergy y.1 ≤ E n :=
    fun y => le_ciInf fun x => by linarith [key x y]
  have h2 : E (n + m) - E n ≤ E m :=
    le_ciInf fun y => by linarith [h1 y]
  linarith

/-! ## Stability: `E N ≥ -K N` -/

/-- A packing bound: `r`-separated points in a ball of radius `R` number at most
`((2R + r) / r)^3`. -/
theorem card_mul_le (t : Finset Pt) (c : Pt) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hsub : ∀ q ∈ t, dist c q ≤ R) (hsep : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → r ≤ dist p q) :
    (t.card : ℝ) * r ^ 3 ≤ (2 * R + r) ^ 3 := by
  have hfin : Module.finrank ℝ Pt = 3 := finrank_euclideanSpace_fin
  let μ := (MeasureTheory.volume : MeasureTheory.Measure Pt)
  have hB0 : μ (Metric.ball (0 : Pt) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (Metric.ball (0 : Pt) 1) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hdisj : (t : Set Pt).PairwiseDisjoint (fun p => Metric.ball p (r / 2)) := by
    intro p hp q hq hpq
    exact Metric.ball_disjoint_ball (by linarith [hsep p hp q hq hpq])
  have hsubU : (⋃ p ∈ t, Metric.ball p (r / 2)) ⊆ Metric.ball c (R + r / 2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    rw [Metric.mem_ball] at hy ⊢
    have := hsub p hp
    rw [dist_comm] at this
    calc dist y c ≤ dist y p + dist p c := dist_triangle _ _ _
      _ < R + r / 2 := by linarith
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := μ) hdisj
    (fun p _ => Metric.isOpen_ball.measurableSet)
  have hle := MeasureTheory.measure_mono (μ := μ) hsubU
  rw [hmeas] at hle
  simp only [MeasureTheory.Measure.addHaar_ball_of_pos μ _ (half_pos hr),
    MeasureTheory.Measure.addHaar_ball_of_pos μ _ (by linarith : 0 < R + r / 2), hfin,
    Finset.sum_const, nsmul_eq_mul] at hle
  rw [← mul_assoc] at hle
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have e1 : (t.card : ℝ) * r ^ 3 = 8 * ((t.card : ℝ) * (r / 2) ^ 3) := by ring
  have e2 : (2 * R + r) ^ 3 = 8 * (R + r / 2) ^ 3 := by ring
  rw [e1, e2]; linarith

/-- Constant of the shell estimate. -/
noncomputable def C0 : ℝ := 125 * ∑' k : ℕ, ((k : ℝ) ^ 3)⁻¹

theorem summable_inv_cube : Summable (fun k : ℕ => ((k : ℝ) ^ 3)⁻¹) :=
  Real.summable_nat_pow_inv.2 (by norm_num)

theorem C0_nonneg : 0 ≤ C0 :=
  mul_nonneg (by norm_num) (tsum_nonneg fun k => by positivity)

theorem zpow_neg_six (r : ℝ) : r ^ (-6 : ℤ) = (r ^ 6)⁻¹ := by simp [zpow_neg]

/-- Shell estimate: for `r`-separated points at distance `≥ r` from `a`,
`Σ |a - q|⁻⁶ ≤ C0 r⁻⁶`. -/
theorem shell_sum (a : Pt) (t : Finset Pt) {r : ℝ} (hr : 0 < r)
    (hfar : ∀ q ∈ t, r ≤ dist a q) (hsep : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → r ≤ dist p q) :
    ∑ q ∈ t, ((dist a q) ^ 6)⁻¹ ≤ C0 * (r ^ 6)⁻¹ := by
  let g : Pt → ℕ := fun q => ⌊dist a q / r⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := t.image g)
    (fun q hq => Finset.mem_image_of_mem g hq)]
  have hk : ∀ k ∈ t.image g, ∑ q ∈ t with g q = k, ((dist a q) ^ 6)⁻¹ ≤
      125 * ((k : ℝ) ^ 3)⁻¹ * (r ^ 6)⁻¹ := by
    intro k hk
    obtain ⟨q0, hq0, hgq0⟩ := Finset.mem_image.1 hk
    have hk1 : (1 : ℝ) ≤ k := by
      have : 1 ≤ dist a q0 / r := (one_le_div hr).2 (hfar q0 hq0)
      have h' : 1 ≤ ⌊dist a q0 / r⌋₊ := Nat.le_floor (by exact_mod_cast this)
      rw [← hgq0]; exact_mod_cast h'
    have hkpos : (0 : ℝ) < k := by linarith
    set F := t.filter (fun q => g q = k)
    have hlow : ∀ q ∈ F, (k : ℝ) * r ≤ dist a q := by
      intro q hq
      obtain ⟨-, hgq⟩ := Finset.mem_filter.1 hq
      have : (k : ℝ) ≤ dist a q / r := by
        rw [← hgq]; exact Nat.floor_le (div_nonneg dist_nonneg hr.le)
      rwa [le_div_iff₀ hr] at this
    have hup : ∀ q ∈ F, dist a q ≤ ((k : ℝ) + 1) * r := by
      intro q hq
      obtain ⟨-, hgq⟩ := Finset.mem_filter.1 hq
      have : dist a q / r < (k : ℝ) + 1 := by rw [← hgq]; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hr] at this; linarith
    have hcard : (F.card : ℝ) ≤ 125 * (k : ℝ) ^ 3 := by
      have h := card_mul_le F a (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * r) hr hup
        (fun p hp q hq hpq => hsep p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq)
      have e : (2 * (((k : ℝ) + 1) * r) + r) ^ 3 = (2 * (k : ℝ) + 3) ^ 3 * r ^ 3 := by ring
      rw [e] at h
      have h' : (F.card : ℝ) ≤ (2 * (k : ℝ) + 3) ^ 3 :=
        le_of_mul_le_mul_right h (by positivity)
      have h5 : (2 * (k : ℝ) + 3) ^ 3 ≤ (5 * (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      nlinarith
    have hterm : ∀ q ∈ F, ((dist a q) ^ 6)⁻¹ ≤ (((k : ℝ) * r) ^ 6)⁻¹ := fun q hq =>
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hlow q hq) 6)
    calc ∑ q ∈ F, ((dist a q) ^ 6)⁻¹ ≤ ∑ _q ∈ F, (((k : ℝ) * r) ^ 6)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * (((k : ℝ) * r) ^ 6)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 125 * (k : ℝ) ^ 3 * (((k : ℝ) * r) ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 125 * ((k : ℝ) ^ 3)⁻¹ * (r ^ 6)⁻¹ := by
          field_simp
  calc ∑ k ∈ t.image g, ∑ q ∈ t with g q = k, ((dist a q) ^ 6)⁻¹
      ≤ ∑ k ∈ t.image g, 125 * ((k : ℝ) ^ 3)⁻¹ * (r ^ 6)⁻¹ := Finset.sum_le_sum hk
    _ = 125 * (∑ k ∈ t.image g, ((k : ℝ) ^ 3)⁻¹) * (r ^ 6)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 125 * (∑' k : ℕ, ((k : ℝ) ^ 3)⁻¹) * (r ^ 6)⁻¹ := by
        gcongr
        exact summable_inv_cube.sum_le_tsum _ (fun k _ => by positivity)
    _ = C0 * (r ^ 6)⁻¹ := rfl

/-- One point of every nonempty finite set interacts with the others with energy `≥ -C0²`. -/
theorem exists_good_point (s : Finset Pt) (hs : s.Nonempty) :
    ∃ a ∈ s, -C0 ^ 2 ≤ ∑ q ∈ s.erase a, V (dist a q) := by
  by_cases hoff : s.offDiag.Nonempty
  · obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image s.offDiag (fun pq => dist pq.1 pq.2) hoff
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
    set r := dist a b
    have hr : 0 < r := dist_pos.2 hne
    have hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → r ≤ dist p q := fun p hp q hq hpq =>
      hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)
    have hbmem : b ∈ s.erase a := Finset.mem_erase.2 ⟨hne.symm, hb⟩
    have hsh := shell_sum a (s.erase a) hr
      (fun q hq => hsep a ha q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm)
      (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq)
    refine ⟨a, ha, ?_⟩
    rw [← Finset.add_sum_erase _ _ hbmem]
    have hrest : ∑ q ∈ (s.erase a).erase b, -4 * ((dist a q) ^ 6)⁻¹ ≤
        ∑ q ∈ (s.erase a).erase b, V (dist a q) :=
      Finset.sum_le_sum fun q _ => by rw [← zpow_neg_six]; exact V_ge_neg _
    have hS : ∑ q ∈ s.erase a, ((dist a q) ^ 6)⁻¹ =
        (r ^ 6)⁻¹ + ∑ q ∈ (s.erase a).erase b, ((dist a q) ^ 6)⁻¹ :=
      (Finset.add_sum_erase _ _ hbmem).symm
    rw [← Finset.mul_sum] at hrest
    have hVr : V r = 4 * (((r ^ 6)⁻¹) ^ 2 - (r ^ 6)⁻¹) := by rw [V_eq, zpow_neg_six]
    rw [hVr]
    have hC := C0_nonneg
    nlinarith [sq_nonneg (2 * (r ^ 6)⁻¹ - C0)]
  · obtain ⟨a, ha⟩ := hs
    refine ⟨a, ha, ?_⟩
    have : s.erase a = ∅ := by
      ext q
      simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hq hqs
      exact hoff ⟨(q, a), Finset.mem_offDiag.2 ⟨hqs, ha, hq⟩⟩
    rw [this, Finset.sum_empty]
    nlinarith [sq_nonneg C0]

/-- Stability of the Lennard-Jones potential in 3D: `Φ s ≥ -C0² · #s`. -/
theorem Φ_ge (s : Finset Pt) : -C0 ^ 2 * s.card ≤ Φ s := by
  induction h : s.card generalizing s with
  | zero => rw [Finset.card_eq_zero.1 h, Φ_empty]; simp
  | succ n ih =>
    obtain ⟨a, ha, hgood⟩ := exists_good_point s (Finset.card_pos.1 (by omega))
    have hc : (s.erase a).card = n := by rw [Finset.card_erase_of_mem ha, h]; rfl
    have := ih (s.erase a) hc
    rw [Φ_erase s ha]
    push_cast
    linarith

theorem E_ge_linear (N : ℕ) : -C0 ^ 2 * N ≤ E N := by
  refine le_ciInf fun x => ?_
  rw [configEnergy_eq_Φ x.1 x.2]
  have := Φ_ge (Finset.univ.map ⟨x.1, x.2⟩)
  simpa using this

/-! ## The thermodynamic limit -/

theorem bddBelow_E_div : BddBelow (Set.range fun N : ℕ => E N / N) := by
  refine ⟨-C0 ^ 2, ?_⟩
  rintro _ ⟨N, rfl⟩
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [C0_nonneg]
  · rw [le_div_iff₀ (by exact_mod_cast h)]
    exact E_ge_linear N

/-- The thermodynamic energy per particle `e∞ = lim E(N)/N`. -/
noncomputable def eInf : ℝ := E_subadditive.lim

/-- **Existence of the thermodynamic limit** for the 3D Lennard-Jones system:
`E(N)/N → e∞` (Fekete's lemma + stability). Known (Fisher–Ruelle stability; see the
Blanc–Lewin review, Section 1.3); formalized here. -/
theorem tendsto_E_div : Tendsto (fun N : ℕ => E N / N) atTop (𝓝 eInf) :=
  E_subadditive.tendsto_lim bddBelow_E_div

theorem eInf_le (N : ℕ) (hN : N ≠ 0) : eInf ≤ E N / N :=
  E_subadditive.lim_le_div bddBelow_E_div hN

theorem neg_C0_sq_le_eInf : -C0 ^ 2 ≤ eInf :=
  ge_of_tendsto' tendsto_E_div fun N => by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [C0_nonneg]
    · rw [le_div_iff₀ (by exact_mod_cast h)]; exact E_ge_linear N

theorem eInf_le_neg_three_halves : eInf ≤ -3 / 2 := by
  have := eInf_le 4 (by norm_num)
  rw [E_four] at this
  norm_num at this ⊢
  linarith

/-! ## Lattice sums converge for every periodic set -/

theorem abs_V_le {r : ℝ} (hr : 0 ≤ r) : |V r| ≤ 4 * r ^ (-12 : ℤ) + 4 * r ^ (-6 : ℤ) := by
  have h1 : 0 ≤ r ^ (-12 : ℤ) := zpow_nonneg hr _
  have h2 : 0 ≤ r ^ (-6 : ℤ) := zpow_nonneg hr _
  unfold V
  rw [abs_le]; constructor <;> linarith

/-- For EVERY periodic set the lattice sums defining the energy per particle converge
(absolutely); so the hypothesis `S.Summable'` in `Statement` is automatic. Uses Mathlib's
`ZLattice.summable_norm_sub_zpow` (A. Yang). -/
theorem PeriodicSet.summable (S : PeriodicSet) : S.Summable' := by
  intro j
  have := S.disc
  have := S.lat
  have hrank : Module.finrank ℤ S.L = 3 := by
    rw [ZLattice.rank ℝ S.L]; exact finrank_euclideanSpace_fin
  let G : Fin S.m × S.L → ℝ := fun p =>
    4 * ‖(p.2 : Pt) - (S.a j - S.a p.1)‖ ^ (-12 : ℤ) +
      4 * ‖(p.2 : Pt) - (S.a j - S.a p.1)‖ ^ (-6 : ℤ)
  have hG : Summable G := by
    refine (summable_prod_of_nonneg (fun p => show (0 : ℝ) ≤ G p by
      simp only [G]; positivity)).2 ⟨fun k => ?_, Summable.of_finite⟩
    have h12 := ZLattice.summable_norm_sub_zpow S.L (-12) (by rw [hrank]; norm_num)
      (S.a j - S.a k)
    have h6 := ZLattice.summable_norm_sub_zpow S.L (-6) (by rw [hrank]; norm_num)
      (S.a j - S.a k)
    exact (h12.mul_left 4).add (h6.mul_left 4)
  let F : Fin S.m × S.L → ℝ := fun p => V (dist (S.a j) (S.a p.1 + (p.2 : Pt)))
  have hF : Summable F := by
    refine hG.of_norm_bounded fun p => ?_
    have hd : dist (S.a j) (S.a p.1 + (p.2 : Pt)) = ‖(p.2 : Pt) - (S.a j - S.a p.1)‖ := by
      rw [dist_eq_norm, ← norm_neg]; congr 1; abel
    simp only [F, G, Real.norm_eq_abs, hd]
    exact abs_V_le (norm_nonneg _)
  let k : S.others j → Fin S.m := fun y => Classical.choose y.2.1
  have hk : ∀ y : S.others j, y.1 - S.a (k y) ∈ S.L := fun y => Classical.choose_spec y.2.1
  let i : S.others j → Fin S.m × S.L := fun y => (k y, ⟨y.1 - S.a (k y), hk y⟩)
  have hi : Function.Injective i := by
    intro y y' h
    have h1 : k y = k y' := congrArg Prod.fst h
    have h2 : y.1 - S.a (k y) = y'.1 - S.a (k y') := congrArg (fun p => ((p.2 : S.L) : Pt)) h
    rw [h1] at h2
    exact Subtype.ext (sub_left_inj.1 h2)
  refine (hF.comp_injective hi).congr fun y => ?_
  simp only [Function.comp, F, i, add_sub_cancel]

/-! ## Consequences for the formal statement -/

/-- With the limit and the summability now proved, the open problem `Statement` is EXACTLY:
some periodic set has energy per particle `e∞`. -/
theorem statement_iff : Statement ↔ ∃ S : PeriodicSet, S.energyPerParticle = eInf := by
  constructor
  · rintro ⟨S, -, h⟩
    exact ⟨S, tendsto_nhds_unique h tendsto_E_div⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, S.summable, hS ▸ tendsto_E_div⟩

/-- The literal weak form is equivalent to `Statement` (the limit exists). -/
theorem statementGivenLimit_iff : StatementGivenLimit ↔ Statement := by
  constructor
  · intro h
    obtain ⟨S, hS, he⟩ := h eInf tendsto_E_div
    exact ⟨S, hS, he ▸ tendsto_E_div⟩
  · exact statementGivenLimit_of_statement

end PhysicsOpen.LennardJones
