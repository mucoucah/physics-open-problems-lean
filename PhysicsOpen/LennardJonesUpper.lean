import PhysicsOpen.LennardJonesLimit

/-!
# Every periodic set has Lennard-Jones energy per particle `≥ e∞` (KNOWN result, formalized)

`PhysicsOpen.LennardJones.eInf_le_energyPerParticle : ∀ S : PeriodicSet, eInf ≤ S.energyPerParticle`.

This is the easy half of the weak crystallization question (Blanc–Lewin 2015, Section 1.3). It is
NOT progress on the open problem: the open half is the converse, that some periodic set attains
`e∞` (see `statement_iff_le` at the end of this file).

Proof (standard; formalized here): fix a `ℤ`-basis of the lattice `L`, so `L ≃ ℤ^ι`. For the box
`B_n = {0,…,n-1}^ι` let `F_n = {a_j + ℓ : j, ℓ ∈ B_n}` (`m·nᵈ` distinct points). Then
`Φ(F_n) = ½ Σ_j Σ_k Σ_d H_{jk}(d) · #{c ∈ B_n : c + d ∈ B_n}` exactly, where `H_{jk}(d)` is the
interaction of `a_j` with `a_k + d`. The weights `#{c ∈ B_n : c + d ∈ B_n} / #B_n` lie in `[0,1]`
and tend to `1` for each fixed `d`, so by dominated convergence (Tannery's theorem in Mathlib,
dominating function `|H_{jk}|`, summable by `ZLattice.summable_norm_sub_zpow`) the energy per point
`Φ(F_n)/#F_n` tends to `S.energyPerParticle`. Since `e∞ ≤ E(#F_n)/#F_n ≤ Φ(F_n)/#F_n`, the claim
follows.

CREDIT: X. Blanc and M. Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. 2
(2015), arXiv:1504.01153 (Section 1.3); Mathlib (Fekete/`Subadditive`, `ZLattice` summability by
A. Yang, `tendsto_tsum_of_dominated_convergence`); this repository (Thiago Campos), whose
`LennardJonesLimit.lean` supplies `E_le_Φ`, `eInf_le`, `abs_V_le` and the summability argument
reused below. Licence Apache-2.0.
-/

open Filter Topology Finset
open scoped Classical

namespace PhysicsOpen.LennardJones

theorem V_zero : V 0 = 0 := by simp [V]

/-! ## Boxes in `ι → ℤ` -/

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `{0, …, n-1}^ι`. -/
noncomputable def box (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) n

/-- Number of `c` in the box with `c + d` also in the box. -/
noncomputable def cnt (n : ℕ) (d : ι → ℤ) : ℕ := #((box ι n).filter fun c => c + d ∈ box ι n)

theorem cnt_le (n : ℕ) (d : ι → ℤ) : cnt n d ≤ #(box ι n) := Finset.card_filter_le _ _

theorem prod_le_cnt (n : ℕ) (d : ι → ℤ) :
    ∏ i, ((n : ℤ) - |d i| - |d i|).toNat ≤ cnt n d := by
  have hsub : Fintype.piFinset (fun i => Finset.Ico (|d i|) ((n : ℤ) - |d i|)) ⊆
      (box ι n).filter fun c => c + d ∈ box ι n := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_Ico.1 (hc i)
      have h1 := le_abs_self (d i)
      have h2 := neg_abs_le (d i)
      constructor <;> omega
    · have := Finset.mem_Ico.1 (hc i)
      have h1 := le_abs_self (d i)
      have h2 := neg_abs_le (d i)
      constructor <;> omega
  have := Finset.card_le_card hsub
  simpa [cnt, Fintype.card_piFinset, Int.card_Ico] using this

/-- The weight `#{c ∈ B_n : c + d ∈ B_n} / #B_n`. -/
noncomputable def w (n : ℕ) (d : ι → ℤ) : ℝ := (cnt n d : ℝ) / #(box ι n)

theorem w_nonneg (n : ℕ) (d : ι → ℤ) : 0 ≤ w n d := by unfold w; positivity

theorem w_le_one (n : ℕ) (d : ι → ℤ) : w n d ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast cnt_le n d) (by positivity)

theorem card_box (n : ℕ) : #(box ι n) = n ^ Fintype.card ι := by
  simp [box, Fintype.card_piFinset, Int.card_Ico]

theorem tendsto_w (d : ι → ℤ) : Tendsto (fun n : ℕ => w n d) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => ∏ i, (1 - 2 * ((|d i| : ℤ) : ℝ) / n)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => ∏ i, (1 - 2 * ((|d i| : ℤ) : ℝ) / n)) atTop
        (𝓝 (∏ _i : ι, (1 - 0 : ℝ))) := by
      apply tendsto_finsetProd
      intro i _
      exact (tendsto_const_div_atTop_nhds_zero_nat (2 * ((|d i| : ℤ) : ℝ))).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => w_le_one n d)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i, 2 * (d i).natAbs ≤ n :=
    Filter.eventually_all.2 fun i => eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcast : ∀ i, ((((n : ℤ) - |d i| - |d i|).toNat : ℕ) : ℝ) = (n : ℝ) - 2 * ((|d i| : ℤ) : ℝ) := by
    intro i
    have h0 : 0 ≤ (n : ℤ) - |d i| - |d i| := by
      have := Int.abs_eq_natAbs (d i)
      have := hn i
      omega
    rw [show ((((n : ℤ) - |d i| - |d i|).toNat : ℕ) : ℝ) = ((((n : ℤ) - |d i| - |d i|).toNat : ℤ) : ℝ)
      by norm_cast, Int.toNat_of_nonneg h0]
    push_cast; ring
  calc ∏ i, (1 - 2 * ((|d i| : ℤ) : ℝ) / n)
      = (∏ i, ((n : ℝ) - 2 * ((|d i| : ℤ) : ℝ))) / (n : ℝ) ^ Fintype.card ι := by
        rw [show (n : ℝ) ^ Fintype.card ι = ∏ _i : ι, (n : ℝ) by simp, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        field_simp
    _ = (∏ i, ((((n : ℤ) - |d i| - |d i|).toNat : ℕ) : ℝ)) / #(box ι n) := by
        rw [card_box, Nat.cast_pow]
        congr 1
        exact Finset.prod_congr rfl fun i _ => (hcast i).symm
    _ ≤ w n d := by
        unfold w
        gcongr
        exact_mod_cast prod_le_cnt n d

/-- Double sums over a box, grouped by the difference `d = c' - c`. -/
theorem double_sum (n : ℕ) (φ : (ι → ℤ) → ℝ) :
    ∑ c ∈ box ι n, ∑ c' ∈ box ι n, φ (c' - c) = ∑' d, φ d * cnt n d := by
  have h1 : ∀ c, ∑' d, (if c + d ∈ box ι n then φ d else 0) = ∑ c' ∈ box ι n, φ (c' - c) := by
    intro c
    have e1 : ∀ d, (if c + d ∈ box ι n then φ d else 0) =
        (fun c' => if c' ∈ box ι n then φ (c' - c) else 0) (Equiv.addLeft c d) := by
      intro d
      simp [Equiv.coe_addLeft]
    rw [tsum_congr e1, Equiv.tsum_eq (Equiv.addLeft c)
      (fun c' => if c' ∈ box ι n then φ (c' - c) else 0),
      tsum_eq_sum (s := box ι n) (fun b hb => if_neg hb)]
    exact Finset.sum_congr rfl fun c' hc' => if_pos hc'
  have hs : ∀ c ∈ box ι n, Summable fun d => (if c + d ∈ box ι n then φ d else 0) := by
    intro c _
    apply summable_of_ne_finset_zero (s := (box ι n).image fun c' => c' - c)
    intro d hd
    rw [if_neg]
    intro hcd
    apply hd
    exact Finset.mem_image.2 ⟨c + d, hcd, by abel⟩
  calc ∑ c ∈ box ι n, ∑ c' ∈ box ι n, φ (c' - c)
      = ∑ c ∈ box ι n, ∑' d, (if c + d ∈ box ι n then φ d else 0) :=
        Finset.sum_congr rfl fun c _ => (h1 c).symm
    _ = ∑' d, ∑ c ∈ box ι n, (if c + d ∈ box ι n then φ d else 0) :=
        (Summable.tsum_finsetSum hs).symm
    _ = ∑' d, φ d * cnt n d := by
        refine tsum_congr fun d => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl

end Box

/-! ## Periodic sets -/

namespace PeriodicSet

variable (S : PeriodicSet)

/-- The point `a_j + ℓ`. -/
def pt (p : Fin S.m × S.L) : Pt := S.a p.1 + (p.2 : Pt)

theorem pt_injective : Function.Injective S.pt := by
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  simp only [pt] at h
  have hjk : j = k := by
    by_contra hne
    apply S.distinct j k hne
    have e : S.a j - S.a k = (y : Pt) - (x : Pt) := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    rw [e]
    exact S.L.sub_mem y.2 x.2
  subst hjk
  have : (x : Pt) = y := add_left_cancel h
  rw [Subtype.ext this]

theorem tsum_others (j : Fin S.m) :
    ∑' y : S.others j, V (dist (S.a j) y.1) = ∑' p : Fin S.m × S.L, V (dist (S.a j) (S.pt p)) := by
  set s : Set Pt := {y | y ∈ S.pts ∧ y ≠ S.a j} with hs_def
  have h1 : ∑' y : S.others j, V (dist (S.a j) y.1) =
      ∑' y : Pt, s.indicator (fun y => V (dist (S.a j) y)) y :=
    tsum_subtype s (fun y => V (dist (S.a j) y))
  have hpt : ∀ p, S.pt p ∈ S.pts := fun p => ⟨p.1, by simp [pt]⟩
  have h2 : ∀ p, s.indicator (fun y => V (dist (S.a j) y)) (S.pt p) = V (dist (S.a j) (S.pt p)) := by
    intro p
    by_cases hp : S.pt p = S.a j
    · rw [hp, Set.indicator_of_notMem (by simp [s]), dist_self, V_zero]
    · exact Set.indicator_of_mem (show S.pt p ∈ s from ⟨hpt p, hp⟩) _
  rw [h1, ← (S.pt_injective).tsum_eq (f := s.indicator fun y => V (dist (S.a j) y)) ?_]
  · exact tsum_congr h2
  · intro y hy
    have hys : y ∈ s := Set.mem_of_indicator_ne_zero hy
    obtain ⟨k, hk⟩ := hys.1
    exact Set.mem_range.2 ⟨(k, ⟨y - S.a k, hk⟩), by simp [pt]⟩

theorem summable_abs (j : Fin S.m) :
    Summable (fun p : Fin S.m × S.L => |V (dist (S.a j) (S.pt p))|) := by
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
  refine hG.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
  have hd : dist (S.a j) (S.pt p) = ‖(p.2 : Pt) - (S.a j - S.a p.1)‖ := by
    rw [dist_eq_norm, ← norm_neg]; congr 1; simp only [pt]; abel
  rw [hd]
  exact abs_V_le (norm_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : S.L ≃+ (ι → ℤ))

/-- Interaction of `a_j` with the point `a_k + d` (lattice coordinates `d`). -/
noncomputable def H (j k : Fin S.m) (d : ι → ℤ) : ℝ :=
  V (dist (S.a j) (S.a k + ((e.symm d : S.L) : Pt)))

omit [Fintype ι] [DecidableEq ι] in
theorem P_injective :
    Function.Injective (fun x : Fin S.m × (ι → ℤ) => S.pt (x.1, e.symm x.2)) := by
  intro x y h
  have h' := S.pt_injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (e.symm.injective h'.2)

/-- The finite patch `{a_j + ℓ : ℓ ∈ B_n}`. -/
noncomputable def F (n : ℕ) : Finset Pt :=
  (univ ×ˢ box ι n).map ⟨_, S.P_injective e⟩

theorem card_F (n : ℕ) : #(S.F e n) = S.m * #(box ι n) := by
  simp [F]

omit [Fintype ι] [DecidableEq ι] in
theorem dist_P (j k : Fin S.m) (c c' : ι → ℤ) :
    V (dist (S.pt (j, e.symm c)) (S.pt (k, e.symm c'))) = S.H e j k (c' - c) := by
  unfold H pt
  congr 1
  rw [dist_eq_norm, dist_eq_norm, map_sub]
  congr 1
  push_cast
  abel

theorem Φ_F (n : ℕ) :
    Φ (S.F e n) = (1 / 2 : ℝ) * ∑ j, ∑ k, ∑' d, S.H e j k d * cnt n d := by
  unfold Φ
  congr 1
  have h0 : ∀ p ∈ S.F e n,
      ∑ q ∈ (S.F e n).erase p, V (dist p q) = ∑ q ∈ S.F e n, V (dist p q) :=
    fun p _ => Finset.sum_erase _ (by rw [dist_self, V_zero])
  rw [Finset.sum_congr rfl h0]
  simp only [F, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← double_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => S.dist_P e j k c c'

/-- The energy per point of the patch, rewritten. -/
noncomputable def R (n : ℕ) : ℝ :=
  (1 / (S.m : ℝ)) * ∑ j, (1 / 2 : ℝ) * ∑ k, ∑' d, S.H e j k d * w n d

theorem Φ_div (n : ℕ) : Φ (S.F e n) / (#(S.F e n) : ℝ) = S.R e n := by
  have hw : ∀ j k, ∑' d, S.H e j k d * w n d =
      (∑' d, S.H e j k d * cnt n d) * ((#(box ι n) : ℝ))⁻¹ := by
    intro j k
    rw [← tsum_mul_right]
    refine tsum_congr fun d => ?_
    simp only [w]
    ring
  have hj : ∀ j, (1 / 2 : ℝ) * ∑ k, ∑' d, S.H e j k d * w n d =
      ((1 / 2 : ℝ) * ((#(box ι n) : ℝ))⁻¹) * ∑ k, ∑' d, S.H e j k d * cnt n d := by
    intro j
    rw [Finset.sum_congr rfl fun k _ => hw j k, ← Finset.sum_mul]
    ring
  rw [R, Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, Φ_F, card_F]
  push_cast
  ring

theorem tendsto_R : Tendsto (fun n => S.R e n) atTop (𝓝 S.energyPerParticle) := by
  have hlim : ∀ j, ∑' y : S.others j, V (dist (S.a j) y.1) = ∑ k, ∑' d, S.H e j k d := by
    intro j
    rw [S.tsum_others j]
    have hs : Summable fun p : Fin S.m × S.L => V (dist (S.a j) (S.pt p)) :=
      (S.summable_abs j).of_abs
    rw [hs.tsum_prod' (fun k => hs.comp_injective (fun x y h => (Prod.ext_iff.1 h).2)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (e.symm.toEquiv).tsum_eq (fun ℓ => V (dist (S.a j) (S.pt (k, ℓ))))]
    rfl
  have hE : S.energyPerParticle =
      (1 / (S.m : ℝ)) * ∑ j, (1 / 2 : ℝ) * ∑ k, ∑' d, S.H e j k d := by
    unfold energyPerParticle
    rw [Finset.sum_congr rfl fun j _ => by rw [hlim j]]
  rw [hE]
  unfold R
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_)
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_)
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => |S.H e j k d|) ?_ ?_ ?_
  · exact (S.summable_abs j).comp_injective
      (i := fun d : ι → ℤ => (k, e.symm d)) (fun x y h => e.symm.injective (Prod.ext_iff.1 h).2)
  · intro d
    simpa using (tendsto_w d).const_mul (S.H e j k d)
  · refine Eventually.of_forall fun n d => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg n d)]
    exact mul_le_of_le_one_right (abs_nonneg _) (w_le_one n d)

end PeriodicSet

/-- **Every periodic set has Lennard-Jones energy per particle at least `e∞`.** -/
theorem eInf_le_energyPerParticle (S : PeriodicSet) : eInf ≤ S.energyPerParticle := by
  have := S.disc
  have := S.lat
  let e : S.L ≃+ (Module.Free.ChooseBasisIndex ℤ S.L → ℤ) :=
    (Module.Free.chooseBasis ℤ S.L).equivFun.toAddEquiv
  refine ge_of_tendsto (S.tendsto_R e) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← S.Φ_div e n]
  have hcard : 0 < #(S.F e n) := by
    rw [S.card_F e n, card_box]
    exact Nat.mul_pos S.m_pos (pow_pos hn _)
  have hpos : (0 : ℝ) < #(S.F e n) := by exact_mod_cast hcard
  calc eInf ≤ E #(S.F e n) / #(S.F e n) := eInf_le _ hcard.ne'
    _ ≤ Φ (S.F e n) / #(S.F e n) := by gcongr; exact E_le_Φ _

/-- With the upper bound above, the open statement is equivalent to the existence of a periodic set
whose energy per particle is `≤ e∞` (equivalently `= e∞`). The open problem is exactly this
attainment; this theorem does not prove it. -/
theorem statement_iff_le : Statement ↔ ∃ S : PeriodicSet, S.energyPerParticle ≤ eInf := by
  rw [statement_iff]
  exact ⟨fun ⟨S, h⟩ => ⟨S, h.le⟩,
    fun ⟨S, h⟩ => ⟨S, le_antisymm h (eInf_le_energyPerParticle S)⟩⟩

end PhysicsOpen.LennardJones
