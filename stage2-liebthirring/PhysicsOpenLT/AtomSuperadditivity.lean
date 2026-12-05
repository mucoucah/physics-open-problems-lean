import LiebThirring.Ionization.EscapingSelectedEnergy
import LiebThirring.Ionization.EscapingSectorKernels
import LiebThirring.Ionization.EscapeMonotonicity
import LiebThirring.Variational.GroundStateEnergyFinite
import LiebThirring.Variational.TrialVacuum
import LiebThirring.Variational.SlicesSubsetEnergy

/-!
# Superadditivity of the atomic ground-state energy, and convexity at `N = 1`

For one nucleus of charge `Z ≥ 0` (any real charge, any spin multiplicity `q ≥ 1`) and
`k ≤ N`:

  `E(k) + E(N - k) ≤ E(N)`                              (`atomicGroundStateEnergy_superadditive`)

In particular `E(1) - E(0) ≤ E(2) - E(1)` (`atomicGroundStateEnergy_convex_at_one`): the
first instance (`N = 1`) of the convexity conjecture holds for every atom.

STATUS: this is an elementary, well-known fact (split the electrons into two groups, drop the
nonnegative repulsion between the groups, and bound each group by its own ground-state energy).
It is NOT progress on the open problem, which concerns `N ≥ 2` (the known counterexample for
non-integer charges is at `N = 3`). What is new here is only the Lean formalization.

CREDIT: everything rests on the LiebThirring library of Scott Armstrong and Amélie Loher
(https://github.com/scottnarmstrong/LiebThirring, commit 8bf4656, Apache-2.0). The proof of
`block_bound` below is copied from their
`LiebThirring.atomicGroundStateEnergy_mul_norm_sq_le_selectedEnergy_of_finite`
(file `LiebThirring/Ionization/EscapingSelectedEnergy.lean`), stopping one step earlier so that the
selected block keeps only its own kinetic energy; `rep_eq_pairs` copies the proof of their private
`electronRepulsion_eq_sectorIncreasingPairs` (file `LiebThirring/Ionization/EscapingSectorKernels.lean`).
-/

open MeasureTheory WithLp
open scoped ENNReal NNReal Classical

namespace PhysicsOpenLT

open LiebThirring LiebThirring.Sobolev LiebThirring.Variational

/-- Block variational bound keeping only the block's own kinetic energy.
CREDIT: proof copied from Armstrong–Loher, `atomicGroundStateEnergy_mul_norm_sq_le_selectedEnergy_of_finite`. -/
theorem block_bound (q : ℕ) (hq : 1 ≤ q) {N k : ℕ} (Z : ℝ≥0) (S : Set (Fin N))
    (e : Fin k ≃ S) (v : State N q) (hvkin : kineticEnergy v < ⊤)
    (hv : ∀ σ : Equiv.Perm (Fin N), (∀ i, i ∈ S ↔ σ i ∈ S) →
      ∀ᵐ x ∂(volume : Measure (Configuration N)), ∀ s : SpinLabels N q,
        v (permutePositions σ x) (permuteSpins σ s) =
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * v x s)
    (hattrfin : (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0)
      (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) < ⊤) :
    (atomicGroundStateEnergy k q Z).toReal * ‖v‖ ^ 2 ≤
      (∫ y : SubsetSpectatorConfiguration S,
        ∑ α : SubsetSpectatorSpins S q,
          (kineticEnergy (subsetParticleSlice S e v y α)).toReal) +
      (∫⁻ X : Configuration N, electronRepulsion
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2).toReal -
      (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0)
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2).toReal := by
  classical
  have hrepfin := (lintegral_subsetSelectedRepulsion_le S e v).trans_lt
      (lintegral_electronRepulsion_lt_top v hvkin)
  let block : Set (Fin N) := S
  let z : Fin 1 → ℝ≥0 := fun _ => Z
  let pos : Fin 1 → Position := fun _ => 0
  let rep : SubsetSpectatorConfiguration block × Configuration k → ℝ≥0∞ :=
    fun x => electronRepulsion x.2
  let attr : SubsetSpectatorConfiguration block × Configuration k → ℝ≥0∞ :=
    fun x => attraction z pos x.2
  have hrepmeas : Measurable rep := Assembly.measurable_electronRepulsion.comp measurable_snd
  have hattrmeas : Measurable attr := (measurable_attraction z pos).comp measurable_snd
  obtain ⟨g, hg⟩ := exists_weakDerivatives_of_kineticEnergy_lt_top v hvkin
  have hki := integrable_subsetParticleSlice_kineticEnergy_toReal block e v g hg
  have hr := integrable_subsetParticleSlice_expectation block e v rep hrepmeas hrepfin
  have ha := integrable_subsetParticleSlice_expectation block e v attr hattrmeas hattrfin
  have hnuc : nuclearRepulsion z pos = 0 := by simp only [z, pos, nuclearRepulsion]; simp
  have hs : Integrable (fun y : SubsetSpectatorConfiguration block =>
      ∑ α : SubsetSpectatorSpins block q, fullRealEnergy z pos
        (subsetParticleSlice block e v y α)) := by
    apply ((hki.add hr).sub ha).congr
    filter_upwards [] with y
    simp only [fullRealEnergy, hnuc, ENNReal.toReal_zero, zero_mul, add_zero,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, rep, attr]
  have hpoint : ∀ᵐ y : SubsetSpectatorConfiguration block,
      (atomicGroundStateEnergy k q Z).toReal *
        (∑ α : SubsetSpectatorSpins block q, ‖subsetParticleSlice block e v y α‖ ^ 2) ≤
      ∑ α : SubsetSpectatorSpins block q,
        fullRealEnergy z pos (subsetParticleSlice block e v y α) := by
    filter_upwards [stabilizerSubsetParticleFormSlice_ae block e v hvkin hv] with y hy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    have h := atomicGroundStateEnergy_mul_norm_sq_le_stabilizerSliceEnergy q hq Z block e v y α
    rw [hy α] at h
    exact h
  have hi := integral_mono_ae
    ((integrable_sum_subsetParticleSlice_norm_sq block e v).const_mul
      (atomicGroundStateEnergy k q Z).toReal) hs hpoint
  rw [integral_const_mul, integral_subsetParticleSlice_norm_sq] at hi
  have he : (∫ y : SubsetSpectatorConfiguration block,
      ∑ α : SubsetSpectatorSpins block q,
        fullRealEnergy z pos (subsetParticleSlice block e v y α)) =
      (∫ y : SubsetSpectatorConfiguration block,
        ∑ α : SubsetSpectatorSpins block q,
          (kineticEnergy (subsetParticleSlice block e v y α)).toReal) +
      (∫⁻ X : Configuration N, rep ((subsetOrderedInsertion block e).symm X) * ‖v X‖ₑ ^ 2).toReal -
      (∫⁻ X : Configuration N, attr ((subsetOrderedInsertion block e).symm X) * ‖v X‖ₑ ^ 2).toReal := by
    have hsplit := integral_sub (hki.add hr) ha
    simp only [Pi.add_apply] at hsplit
    rw [integral_add hki hr,
      integral_subsetParticleSlice_expectation block e v rep hrepmeas hrepfin,
      integral_subsetParticleSlice_expectation block e v attr hattrmeas hattrfin] at hsplit
    simpa only [fullRealEnergy, hnuc, ENNReal.toReal_zero, zero_mul, add_zero,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, rep, attr]
      using hsplit
  rw [he] at hi
  exact hi

/-- Positions of the selected block, read off from the full configuration. -/
theorem pos_sel {N k : ℕ} (S : Set (Fin N)) (e : Fin k ≃ S) (X : Configuration N) (j : Fin k) :
    particlePosition (((subsetOrderedInsertion S e).symm X).2) j =
      particlePosition X (e j).val := by
  have h := particlePosition_subsetOrderedInsertion_mem S e
    ((subsetOrderedInsertion S e).symm X).1 ((subsetOrderedInsertion S e).symm X).2 j
  simpa only [Prod.mk.eta, MeasurableEquiv.apply_symm_apply] using h.symm

/-- Splitting a sum over `Fin N` along a set and its complement, each enumerated by an
equivalence. -/
theorem sum_split {M : Type*} [AddCommMonoid M] {N k k' : ℕ} (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S') (F : Fin N → M) :
    (∑ j, F (e j).val) + (∑ j, F (e' j).val) = ∑ i, F i := by
  subst hS'
  have h1 : (∑ j, F (e j).val) = ∑ i : S, F i.val := Equiv.sum_comp e (fun i : S => F i.val)
  have h2 : (∑ j, F (e' j).val) = ∑ i : (Sᶜ : Set (Fin N)), F i.val :=
    Equiv.sum_comp e' (fun i : (Sᶜ : Set (Fin N)) => F i.val)
  rw [h1, h2, ← Equiv.sum_comp (Equiv.Set.sumCompl S) F, Fintype.sum_sum_type]
  simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

/-- Increasing pairs. -/
def P (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2)

/-- CREDIT: proof copied from Armstrong–Loher's private `electronRepulsion_eq_sectorIncreasingPairs`. -/
theorem rep_eq_pairs {n : ℕ} (x : Configuration n) :
    electronRepulsion x = ∑ ij ∈ P n,
      coulombKernel (particlePosition x ij.1) (particlePosition x ij.2) := by
  unfold electronRepulsion P
  simp only [Finset.sum_filter]
  simpa using (Finset.sum_product (Finset.univ : Finset (Fin n))
    (Finset.univ : Finset (Fin n))
    (fun ij : Fin n × Fin n => if ij.1 < ij.2 then
      coulombKernel (particlePosition x ij.1) (particlePosition x ij.2) else 0)).symm

/-- Pair embedding induced by an enumeration of a block. -/
def pairEmb {N k : ℕ} (S : Set (Fin N)) (e : Fin k ≃ S) : Fin k × Fin k ↪ Fin N × Fin N :=
  ⟨fun p => ((e p.1).val, (e p.2).val), by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective (Subtype.ext h.1)) (e.injective (Subtype.ext h.2))⟩

theorem rep_sel {N k : ℕ} (S : Set (Fin N)) (e : Fin k ≃ S) (X : Configuration N) :
    electronRepulsion (((subsetOrderedInsertion S e).symm X).2) =
      ∑ p ∈ (P k).map (pairEmb S e),
        coulombKernel (particlePosition X p.1) (particlePosition X p.2) := by
  rw [rep_eq_pairs, Finset.sum_map]
  simp only [pos_sel]
  rfl

theorem map_subset {N k : ℕ} (S : Set (Fin N)) (e : Fin k ≃ S)
    (he : ∀ a b : Fin k, a < b → (e a).val < (e b).val) :
    (P k).map (pairEmb S e) ⊆ P N := by
  intro p hp
  simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  exact he _ _ hq

/-- Repulsion within the block plus repulsion within the complement is at most the total. -/
theorem rep_split_le {N k k' : ℕ} (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S')
    (he : ∀ a b : Fin k, a < b → (e a).val < (e b).val)
    (he' : ∀ a b : Fin k', a < b → (e' a).val < (e' b).val) (X : Configuration N) :
    electronRepulsion (((subsetOrderedInsertion S e).symm X).2) +
      electronRepulsion (((subsetOrderedInsertion S' e').symm X).2)
      ≤ electronRepulsion X := by
  rw [rep_sel, rep_sel, rep_eq_pairs, ← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset
    exact Finset.union_subset (map_subset _ e he) (map_subset _ e' he')
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_map] at hp hp'
    obtain ⟨a, -, rfl⟩ := hp
    obtain ⟨b, -, hb⟩ := hp'
    have hb1 : (e' b.1).val = (e a.1).val := congrArg Prod.fst hb
    have h1 : ((e' b.1).val : Fin N) ∈ Sᶜ := hS' ▸ (e' b.1).property
    have h2 : ((e a.1).val : Fin N) ∈ S := (e a.1).property
    rw [hb1] at h1
    exact h1 h2

/-- Attraction splits exactly between a block and its complement. -/
theorem attr_split {N k k' : ℕ} (Z : ℝ≥0) (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S') (X : Configuration N) :
    attraction (fun _ : Fin 1 => Z) (fun _ => 0)
        (((subsetOrderedInsertion S e).symm X).2) +
      attraction (fun _ : Fin 1 => Z) (fun _ => 0)
        (((subsetOrderedInsertion S' e').symm X).2) =
      attraction (fun _ : Fin 1 => Z) (fun _ => 0) X := by
  simp only [attraction, pos_sel]
  exact sum_split S e hS' e' (fun i => ∑ m : Fin 1, (Z : ℝ≥0∞) * coulombKernel (particlePosition X i) 0)

/-- Kinetic energy splits exactly between a block and its complement. -/
theorem kinetic_split {N q k k' : ℕ} (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S')
    (v : State N q) (hvkin : kineticEnergy v < ⊤) :
    (∫ y : SubsetSpectatorConfiguration S,
        ∑ α : SubsetSpectatorSpins S q,
          (kineticEnergy (subsetParticleSlice S e v y α)).toReal) +
      (∫ y : SubsetSpectatorConfiguration S',
        ∑ α : SubsetSpectatorSpins S' q,
          (kineticEnergy (subsetParticleSlice S' e' v y α)).toReal) =
      (kineticEnergy v).toReal := by
  obtain ⟨g, hg⟩ := exists_weakDerivatives_of_kineticEnergy_lt_top v hvkin
  rw [integral_subsetParticleSlice_kineticEnergy_toReal S e v g hg,
    integral_subsetParticleSlice_kineticEnergy_toReal S' e' v g hg,
    kineticEnergy_toReal_eq_sum_weakDerivative_norm_sq v g hg, Fintype.sum_prod_type]
  exact sum_split S e hS' e' (fun i => ∑ a : Fin 3, ‖g (i, a)‖ ^ 2)

theorem atomic_finite (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (Z : ℝ≥0) :
    atomicGroundStateEnergy N q Z ≠ ⊤ ∧ atomicGroundStateEnergy N q Z ≠ ⊥ :=
  groundStateEnergy_ne_top_ne_bot q hq N 1 _ _ _

/-- The two-block energy bound for one normalized antisymmetric state. -/
theorem core (q : ℕ) (hq : 1 ≤ q) (Z : ℝ≥0) {N k k' : ℕ} (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S')
    (he : ∀ a b : Fin k, a < b → (e a).val < (e b).val)
    (he' : ∀ a b : Fin k', a < b → (e' a).val < (e' b).val)
    (v : State N q) (hvkin : kineticEnergy v < ⊤) (hanti : antisymmetric v) (hnorm1 : ‖v‖ = 1) :
    (atomicGroundStateEnergy k q Z).toReal + (atomicGroundStateEnergy k' q Z).toReal ≤
      fullRealEnergy (fun _ : Fin 1 => Z) (fun _ => (0 : Position)) v := by
  have hnorm : ‖v‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
  -- attraction: exact split, and finiteness of both pieces
  have hmeasS : AEMeasurable (fun X : Configuration N => attraction (fun _ : Fin 1 => Z)
      (fun _ => (0 : Position)) (((subsetOrderedInsertion S e).symm X).2) *
        ‖v X‖ₑ ^ 2) :=
    ((measurable_attraction _ _).comp
      (measurable_snd.comp (subsetOrderedInsertion S e).symm.measurable)).aemeasurable.mul
      ((Lp.aestronglyMeasurable v).enorm.pow_const 2)
  have hattrEq : (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0) X *
        ‖v X‖ₑ ^ 2) =
      (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0)
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) +
      (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0)
        (((subsetOrderedInsertion S' e').symm X).2) * ‖v X‖ₑ ^ 2) := by
    rw [← lintegral_add_left' hmeasS]
    apply lintegral_congr
    intro X
    rw [← add_mul, attr_split Z S e hS' e' X]
  have hattrTot : (∫⁻ X : Configuration N, attraction (fun _ : Fin 1 => Z) (fun _ => 0) X *
      ‖v X‖ₑ ^ 2) < ⊤ :=
    lintegral_attraction_lt_top (fun _ : Fin 1 => Z) (fun _ => (0 : Position)) v hvkin
  rw [hattrEq] at hattrTot
  have haS := (le_self_add).trans_lt hattrTot
  have haSc := (le_add_self).trans_lt hattrTot
  have hattrR := congrArg ENNReal.toReal hattrEq
  rw [ENNReal.toReal_add haS.ne haSc.ne] at hattrR
  -- block bounds
  have h1 := block_bound q hq Z S e v hvkin (fun σ _ => hanti σ) haS
  have h2 := block_bound q hq Z S' e' v hvkin (fun σ _ => hanti σ) haSc
  have hkin := kinetic_split S e hS' e' v hvkin
  -- repulsion
  have hrepTot : (∫⁻ X : Configuration N, electronRepulsion X * ‖v X‖ₑ ^ 2) < ⊤ :=
    lintegral_electronRepulsion_lt_top v hvkin
  have hrepLe : (∫⁻ X : Configuration N, electronRepulsion
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) +
      (∫⁻ X : Configuration N, electronRepulsion
        (((subsetOrderedInsertion S' e').symm X).2) * ‖v X‖ₑ ^ 2) ≤
      ∫⁻ X : Configuration N, electronRepulsion X * ‖v X‖ₑ ^ 2 := by
    refine (le_lintegral_add _ _).trans (lintegral_mono fun X => ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (rep_split_le S e hS' e' he he' X) bot_le
  have hrepS := (le_self_add.trans hrepLe).trans_lt hrepTot
  have hrepSc := (le_add_self.trans hrepLe).trans_lt hrepTot
  have hrepR := ENNReal.toReal_mono hrepTot.ne hrepLe
  rw [ENNReal.toReal_add hrepS.ne hrepSc.ne] at hrepR
  have hnuc : (nuclearRepulsion (fun _ : Fin 1 => Z) (fun _ => (0 : Position))).toReal = 0 := by
    rw [nuclearRepulsion_single, ENNReal.toReal_zero]
  simp only [fullRealEnergy, hnuc, zero_mul, add_zero]
  rw [hnorm] at h1 h2
  linarith

theorem le_atomic_of_forall (q N : ℕ) (Z : ℝ≥0) (c : ℝ)
    (h : ∀ ψ : FormDomain N q, ‖(ψ : State N q)‖ = 1 →
      c ≤ fullRealEnergy (fun _ : Fin 1 => Z) (fun _ => (0 : Position)) (ψ : State N q)) :
    (c : EReal) ≤ atomicGroundStateEnergy N q Z := by
  unfold atomicGroundStateEnergy groundStateEnergy
  exact le_iInf fun ψ => EReal.coe_le_coe_iff.mpr (h ψ.val ψ.property)

/-- **Superadditivity of the atomic ground-state energy** (known; formalized here). -/
theorem atomicGroundStateEnergy_superadditive (q : ℕ) (hq : 1 ≤ q) (Z : ℝ≥0) {k N : ℕ}
    (hk : k ≤ N) :
    atomicGroundStateEnergy k q Z + atomicGroundStateEnergy (N - k) q Z ≤
      atomicGroundStateEnergy N q Z := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (n := k) (by simpa using hk)
  have hSc : (Sᶜ).card = N - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  let T : Set (Fin N) := (S : Set (Fin N))
  let e : Fin k ≃ T := (S.orderIsoOfFin hS).toEquiv
  let T' : Set (Fin N) := ((Sᶜ : Finset (Fin N)) : Set (Fin N))
  have hT' : T' = Tᶜ := Finset.coe_compl S
  let e' : Fin (N - k) ≃ T' := (Sᶜ.orderIsoOfFin hSc).toEquiv
  have he : ∀ a b : Fin k, a < b → (e a).val < (e b).val := fun a b h =>
    (S.orderIsoOfFin hS).strictMono h
  have he' : ∀ a b : Fin (N - k), a < b → (e' a).val < (e' b).val := fun a b h =>
    (Sᶜ.orderIsoOfFin hSc).strictMono h
  rw [← EReal.coe_toReal (atomic_finite q hq k Z).1 (atomic_finite q hq k Z).2,
    ← EReal.coe_toReal (atomic_finite q hq (N - k) Z).1 (atomic_finite q hq (N - k) Z).2,
    ← EReal.coe_add]
  exact le_atomic_of_forall q N Z _ fun ψ hψ =>
    core q hq Z T e hT' e' he he' (ψ : State N q) ψ.property.2 ψ.property.1 hψ

/-- **Convexity at `N = 1` for every atom** (known; formalized here):
`E(1) + E(1) ≤ E(0) + E(2)`, i.e. `E(1) - E(0) ≤ E(2) - E(1)`, for every real charge `Z ≥ 0`
and every spin multiplicity `q ≥ 1`. -/
theorem atomicGroundStateEnergy_convex_at_one (q : ℕ) (hq : 1 ≤ q) (Z : ℝ≥0) :
    atomicGroundStateEnergy 1 q Z + atomicGroundStateEnergy 1 q Z ≤
      atomicGroundStateEnergy 0 q Z + atomicGroundStateEnergy 2 q Z := by
  have h := atomicGroundStateEnergy_superadditive q hq Z (k := 1) (N := 2) (by norm_num)
  rw [atomicGroundStateEnergy_vacuum q hq Z, zero_add]
  simpa using h

end PhysicsOpenLT
