import PhysicsOpenLT.Bridge

/-!
# Superadditivity of MOLECULAR ground-state energies, and convexity at `N = 1`

For any finite set of nuclei (charges `z m ≥ 0`, distinct positions `R m`), any spin multiplicity
`q ≥ 1` and `k ≤ N`, with `U` the nuclear repulsion:

  `E(k) + E(N - k) ≤ E(N) + U`        (`groundStateEnergy_superadditive`)

i.e. the ELECTRONIC energy `e = E - U` is superadditive; in particular
`E(1) - E(0) ≤ E(2) - E(1)` for every molecule (`groundStateEnergy_convex_at_one`), the `N = 1`
case of `PhysicsOpen.Coulomb.Statement` (`statement_at_one`).

STATUS: elementary and well known (split the electrons into two groups, drop the nonnegative
repulsion between the groups, bound each group by its own ground-state energy in the field of
ALL nuclei). NOT progress on the open problem (`N ≥ 2`). New here: only the Lean formalization.

CREDIT: rests on the LiebThirring library of Scott Armstrong and Amélie Loher
(https://github.com/scottnarmstrong/LiebThirring, commit 8bf4656, Apache-2.0). The proof of
`mol_block_bound` adapts their `atomicGroundStateEnergy_mul_norm_sq_le_selectedEnergy_of_finite`
(file `LiebThirring/Ionization/EscapingSelectedEnergy.lean`) from one nucleus to `M` nuclei.
-/

open MeasureTheory WithLp
open scoped ENNReal NNReal Classical

namespace PhysicsOpenLT

open LiebThirring LiebThirring.Sobolev LiebThirring.Variational

/-- Block variational bound for `M` nuclei, keeping only the block's own kinetic energy.
CREDIT: adapted from Armstrong–Loher, `atomicGroundStateEnergy_mul_norm_sq_le_selectedEnergy_of_finite`. -/
theorem mol_block_bound (q : ℕ) (hq : 1 ≤ q) {N k M : ℕ} (z : Fin M → ℝ≥0) (R : Fin M → Position)
    (hR : Function.Injective R) (S : Set (Fin N))
    (e : Fin k ≃ S) (v : State N q) (hvkin : kineticEnergy v < ⊤)
    (hv : ∀ σ : Equiv.Perm (Fin N), (∀ i, i ∈ S ↔ σ i ∈ S) →
      ∀ᵐ x ∂(volume : Measure (Configuration N)), ∀ s : SpinLabels N q,
        v (permutePositions σ x) (permuteSpins σ s) =
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * v x s)
    (hattrfin : (∫⁻ X : Configuration N, attraction z R
      (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) < ⊤) :
    (groundStateEnergy k q M z R hR).toReal * ‖v‖ ^ 2 ≤
      (∫ y : SubsetSpectatorConfiguration S,
        ∑ α : SubsetSpectatorSpins S q,
          (kineticEnergy (subsetParticleSlice S e v y α)).toReal) +
      (∫⁻ X : Configuration N, electronRepulsion
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2).toReal +
      (nuclearRepulsion z R).toReal * ‖v‖ ^ 2 -
      (∫⁻ X : Configuration N, attraction z R
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2).toReal := by
  classical
  have hrepfin := (lintegral_subsetSelectedRepulsion_le S e v).trans_lt
      (lintegral_electronRepulsion_lt_top v hvkin)
  let block : Set (Fin N) := S
  let rep : SubsetSpectatorConfiguration block × Configuration k → ℝ≥0∞ :=
    fun x => electronRepulsion x.2
  let attr : SubsetSpectatorConfiguration block × Configuration k → ℝ≥0∞ :=
    fun x => attraction z R x.2
  have hrepmeas : Measurable rep := Assembly.measurable_electronRepulsion.comp measurable_snd
  have hattrmeas : Measurable attr := (measurable_attraction z R).comp measurable_snd
  obtain ⟨g, hg⟩ := exists_weakDerivatives_of_kineticEnergy_lt_top v hvkin
  have hki := integrable_subsetParticleSlice_kineticEnergy_toReal block e v g hg
  have hr := integrable_subsetParticleSlice_expectation block e v rep hrepmeas hrepfin
  have ha := integrable_subsetParticleSlice_expectation block e v attr hattrmeas hattrfin
  have hn := (integrable_sum_subsetParticleSlice_norm_sq block e v).const_mul
    (nuclearRepulsion z R).toReal
  have hs : Integrable (fun y : SubsetSpectatorConfiguration block =>
      ∑ α : SubsetSpectatorSpins block q, fullRealEnergy z R
        (subsetParticleSlice block e v y α)) := by
    apply (((hki.add hr).add hn).sub ha).congr
    filter_upwards [] with y
    simp only [fullRealEnergy, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply,
      Pi.sub_apply, rep, attr, Finset.mul_sum]
  have hpoint : ∀ᵐ y : SubsetSpectatorConfiguration block,
      (groundStateEnergy k q M z R hR).toReal *
        (∑ α : SubsetSpectatorSpins block q, ‖subsetParticleSlice block e v y α‖ ^ 2) ≤
      ∑ α : SubsetSpectatorSpins block q,
        fullRealEnergy z R (subsetParticleSlice block e v y α) := by
    filter_upwards [stabilizerSubsetParticleFormSlice_ae block e v hvkin hv] with y hy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    have h := groundStateEnergy_toReal_mul_norm_sq_le_realEnergy q hq k M z R hR
      (stabilizerSubsetParticleFormSlice block e v y α)
    rw [← fullRealEnergy_eq_realEnergy z R hR, hy α] at h
    exact h
  have hi := integral_mono_ae
    ((integrable_sum_subsetParticleSlice_norm_sq block e v).const_mul
      (groundStateEnergy k q M z R hR).toReal) hs hpoint
  rw [integral_const_mul, integral_subsetParticleSlice_norm_sq] at hi
  have he : (∫ y : SubsetSpectatorConfiguration block,
      ∑ α : SubsetSpectatorSpins block q,
        fullRealEnergy z R (subsetParticleSlice block e v y α)) =
      (∫ y : SubsetSpectatorConfiguration block,
        ∑ α : SubsetSpectatorSpins block q,
          (kineticEnergy (subsetParticleSlice block e v y α)).toReal) +
      (∫⁻ X : Configuration N, rep ((subsetOrderedInsertion block e).symm X) * ‖v X‖ₑ ^ 2).toReal +
      (nuclearRepulsion z R).toReal * ‖v‖ ^ 2 -
      (∫⁻ X : Configuration N, attr ((subsetOrderedInsertion block e).symm X) * ‖v X‖ₑ ^ 2).toReal := by
    have hkr := hki.add hr
    simp only [Pi.add_def] at hkr
    have hkrn := hkr.add hn
    simp only [Pi.add_def] at hkrn
    have hsplit := integral_sub hkrn ha
    rw [integral_add hkr hn, integral_add hki hr, integral_const_mul,
      integral_subsetParticleSlice_norm_sq,
      integral_subsetParticleSlice_expectation block e v rep hrepmeas hrepfin,
      integral_subsetParticleSlice_expectation block e v attr hattrmeas hattrfin] at hsplit
    simpa only [fullRealEnergy, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply,
      Pi.sub_apply, rep, attr, Finset.mul_sum] using hsplit
  rw [he] at hi
  exact hi

/-- Attraction to `M` nuclei splits exactly between a block and its complement. -/
theorem mol_attr_split {N k k' M : ℕ} (z : Fin M → ℝ≥0) (R : Fin M → Position) (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S') (X : Configuration N) :
    attraction z R (((subsetOrderedInsertion S e).symm X).2) +
      attraction z R (((subsetOrderedInsertion S' e').symm X).2) = attraction z R X := by
  simp only [attraction, pos_sel]
  exact sum_split S e hS' e' (fun i => ∑ m : Fin M, (z m : ℝ≥0∞) * coulombKernel (particlePosition X i) (R m))

/-- The two-block energy bound for one normalized antisymmetric state, `M` nuclei. -/
theorem mol_core (q : ℕ) (hq : 1 ≤ q) {M : ℕ} (z : Fin M → ℝ≥0) (R : Fin M → Position)
    (hR : Function.Injective R) {N k k' : ℕ} (S : Set (Fin N))
    (e : Fin k ≃ S) {S' : Set (Fin N)} (hS' : S' = Sᶜ) (e' : Fin k' ≃ S')
    (he : ∀ a b : Fin k, a < b → (e a).val < (e b).val)
    (he' : ∀ a b : Fin k', a < b → (e' a).val < (e' b).val)
    (v : State N q) (hvkin : kineticEnergy v < ⊤) (hanti : antisymmetric v) (hnorm1 : ‖v‖ = 1) :
    (groundStateEnergy k q M z R hR).toReal + (groundStateEnergy k' q M z R hR).toReal ≤
      fullRealEnergy z R v + (nuclearRepulsion z R).toReal := by
  have hnorm : ‖v‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
  have hmeasS : AEMeasurable (fun X : Configuration N => attraction z R
      (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) :=
    ((measurable_attraction _ _).comp
      (measurable_snd.comp (subsetOrderedInsertion S e).symm.measurable)).aemeasurable.mul
      ((Lp.aestronglyMeasurable v).enorm.pow_const 2)
  have hattrEq : (∫⁻ X : Configuration N, attraction z R X * ‖v X‖ₑ ^ 2) =
      (∫⁻ X : Configuration N, attraction z R
        (((subsetOrderedInsertion S e).symm X).2) * ‖v X‖ₑ ^ 2) +
      (∫⁻ X : Configuration N, attraction z R
        (((subsetOrderedInsertion S' e').symm X).2) * ‖v X‖ₑ ^ 2) := by
    rw [← lintegral_add_left' hmeasS]
    apply lintegral_congr
    intro X
    rw [← add_mul, mol_attr_split z R S e hS' e' X]
  have hattrTot : (∫⁻ X : Configuration N, attraction z R X * ‖v X‖ₑ ^ 2) < ⊤ :=
    lintegral_attraction_lt_top z R v hvkin
  rw [hattrEq] at hattrTot
  have haS := (le_self_add).trans_lt hattrTot
  have haSc := (le_add_self).trans_lt hattrTot
  have hattrR := congrArg ENNReal.toReal hattrEq
  rw [ENNReal.toReal_add haS.ne haSc.ne] at hattrR
  have h1 := mol_block_bound q hq z R hR S e v hvkin (fun σ _ => hanti σ) haS
  have h2 := mol_block_bound q hq z R hR S' e' v hvkin (fun σ _ => hanti σ) haSc
  have hkin := kinetic_split S e hS' e' v hvkin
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
  simp only [fullRealEnergy]
  rw [hnorm] at h1 h2
  rw [hnorm]
  linarith

theorem le_ground_of_forall (q N M : ℕ) (z : Fin M → ℝ≥0) (R : Fin M → Position)
    (hR : Function.Injective R) (c : ℝ)
    (h : ∀ ψ : FormDomain N q, ‖(ψ : State N q)‖ = 1 →
      c ≤ fullRealEnergy z R (ψ : State N q)) :
    (c : EReal) ≤ groundStateEnergy N q M z R hR := by
  unfold groundStateEnergy
  exact le_iInf fun ψ => EReal.coe_le_coe_iff.mpr (h ψ.val ψ.property)

/-- **Superadditivity of the electronic energy of any molecule** (known; formalized here):
`E(k) + E(N - k) ≤ E(N) + U`. -/
theorem groundStateEnergy_superadditive (q : ℕ) (hq : 1 ≤ q) (M : ℕ) (z : Fin M → ℝ≥0)
    (R : Fin M → Position) (hR : Function.Injective R) {k N : ℕ} (hk : k ≤ N) :
    groundStateEnergy k q M z R hR + groundStateEnergy (N - k) q M z R hR ≤
      groundStateEnergy N q M z R hR + ((nuclearRepulsion z R).toReal : EReal) := by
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
  have hk1 := groundStateEnergy_ne_top_ne_bot q hq k M z R hR
  have hk2 := groundStateEnergy_ne_top_ne_bot q hq (N - k) M z R hR
  have hN := groundStateEnergy_ne_top_ne_bot q hq N M z R hR
  rw [← EReal.coe_toReal hk1.1 hk1.2, ← EReal.coe_toReal hk2.1 hk2.2, ← EReal.coe_add,
    ← EReal.coe_toReal hN.1 hN.2, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlow : (((groundStateEnergy k q M z R hR).toReal +
      (groundStateEnergy (N - k) q M z R hR).toReal - (nuclearRepulsion z R).toReal : ℝ) : EReal)
      ≤ groundStateEnergy N q M z R hR :=
    le_ground_of_forall q N M z R hR _ fun ψ hψ => by
      have := mol_core q hq z R hR T e hT' e' he he' (ψ : State N q) ψ.property.2
        ψ.property.1 hψ
      linarith
  rw [← EReal.coe_toReal hN.1 hN.2, EReal.coe_le_coe_iff] at hlow
  linarith

/-- **Convexity at `N = 1` for every molecule** (known; formalized here):
`E(1) + E(1) ≤ E(0) + E(2)`, any charges `z ≥ 0`, any distinct positions, any `q ≥ 1`. -/
theorem groundStateEnergy_convex_at_one (q : ℕ) (hq : 1 ≤ q) (M : ℕ) (z : Fin M → ℝ≥0)
    (R : Fin M → Position) (hR : Function.Injective R) :
    groundStateEnergy 1 q M z R hR + groundStateEnergy 1 q M z R hR ≤
      groundStateEnergy 0 q M z R hR + groundStateEnergy 2 q M z R hR := by
  have h := groundStateEnergy_superadditive q hq M z R hR (k := 1) (N := 2) (by norm_num)
  rw [groundStateEnergy_vacuum q hq M z R hR]
  have h2 := groundStateEnergy_ne_top_ne_bot q hq 2 M z R hR
  rw [add_comm (((nuclearRepulsion z R).toReal : ℝ) : EReal)]
  simpa using h

end PhysicsOpenLT

namespace PhysicsOpen.Coulomb

/-- **The `N = 1` case of `Statement`** (all molecules; known, formalized). -/
theorem statement_at_one (M : ℕ) (z : Fin M → ℕ) (R : Fin M → Position)
    (hR : Function.Injective R) :
    molecularEnergy 1 M z R hR + molecularEnergy 1 M z R hR ≤
      molecularEnergy 0 M z R hR + molecularEnergy 2 M z R hR :=
  PhysicsOpenLT.groundStateEnergy_convex_at_one 2 (by norm_num) M _ R hR

end PhysicsOpen.Coulomb
