import PhysicsOpen.LennardJones

/-!
# Sanity results for the Lennard-Jones statement (KNOWN facts, formalized here)

These are elementary, well-known facts. They are NOT progress on the open problem; they check
that the formal definitions in `PhysicsOpen.LennardJones` behave as intended (no junk values):

* `neg_one_le_V`: the pair potential is bounded below by `-1` (its well depth).
* `V_well`: the minimum `-1` is attained at `r = 2^{1/6}`.
* `E_ge`: `E N ≥ -(number of pairs)`, so `E N` is a genuine infimum (bounded below, nonempty);
  this is inequality (7) of the Blanc–Lewin review with `E(2) = -1`.
* `E_eq_of_le_four`: for `N ≤ 4` the minimum energy is exactly `-(number of pairs)`: all pairs
  sit at the bottom of the well (points of a regular tetrahedron of side `2^{1/6}`).
  In particular `E 2 = -1`, `E 3 = -3`, `E 4 = -6`.
-/

open Filter Topology

namespace PhysicsOpen.LennardJones

theorem V_eq (r : ℝ) : V r = 4 * ((r ^ (-6 : ℤ)) ^ 2 - r ^ (-6 : ℤ)) := by
  unfold V
  congr 2
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

/-- The Lennard-Jones potential is bounded below by its well depth `-1`. -/
theorem neg_one_le_V (r : ℝ) : -1 ≤ V r := by
  rw [V_eq]
  nlinarith [sq_nonneg (2 * r ^ (-6 : ℤ) - 1)]

/-- The well bottom: `V (2^{1/6}) = -1`. -/
theorem V_well : V ((2 : ℝ) ^ (1 / 6 : ℝ)) = -1 := by
  have h : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ (-6 : ℤ) = 1 / 2 := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  rw [V_eq, h]
  norm_num

/-- Number of unordered pairs among `N` labelled particles, as a real number. -/
noncomputable def pairCount (N : ℕ) : ℝ := ∑ i : Fin N, ((Finset.Ioi i).card : ℝ)

theorem configEnergy_ge {N : ℕ} (x : Fin N → Pt) : -pairCount N ≤ configEnergy x := by
  unfold configEnergy pairCount
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : -((Finset.Ioi i).card : ℝ) = ∑ _j ∈ Finset.Ioi i, (-1 : ℝ) := by simp
  rw [h]
  exact Finset.sum_le_sum (fun j _ => neg_one_le_V _)

/-- `N` distinct collinear points. -/
noncomputable def line (N : ℕ) : Fin N → Pt := fun i => EuclideanSpace.single 0 ((i : ℕ) : ℝ)

theorem line_injective (N : ℕ) : Function.Injective (line N) := by
  intro i j h
  have h0 := congrArg (fun v : Pt => v 0) h
  simp [line] at h0
  exact Fin.ext (by exact_mod_cast h0)

instance (N : ℕ) : Nonempty {x : Fin N → Pt // Function.Injective x} :=
  ⟨⟨line N, line_injective N⟩⟩

theorem bddBelow_configEnergy (N : ℕ) :
    BddBelow (Set.range fun x : {x : Fin N → Pt // Function.Injective x} => configEnergy x.1) :=
  ⟨-pairCount N, by rintro _ ⟨x, rfl⟩; exact configEnergy_ge x.1⟩

/-- `E N` is bounded below by `-(number of pairs)`; in particular it is a genuine infimum. -/
theorem E_ge (N : ℕ) : -pairCount N ≤ E N :=
  le_ciInf (fun x => configEnergy_ge x.1)

theorem E_le {N : ℕ} (x : Fin N → Pt) (hx : Function.Injective x) : E N ≤ configEnergy x :=
  ciInf_le (bddBelow_configEnergy N) ⟨x, hx⟩

/-- The simple cubic lattice `ℤ³` with one point per cell, as a `PeriodicSet`
(shows that the existential in `Statement` ranges over a nonempty type). -/
noncomputable def cubic : PeriodicSet where
  L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  m := 1
  m_pos := Nat.one_pos
  a := fun _ => 0
  distinct := fun j k h => absurd (Subsingleton.elim j k) h

/-! ### The regular tetrahedron of side `2^{1/6}` -/

/-- Side length `2^{1/6}` (the minimizer of `V`). -/
noncomputable def d0 : ℝ := (2 : ℝ) ^ (1 / 6 : ℝ)

/-- Scale so that the tetrahedron `(±1,±1,±1)` (even sign patterns) has side `d0`. -/
noncomputable def c0 : ℝ := d0 / (2 * Real.sqrt 2)

/-- Sign patterns of a regular tetrahedron inscribed in the cube `[-1,1]³`. -/
def signs : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Vertices of a regular tetrahedron of side `d0`. -/
noncomputable def tetra (k : Fin 4) : Pt := WithLp.toLp 2 (fun a => c0 * signs k a)

theorem c0_sq_mul_eight : c0 ^ 2 * 8 = d0 ^ 2 := by
  unfold c0
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem d0_pos : 0 < d0 := by unfold d0; positivity

theorem dist_tetra {k l : Fin 4} (h : k ≠ l) : dist (tetra k) (tetra l) = d0 := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ a, dist (tetra k a) (tetra l a) ^ 2) = d0 ^ 2 := by
    rw [← c0_sq_mul_eight]
    simp only [tetra, PiLp.toLp_apply, Real.dist_eq, sq_abs, Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> simp_all [signs] <;> ring
  rw [hsum, Real.sqrt_sq d0_pos.le]

theorem tetra_injective : Function.Injective tetra := by
  intro k l hkl
  by_contra h
  have := dist_tetra h
  rw [hkl, dist_self] at this
  exact d0_pos.ne' this.symm

/-- For `N ≤ 4` particles the minimum energy is exactly `-(number of pairs)`. -/
theorem E_eq_of_le_four {N : ℕ} (hN : N ≤ 4) : E N = -pairCount N := by
  apply le_antisymm _ (E_ge N)
  let x : Fin N → Pt := fun i => tetra (Fin.castLE hN i)
  have hx : Function.Injective x := tetra_injective.comp (Fin.castLE_injective hN)
  have hE : configEnergy x = -pairCount N := by
    unfold configEnergy pairCount
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hterm : ∀ j ∈ Finset.Ioi i, V (dist (x i) (x j)) = -1 := by
      intro j hj
      have hij : Fin.castLE hN i ≠ Fin.castLE hN j := by
        intro h
        have := Fin.castLE_injective hN h
        subst this
        simp at hj
      simp only [x]
      rw [dist_tetra hij]
      exact V_well
    rw [Finset.sum_congr rfl hterm]
    simp
  exact hE ▸ E_le x hx

theorem pairCount_two : pairCount 2 = 1 := by
  simp [pairCount, Fin.sum_univ_two]
theorem pairCount_three : pairCount 3 = 3 := by
  simp [pairCount, Fin.sum_univ_three]; norm_num
theorem pairCount_four : pairCount 4 = 6 := by
  simp [pairCount, Fin.sum_univ_four]; norm_num

theorem E_two : E 2 = -1 := by rw [E_eq_of_le_four (by norm_num), pairCount_two]
theorem E_three : E 3 = -3 := by rw [E_eq_of_le_four (by norm_num), pairCount_three]
theorem E_four : E 4 = -6 := by rw [E_eq_of_le_four (by norm_num), pairCount_four]

end PhysicsOpen.LennardJones
