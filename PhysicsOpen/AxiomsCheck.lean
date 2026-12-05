import PhysicsOpen.LennardJonesUpper
import PhysicsOpen.RestrictedCoulombSmall

/-!
Prints the axioms of the main results; every line must list only
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms PhysicsOpen.LennardJones.eInf_le_energyPerParticle
#print axioms PhysicsOpen.LennardJones.statement_iff_le
#print axioms PhysicsOpen.RestrictedCoulomb.second_diff_nonneg_small
#print axioms PhysicsOpen.RestrictedCoulomb.second_diff_nonneg_top
#print axioms PhysicsOpen.RestrictedCoulomb.second_diff_nonneg_of_card_le_five
#print axioms PhysicsOpen.RestrictedCoulomb.E_eq_sum_lt
#print axioms PhysicsOpen.RestrictedCoulomb.coulomb_weights
