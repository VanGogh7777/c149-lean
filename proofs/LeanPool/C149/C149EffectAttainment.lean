module

public import LeanPool.C149.C149EffectZeroCost
public import Mathlib.Topology.Order.Compact

@[expose] public section


/-! Compactness and primal attainment for the actual fixed-generator effect
problem. These are independent of the multiplier argument and do not assume
an optimizer or a supporting line. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem continuous_sandwich (tau : Matrix H H ℂ) : Continuous (sandwich tau) := by
  unfold sandwich
  fun_prop

theorem continuous_X (tau G0 G1 : Matrix H H ℂ) : Continuous (X tau G0 G1) := by
  unfold X
  have ht : Continuous (rTr : Matrix H H ℂ → ℝ) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (ht.comp ((continuous_sandwich tau).mul continuous_const)).add
    (ht.comp ((continuous_const.sub (continuous_sandwich tau)).mul continuous_const))

theorem continuous_Y (tau B0 B1 : Matrix H H ℂ) : Continuous (Y tau B0 B1) :=
  continuous_X tau B0 B1

/-- The full complex Loewner effect interval is compact in finite dimension. -/
theorem effect_isCompact : IsCompact {E : Matrix H H ℂ | Effect E} := by
  have hclosed : IsClosed {E : Matrix H H ℂ | Effect E} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const)
  apply (ProperSpace.isCompact_closedBall (0 : Matrix H H ℂ) ‖(1 : Matrix H H ℂ)‖).of_isClosed_subset hclosed
  intro E hE
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    CStarAlgebra.norm_le_norm_of_le_of_nonneg hE.2 hE.1

def feasibleEffects (tau G0 G1 : Matrix H H ℂ) (xi : ℝ) : Set (Matrix H H ℂ) :=
  {E | Effect E ∧ X tau G0 G1 E≤xi}

theorem feasibleEffects_isCompact (tau G0 G1 : Matrix H H ℂ) (xi : ℝ) :
    IsCompact (feasibleEffects tau G0 G1 xi) :=
  effect_isCompact.inter_right (isClosed_le (continuous_X tau G0 G1) continuous_const)

/-- Actual fixed-rate primal maximum, with no desired attainment premise. -/
theorem exists_effect_maximizer (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0≤tau) (hG0 : 0≤G0) (hG1 : 0≤G1) (hcomp : G0*tau*G1=0) (hxi : 0≤xi) :
    ∃ E : Matrix H H ℂ, Effect E ∧ X tau G0 G1 E≤xi ∧
      ∀ F : Matrix H H ℂ, Effect F → X tau G0 G1 F≤xi → Y tau B0 B1 F≤Y tau B0 B1 E := by
  obtain ⟨Z,hZ,hXZ⟩ := exists_zeroCost_effect tau G0 G1 htau hG0 hG1 hcomp
  have hne : (feasibleEffects tau G0 G1 xi).Nonempty := ⟨Z,hZ,by simpa [hXZ] using hxi⟩
  obtain ⟨E,hE,hm⟩ := (feasibleEffects_isCompact tau G0 G1 xi).exists_isMaxOn hne
    (continuous_Y tau B0 B1).continuousOn
  exact ⟨E,hE.1,hE.2,fun F hF hXF => hm ⟨hF,hXF⟩⟩

#print axioms continuous_X
#print axioms effect_isCompact
#print axioms feasibleEffects_isCompact
#print axioms exists_effect_maximizer
end C149.ComparisonEffects
