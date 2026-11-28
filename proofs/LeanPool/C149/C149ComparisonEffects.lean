module

public import LeanPool.C149.C149GeneralRateOperators

@[expose] public section


/-! The comparison-effect coordinates of Appendix D, with the literal square
root of the fixed helper. All comparisons and tests are arbitrary complex
matrices; no diagonal restriction is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap C149.GeneralRateProfile C149.DRE43ThresholdSupport
variable {H : Type*} [Fintype H] [DecidableEq H]

def Effect (E : Matrix H H ℂ) : Prop := 0 ≤ E ∧ E ≤ 1

def sandwich (tau E : Matrix H H ℂ) : Matrix H H ℂ := CFC.sqrt tau * E * CFC.sqrt tau

def pullback (tau C : Matrix H H ℂ) : Matrix H H ℂ := (CFC.sqrt tau)⁻¹ * C * (CFC.sqrt tau)⁻¹

def X (tau G0 G1 E : Matrix H H ℂ) : ℝ :=
  rTr (sandwich tau E * G0) + rTr ((tau - sandwich tau E) * G1)

def Y (tau B0 B1 E : Matrix H H ℂ) : ℝ :=
  rTr (sandwich tau E * B0) + rTr ((tau - sandwich tau E) * B1)

def N (tau G0 G1 : Matrix H H ℂ) : Matrix H H ℂ := sandwich tau (G0-G1)
def M (tau B0 B1 : Matrix H H ℂ) : Matrix H H ℂ := sandwich tau (B0-B1)

theorem sqrt_hermitian (tau : Matrix H H ℂ) : (CFC.sqrt tau)ᴴ = CFC.sqrt tau :=
  (CFC.sqrt_nonneg tau).posSemidef.isHermitian.eq

theorem sqrt_square (tau : Matrix H H ℂ) (htau : 0 ≤ tau) :
    CFC.sqrt tau * CFC.sqrt tau = tau := CFC.sqrt_mul_sqrt_self tau htau

theorem sqrt_isUnit (tau : Matrix H H ℂ) (htau : tau.PosDef) : IsUnit (CFC.sqrt tau) :=
  (CFC.isUnit_sqrt_iff tau htau.posSemidef.nonneg).mpr htau.isUnit

theorem sqrt_mul_inv (tau : Matrix H H ℂ) (htau : tau.PosDef) :
    CFC.sqrt tau * (CFC.sqrt tau)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit tau htau))

theorem sqrt_inv_mul (tau : Matrix H H ℂ) (htau : tau.PosDef) :
    (CFC.sqrt tau)⁻¹ * CFC.sqrt tau = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit tau htau))

theorem sandwich_nonneg (tau E : Matrix H H ℂ) (hE : 0 ≤ E) : 0 ≤ sandwich tau E := by
  have h := hE.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt tau)
  simpa only [sandwich, sqrt_hermitian] using h.nonneg

theorem sandwich_complement (tau E : Matrix H H ℂ) (htau : 0 ≤ tau) :
    sandwich tau (1-E) = tau - sandwich tau E := by
  simp only [sandwich, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sqrt_square tau htau]

theorem sandwich_comparison (tau E : Matrix H H ℂ) (htau : 0 ≤ tau) (hE : Effect E) :
    0 ≤ sandwich tau E ∧ sandwich tau E ≤ tau := by
  refine ⟨sandwich_nonneg tau E hE.1, sub_nonneg.mp ?_⟩
  rw [← sandwich_complement tau E htau]
  exact sandwich_nonneg tau (1-E) (sub_nonneg.mpr hE.2)

theorem sandwich_pullback (tau C : Matrix H H ℂ) (htau : tau.PosDef) :
    sandwich tau (pullback tau C) = C := by
  simp only [sandwich,pullback,← Matrix.mul_assoc,sqrt_mul_inv tau htau,Matrix.one_mul]
  rw [Matrix.mul_assoc, sqrt_inv_mul tau htau, Matrix.mul_one]

theorem pullback_sandwich (tau E : Matrix H H ℂ) (htau : tau.PosDef) :
    pullback tau (sandwich tau E) = E := by
  simp only [sandwich,pullback,← Matrix.mul_assoc,sqrt_inv_mul tau htau,Matrix.one_mul]
  rw [Matrix.mul_assoc, sqrt_mul_inv tau htau, Matrix.mul_one]

theorem pullback_effect (tau C : Matrix H H ℂ) (htau : tau.PosDef)
    (hC : 0 ≤ C) (hCt : C ≤ tau) : Effect (pullback tau C) := by
  have hRi : ((CFC.sqrt tau)⁻¹)ᴴ = (CFC.sqrt tau)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, sqrt_hermitian]
  have h0 := hC.posSemidef.mul_mul_conjTranspose_same ((CFC.sqrt tau)⁻¹)
  have h1 := (sub_nonneg.mpr hCt).posSemidef.mul_mul_conjTranspose_same ((CFC.sqrt tau)⁻¹)
  refine ⟨by simpa only [pullback,hRi] using h0.nonneg, sub_nonneg.mp ?_⟩
  have heq : (CFC.sqrt tau)⁻¹ * tau * (CFC.sqrt tau)⁻¹ = 1 := by
    nth_rw 2 [← sqrt_square tau htau.posSemidef.nonneg]
    simp only [← Matrix.mul_assoc,sqrt_inv_mul tau htau,Matrix.one_mul,sqrt_mul_inv tau htau]
  simpa only [hRi,Matrix.mul_sub,Matrix.sub_mul,heq,pullback] using h1.nonneg

/-- Every PSD comparison below a faithful helper has a unique actual effect. -/
theorem existsUnique_effect_iff (tau C : Matrix H H ℂ) (htau : tau.PosDef) :
    (∃! E, Effect E ∧ sandwich tau E=C) ↔ (0 ≤ C ∧ C ≤ tau) := by
  constructor
  · rintro ⟨E,⟨hE,rfl⟩,_⟩
    exact sandwich_comparison tau E htau.posSemidef.nonneg hE
  · rintro ⟨hC,hCt⟩
    refine ⟨pullback tau C,⟨pullback_effect tau C htau hC hCt,sandwich_pullback tau C htau⟩,?_⟩
    intro E hE
    rw [← hE.2,pullback_sandwich tau E htau]

/-- Exact cyclic trace coordinate, requiring no commutation between E and tau. -/
theorem trace_sandwich (tau E A : Matrix H H ℂ) :
    rTr (sandwich tau E * A) = rTr (E * sandwich tau A) := by
  unfold sandwich
  calc
    _ = rTr (CFC.sqrt tau * (E * CFC.sqrt tau * A)) := by simp only [Matrix.mul_assoc]
    _ = rTr ((E * CFC.sqrt tau * A) * CFC.sqrt tau) := rTr_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem X_coordinates (tau G0 G1 E : Matrix H H ℂ) :
    X tau G0 G1 E = rTr (tau*G1) + rTr (E * N tau G0 G1) := by
  unfold X N
  rw [Matrix.sub_mul,rTr_sub,← trace_sandwich]
  simp only [sandwich,Matrix.mul_sub,Matrix.sub_mul,rTr_sub]
  ring

theorem Y_coordinates (tau B0 B1 E : Matrix H H ℂ) :
    Y tau B0 B1 E = rTr (tau*B1) + rTr (E * M tau B0 B1) := by
  exact X_coordinates tau B0 B1 E

/-- Equation XY in the literal native-output variables. -/
theorem native_output_coordinates (tau E : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0≤c) (hc1 : c<1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    physicalRateOutput (sandwich tau E) (tau-sandwich tau E) c beta F0 F1 g0 g1 =
      rTr (tau * C149.GeneralRateOperators.B1 c beta F0 F1 g0 g1) +
        rTr (E * M tau (C149.GeneralRateOperators.B0 c beta F0 F1 g0 g1)
          (C149.GeneralRateOperators.B1 c beta F0 F1 g0 g1)) := by
  rw [C149.GeneralRateOperators.physicalRateOutput_eq_trace_B _ _ c beta hc hc1]
  exact Y_coordinates tau _ _ E

#print axioms existsUnique_effect_iff
#print axioms X_coordinates
#print axioms Y_coordinates
#print axioms native_output_coordinates
end C149.ComparisonEffects
