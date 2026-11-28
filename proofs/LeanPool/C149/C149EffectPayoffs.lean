module

public import LeanPool.C149.C149EffectAttainment

@[expose] public section


/-! The compact convex planar payoff set of the literal fixed-generator
comparison problem, with its physical zero point and input domination. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem effect_mix (E F : Matrix H H ℂ) (a b : ℝ)
    (hE : Effect E) (hF : Effect F) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    Effect (a • E+b • F) := by
  refine ⟨add_nonneg (smul_nonneg ha hE.1) (smul_nonneg hb hF.1),?_⟩
  have h := add_le_add (smul_le_smul_of_nonneg_left hE.2 ha)
    (smul_le_smul_of_nonneg_left hF.2 hb)
  simpa only [←add_smul,hab,one_smul] using h

theorem X_mix (tau G0 G1 E F : Matrix H H ℂ) (a b : ℝ) (hab : a+b=1) :
    X tau G0 G1 (a • E+b • F)=a*X tau G0 G1 E+b*X tau G0 G1 F := by
  simp only [X_coordinates,Matrix.add_mul,Matrix.smul_mul,rTr_add,rTr_smul]
  nlinarith [congrArg (fun t : ℝ => t*rTr (tau*G1)) hab]

theorem Y_mix (tau B0 B1 E F : Matrix H H ℂ) (a b : ℝ) (hab : a+b=1) :
    Y tau B0 B1 (a • E+b • F)=a*Y tau B0 B1 E+b*Y tau B0 B1 F :=
  X_mix tau B0 B1 E F a b hab

def payoffs (tau G0 G1 B0 B1 : Matrix H H ℂ) : Set (ℝ×ℝ) :=
  (fun E => (X tau G0 G1 E,Y tau B0 B1 E)) '' {E | Effect E}

theorem payoffs_isCompact (tau G0 G1 B0 B1 : Matrix H H ℂ) :
    IsCompact (payoffs tau G0 G1 B0 B1) :=
  effect_isCompact.image ((continuous_X tau G0 G1).prodMk (continuous_Y tau B0 B1))

theorem payoffs_convex (tau G0 G1 B0 B1 : Matrix H H ℂ) :
    Convex ℝ (payoffs tau G0 G1 B0 B1) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨E,hE,rfl⟩ := hp
  obtain ⟨F,hF,rfl⟩ := hq
  refine ⟨a • E+b • F,effect_mix E F a b hE hF ha hb hab,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.fst_smul,Prod.snd_add,Prod.snd_smul,smul_eq_mul]
  · exact X_mix tau G0 G1 E F a b hab
  · exact Y_mix tau B0 B1 E F a b hab

theorem zero_mem_payoffs (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0≤tau) (hG0 : 0≤G0) (hG1 : 0≤G1) (hcomp : G0*tau*G1=0)
    (hB0 : 0≤B0) (hB1 : 0≤B1) (hBG0 : B0≤G0) (hBG1 : B1≤G1) :
    (0,0) ∈ payoffs tau G0 G1 B0 B1 := by
  obtain ⟨E,hE,hX,hY⟩ := exists_zeroCost_zeroValue_effect tau G0 G1 B0 B1
    htau hG0 hG1 hcomp hB0 hB1 hBG0 hBG1
  exact ⟨E,hE,Prod.ext hX hY⟩

theorem payoffs_bounds (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0≤tau) (hB0 : 0≤B0) (hB1 : 0≤B1) (hBG0 : B0≤G0) (hBG1 : B1≤G1) :
    ∀ p ∈ payoffs tau G0 G1 B0 B1, 0≤p.2 ∧ p.2≤p.1 := by
  rintro p ⟨E,hE,rfl⟩
  exact objective_bounds tau G0 G1 B0 B1 E htau hE hB0 hB1 hBG0 hBG1

#print axioms effect_mix
#print axioms X_mix
#print axioms payoffs_isCompact
#print axioms payoffs_convex
#print axioms zero_mem_payoffs
#print axioms payoffs_bounds
end C149.ComparisonEffects
