module

public import LeanPool.C149.C149.ActualPlaneProjectors

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
namespace C149.ActualPlaneRangeRank
open C149.HelperPlaneWhitening
variable {k I : Type*} [Fintype k] [DecidableEq k] [Fintype I] [DecidableEq I]
theorem rank_eq_finrank_matRange (A : Matrix k I ℂ) :
    A.rank = Module.finrank ℂ (matRange A) := by
  rw [matRange, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact A.rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun k ℂ).toBasis (EuclideanSpace.basisFun I ℂ).toBasis

theorem rank_eq_of_matRange {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix k I ℂ) (B : Matrix k J ℂ) (h : matRange A=matRange B) :
    A.rank=B.rank := by
  rw [rank_eq_finrank_matRange A, rank_eq_finrank_matRange B, h]

/-- Left multiplication preserves equality of column ranges, including for a
rectangular left factor. -/
theorem matRange_left_mul_eq_of_range_eq {l a b : Type*}
    [Fintype l] [DecidableEq l]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : Matrix l k ℂ) (A : Matrix k a ℂ) (B : Matrix k b ℂ)
    (h : matRange A=matRange B) : matRange (E*A)=matRange (E*B) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨z,hz⟩ := (show A.toEuclideanLin y ∈ matRange B from
      h ▸ LinearMap.mem_range_self A.toEuclideanLin y)
    refine ⟨z, ?_⟩
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hz]
  · intro x hx
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨z,hz⟩ := (show B.toEuclideanLin y ∈ matRange A from
      h.symm ▸ LinearMap.mem_range_self B.toEuclideanLin y)
    refine ⟨z, ?_⟩
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hz]
#print axioms matRange_left_mul_eq_of_range_eq

theorem matRange_left_mul_eq {J : Type*} [Fintype J] [DecidableEq J]
    (E : Matrix k k ℂ) (A : Matrix k I ℂ) (B : Matrix k J ℂ)
    (h : matRange A=matRange B) : matRange (E*A)=matRange (E*B) :=
  matRange_left_mul_eq_of_range_eq E A B h

#print axioms rank_eq_finrank_matRange
#print axioms rank_eq_of_matRange
#print axioms matRange_left_mul_eq
end C149.ActualPlaneRangeRank
