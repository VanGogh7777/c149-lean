module

public import LeanPool.C149.C149.LocalCandidate

@[expose] public section


/-! Generic finite matrix idempotent inverse formula. -/
set_option autoImplicit false
noncomputable section
open Matrix

namespace C149.DRE43LocalIdempotentInverse

variable {k : Type*} [Fintype k] [DecidableEq k]

theorem inverse_one_sub_smul_idempotent (T : Matrix k k ℂ)
    (hT : T*T=T) (s : ℂ) (hs : 1-s ≠ 0) :
    (1-s • T)⁻¹-1 = (s/(1-s)) • T := by
  have hcoef : s/(1-s)-s-s*(s/(1-s))=0 := by
    field_simp
    ring
  have hmul : (1-s • T)*(1+(s/(1-s)) • T)=1 := by
    calc
      (1-s • T)*(1+(s/(1-s)) • T) =
          1+(s/(1-s)-s-s*(s/(1-s))) • T := by
        simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, hT]
        module
      _ = 1 := by rw [hcoef]; simp
  rw [Matrix.inv_eq_right_inv hmul]
  module

#print axioms inverse_one_sub_smul_idempotent
end C149.DRE43LocalIdempotentInverse
