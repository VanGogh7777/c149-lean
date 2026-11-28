module

public import LeanPool.C149.C003B.Channel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C003B.TensorVector
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def embed (x : ι → ℂ) : Matrix (ι × κ) κ ℂ :=
  fun p b => x p.1 * (if p.2 = b then 1 else 0)

lemma embed_mulVec (x : ι → ℂ) (v : κ → ℂ) :
    embed x *ᵥ v = fun p => x p.1 * v p.2 := by
  ext ⟨i,a⟩
  simp [embed, Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]

lemma embed_gram (x : ι → ℂ) :
    (embed (κ := κ) x)ᴴ * embed (κ := κ) x = (star x ⬝ᵥ x) • (1 : Matrix κ κ ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    embed, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, dotProduct]
  by_cases hab : a=b
  · subst b
    simp [map_mul, ← Finset.sum_mul]
  · simp [map_mul, hab, eq_comm]

lemma embed_isometry (x : ι → ℂ) (hx : star x ⬝ᵥ x=1) :
    (embed (κ := κ) x)ᴴ * embed (κ := κ) x = (1 : Matrix κ κ ℂ) := by rw [embed_gram, hx, one_smul]

lemma mul_embed_apply (x : ι → ℂ) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (i : ι) (a b : κ) : (H * embed (κ := κ) x) (i,a) b = ∑ j, H (i,a) (j,b) * x j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, embed, mul_ite, mul_assoc]

lemma embed_star_mul_apply (x : ι → ℂ) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (j : ι) (a b : κ) : ((embed (κ := κ) x)ᴴ * H) a (j,b) = ∑ i, star (x i) * H (i,a) (j,b) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, embed,
    mul_ite, ite_mul, mul_assoc, apply_ite]

/-- The partial trace is exactly the system trace of tensor-vector compression. -/
lemma compression_trace (x : ι → ℂ) (H : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix.trace ((embed (κ := κ) x)ᴴ * H * embed (κ := κ) x) = star x ⬝ᵥ (partialTrace H *ᵥ x) := by
  have hdiag (a : κ) : ((embed (κ := κ) x)ᴴ * H * embed (κ := κ) x) a a =
      ∑ j, ∑ i, star (x i) * H (i,a) (j,a) * x j := by
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type]
    simp_rw [embed_star_mul_apply]
    simp [embed, mul_ite, Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag, hdiag, dotProduct, Matrix.mulVec,
    partialTrace, Pi.star_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma euclidean_unit_dot (x : EuclideanSpace ℂ ι) (hx : ‖x‖=1) :
    star (fun i => x i) ⬝ᵥ (fun i => x i) = 1 := by
  rw [dotProduct_comm]
  change (WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp x)) = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct x x, inner_self_eq_norm_sq_to_K, hx]
  norm_num

#print axioms embed_gram
#print axioms embed_isometry
#print axioms compression_trace
#print axioms euclidean_unit_dot
end C003B.TensorVector

namespace C003B.TensorVector
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exact Euclidean norm transport for the literal helper/system tensor vector. -/
theorem tensor_norm_sq (x : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    ‖WithLp.toLp 2 (fun p : ι × κ => x p.1 * v p.2)‖^2 = ‖x‖^2 * ‖v‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- A unit helper vector gives an actual Euclidean isometry J_x. -/
theorem embed_euclidean_isometry (x : EuclideanSpace ℂ ι) (hx : ‖x‖=1)
    (v : EuclideanSpace ℂ κ) :
    ‖WithLp.toLp 2 ((embed (κ := κ) (fun i => x i)) *ᵥ (fun a => v a))‖ = ‖v‖ := by
  rw [embed_mulVec]
  have h := tensor_norm_sq x v
  rw [hx, one_pow, one_mul] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

#print axioms tensor_norm_sq
#print axioms embed_euclidean_isometry
end C003B.TensorVector
