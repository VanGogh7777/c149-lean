module

public import LeanPool.C149.C149.ProjectionPlaneCoupling

@[expose] public section


/-! Actual normalized low-family extension. The full basis retains the original
index, including zero-weight columns; no eigenvalue simplicity is assumed. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate

namespace C149.ProjectionPlaneBasis

variable {n : Type*} [Fintype n] [DecidableEq n]

def columnVector (K : Matrix n n ℂ) (i : n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun k => K k i)

theorem column_inner (K : Matrix n n ℂ) (i j : n) :
    inner ℂ (columnVector K i) (columnVector K j) = (Kᴴ * K) i j := by
  simp only [columnVector, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.star_apply]
  ring

def normalizedColumn (K : Matrix n n ℂ) (r : n → ℝ) (i : n) :
    EuclideanSpace ℂ n := (r i : ℂ)⁻¹ • columnVector K i

theorem normalized_columns_orthonormal (K : Matrix n n ℂ) (r : n → ℝ)
    (hGram : Kᴴ * K = diagonal (fun i => (r i : ℂ)^2)) :
    Orthonormal ℂ (({i | r i ≠ 0} : Set n).domRestrict (normalizedColumn K r)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [Set.domRestrict_apply, normalizedColumn, inner_smul_left,
    inner_smul_right, column_inner, hGram, Matrix.diagonal_apply]
  have hi : (r i : ℂ) ≠ 0 := by exact_mod_cast i.property
  have hj : (r j : ℂ) ≠ 0 := by exact_mod_cast j.property
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
    field_simp
  · have hij' : (i : n) ≠ (j : n) := fun h => hij (Subtype.ext h)
    simp [hij, hij']

/-- The actual normalized nonzero low columns extend on the original index.
The equality is a full matrix equality, including the endpoint zero columns. -/
theorem exists_unitary_mul_diagonal (K : Matrix n n ℂ) (r : n → ℝ)
    (hGram : Kᴴ * K = diagonal (fun i => (r i : ℂ)^2)) :
    ∃ V : Matrix.unitaryGroup n ℂ,
      K = (V : Matrix n n ℂ) * diagonal (fun i => (r i : ℂ)) := by
  classical
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℂ n) (ι := n)
    (by simp only [finrank_euclideanSpace])
    (normalized_columns_orthonormal K r hGram)
  let V : Matrix.unitaryGroup n ℂ :=
    ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨V, ?_⟩
  ext k i
  rw [Matrix.mul_diagonal]
  change K k i = b i k * (r i : ℂ)
  by_cases hi : r i = 0
  · have hz := C149.ProjectionPlaneCoupling.singleton_column_zero K
        (fun j => (r j : ℂ)^2) hGram i (by simp [hi])
    have hki := congrFun hz k
    simpa [Matrix.mulVec_single_one, Matrix.col, hi] using hki
  · have hbi := congrArg (fun x : EuclideanSpace ℂ n => x k) (hb i hi)
    have hri : (r i : ℂ) ≠ 0 := by exact_mod_cast hi
    simp only [normalizedColumn, columnVector, PiLp.smul_apply, PiLp.toLp_apply,
      smul_eq_mul] at hbi
    rw [hbi]
    field_simp

/-- Conjugation by the derived low basis turns the actual cross Gram into the
literal real diagonal, with no positive-weight or endpoint exclusion. -/
theorem exists_unitary_cross (K : Matrix n n ℂ) (r : n → ℝ)
    (hGram : Kᴴ * K = diagonal (fun i => (r i : ℂ)^2)) :
    ∃ V : Matrix.unitaryGroup n ℂ,
      (V : Matrix n n ℂ)ᴴ * K = diagonal (fun i => (r i : ℂ)) := by
  obtain ⟨V, hV⟩ := exists_unitary_mul_diagonal K r hGram
  refine ⟨V, ?_⟩
  rw [hV, ← Matrix.mul_assoc]
  simp only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, one_mul]

#print axioms column_inner
#print axioms normalized_columns_orthonormal
#print axioms exists_unitary_mul_diagonal
#print axioms exists_unitary_cross

end C149.ProjectionPlaneBasis
