module

public import LeanPool.C149.C149.SchurGraph

@[expose] public section


set_option autoImplicit false
noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
namespace C149.SchurGraph
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Explicit spectral projection onto the kernel of a Hermitian matrix. -/
def K {F : Matrix m m ℂ} (hF : F.IsHermitian) : Matrix m m ℂ :=
  conjStarAlgAut ℂ _ hF.eigenvectorUnitary
    (diagonal fun i => if hF.eigenvalues i = 0 then 1 else 0)

/-- The spectral Moore inverse, total at zero eigenvalues. -/
def pinv {F : Matrix m m ℂ} (hF : F.IsHermitian) : Matrix m m ℂ :=
  conjStarAlgAut ℂ _ hF.eigenvectorUnitary
    (diagonal fun i => (hF.eigenvalues i : ℂ)⁻¹)

lemma K_posSemidef {F : Matrix m m ℂ} (hF : F.IsHermitian) : (K hF).PosSemidef := by
  have hd : (diagonal fun i => if hF.eigenvalues i = 0 then (1:ℂ) else 0).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ if hF.eigenvalues i = 0 then 1 else 0
    split_ifs <;> simp
  simpa only [K, conjStarAlgAut_apply, star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hF.eigenvectorUnitary : Matrix m m ℂ)

lemma K_hermitian {F : Matrix m m ℂ} (hF : F.IsHermitian) : (K hF)ᴴ = K hF :=
  (K_posSemidef hF).isHermitian.eq

lemma K_idempotent {F : Matrix m m ℂ} (hF : F.IsHermitian) : K hF * K hF = K hF := by
  unfold K
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  split_ifs <;> simp

lemma F_mul_K {F : Matrix m m ℂ} (hF : F.IsHermitian) : F * K hF = 0 := by
  conv_lhs => arg 1; rw [hF.spectral_theorem]
  unfold K
  rw [← map_mul, diagonal_mul_diagonal]
  have hd : (diagonal fun i => (RCLike.ofReal (hF.eigenvalues i) : ℂ) *
      (if hF.eigenvalues i = 0 then 1 else 0)) = (0 : Matrix m m ℂ) := by
    ext i j
    by_cases hi : hF.eigenvalues i = 0 <;> simp [diagonal, hi]
  simp only [Function.comp_apply]
  rw [hd, map_zero]

lemma K_mul_F {F : Matrix m m ℂ} (hF : F.IsHermitian) : K hF * F = 0 := by
  have he := congrArg Matrix.conjTranspose (F_mul_K hF)
  simpa only [conjTranspose_mul, K_hermitian, hF.eq, conjTranspose_zero] using he

lemma pinv_mul_F {F : Matrix m m ℂ} (hF : F.IsHermitian) : pinv hF * F = 1 - K hF := by
  conv_lhs => arg 2; rw [hF.spectral_theorem]
  unfold pinv K
  rw [← map_mul, ← map_one (conjStarAlgAut ℂ _ hF.eigenvectorUnitary), ← map_sub,
    diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
  congr 2
  funext i
  by_cases hi : hF.eigenvalues i = 0
  · simp [hi]
  · simp [hi, Function.comp_def, Complex.ofReal_ne_zero.mpr hi]

lemma K_fixes_kernel {F : Matrix m m ℂ} (hF : F.IsHermitian) (x : m → ℂ)
    (hx : F *ᵥ x = 0) : K hF *ᵥ x = x := by
  have he : (1 - K hF) *ᵥ x = 0 := by
    rw [← pinv_mul_F, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at he
  exact (sub_eq_zero.mp he).symm

lemma pinv_hermitian {F : Matrix m m ℂ} (hF : F.IsHermitian) : (pinv hF)ᴴ = pinv hF := by
  change star (pinv hF) = pinv hF
  unfold pinv
  rw [← map_star]
  congr 1
  simp [star_eq_conjTranspose, diagonal_conjTranspose]

lemma F_mul_pinv {F : Matrix m m ℂ} (hF : F.IsHermitian) : F * pinv hF = 1 - K hF := by
  have he := congrArg Matrix.conjTranspose (pinv_mul_F hF)
  simpa only [conjTranspose_mul, pinv_hermitian, hF.eq, conjTranspose_sub,
    conjTranspose_one, K_hermitian] using he

lemma K_mul_pinv {F : Matrix m m ℂ} (hF : F.IsHermitian) : K hF * pinv hF = 0 := by
  unfold K pinv
  rw [← map_mul, diagonal_mul_diagonal]
  have hd : (diagonal fun i => (if hF.eigenvalues i = 0 then (1:ℂ) else 0) *
      (hF.eigenvalues i : ℂ)⁻¹) = (0 : Matrix m m ℂ) := by
    ext i j
    by_cases hi : hF.eigenvalues i = 0 <;> simp [diagonal, hi]
  rw [hd, map_zero]

lemma F_pinv_F {F : Matrix m m ℂ} (hF : F.IsHermitian) : F * pinv hF * F = F := by
  rw [F_mul_pinv, Matrix.sub_mul, Matrix.one_mul, K_mul_F, sub_zero]

lemma pinv_F_pinv {F : Matrix m m ℂ} (hF : F.IsHermitian) :
    pinv hF * F * pinv hF = pinv hF := by
  rw [pinv_mul_F, Matrix.sub_mul, Matrix.one_mul, K_mul_pinv, sub_zero]

lemma supported_iff_factor {F : Matrix m m ℂ} (hF : F.IsHermitian) (A : Matrix m n ℂ) :
    K hF * A = 0 ↔ ∃ B : Matrix m n ℂ, F * B = A := by
  constructor
  · intro hA
    refine ⟨pinv hF * A, ?_⟩
    rw [← Matrix.mul_assoc, F_mul_pinv, Matrix.sub_mul, Matrix.one_mul, hA, sub_zero]
  · rintro ⟨B, rfl⟩
    rw [← Matrix.mul_assoc, K_mul_F, Matrix.zero_mul]

lemma pinv_slope_supported {F : Matrix m m ℂ} (hF : F.IsHermitian) (T : Matrix m n ℂ) :
    K hF * (pinv hF * T) = 0 := by
  rw [← Matrix.mul_assoc, K_mul_pinv, Matrix.zero_mul]

lemma pinv_slope_recovers {F : Matrix m m ℂ} (hF : F.IsHermitian) (T : Matrix m n ℂ)
    (hT : K hF * T = 0) : F * (pinv hF * T) = T := by
  rw [← Matrix.mul_assoc, F_mul_pinv, Matrix.sub_mul, Matrix.one_mul, hT, sub_zero]

lemma pinv_schur_completion {F : Matrix m m ℂ} (hF : F.IsHermitian) (T : Matrix m n ℂ)
    (hT : K hF * T = 0) : C F (pinv hF * T) = Tᴴ * pinv hF * T := by
  rw [C, Matrix.mul_assoc, pinv_slope_recovers hF T hT, conjTranspose_mul,
    pinv_hermitian]

#print axioms pinv_hermitian
#print axioms F_mul_pinv
#print axioms K_mul_pinv
#print axioms F_pinv_F
#print axioms pinv_F_pinv
#print axioms supported_iff_factor
#print axioms pinv_slope_supported
#print axioms pinv_slope_recovers
#print axioms pinv_schur_completion

/-- The upper kernel directions in the graph space. -/
def E {F : Matrix m m ℂ} (hF : F.IsHermitian) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks (K hF) 0 0 0

def supportedQ {F : Matrix m m ℂ} (hF : F.IsHermitian) (A : Matrix m n ℂ) (h : ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℂ := E (n := n) hF + Q A h

lemma E_hermitian {F : Matrix m m ℂ} (hF : F.IsHermitian) :
    (E (n := n) hF)ᴴ = E (n := n) hF := by
  simp [E, fromBlocks_conjTranspose, K_hermitian]

lemma E_idempotent {F : Matrix m m ℂ} (hF : F.IsHermitian) :
    E (n := n) hF * E (n := n) hF = E (n := n) hF := by
  simp [E, fromBlocks_multiply, K_idempotent]

lemma E_mul_N {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) : E (n := n) hF * N A h = 0 := by
  simp [E, N, fromBlocks_mul_fromRows, Matrix.mul_smul, hA]

lemma E_mul_Q {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) : E (n := n) hF * Q A h = 0 := by
  rw [Q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E_mul_N hF A h hA]
  simp

lemma Q_mul_E {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) : Q A h * E (n := n) hF = 0 := by
  have he := congrArg Matrix.conjTranspose (E_mul_Q hF A h hA)
  simpa only [conjTranspose_mul, Q_hermitian, E_hermitian, conjTranspose_zero] using he

lemma E_posSemidef {F : Matrix m m ℂ} (hF : F.IsHermitian) :
    (E (n := n) hF).PosSemidef := by
  simpa [R, E, C] using R_posSemidef (K_posSemidef hF) (0 : Matrix m n ℂ) 0

lemma R_mul_E {F : Matrix m m ℂ} (hF : F.IsHermitian) (A : Matrix m n ℂ) (h : ℝ) :
    R F A h * E (n := n) hF = 0 := by
  simp [R, E, fromBlocks_multiply, F_mul_K]

lemma S_mul_E {F : Matrix m m ℂ} (hF : F.IsHermitian) (A : Matrix m n ℂ) (h : ℝ) :
    S F A h * E (n := n) hF = 0 := by
  simp [S, E, fromBlocks_multiply, Matrix.mul_assoc, F_mul_K, Matrix.smul_mul]

lemma supportedQ_posSemidef {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) : (supportedQ hF A h).PosSemidef :=
  (E_posSemidef hF).add (Q_posSemidef A h)

lemma supportedQ_idempotent {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) :
    supportedQ hF A h * supportedQ hF A h = supportedQ hF A h := by
  simp [supportedQ, Matrix.add_mul, Matrix.mul_add, E_idempotent, Q_idempotent,
    E_mul_Q hF A h hA, Q_mul_E hF A h hA]

lemma S_mul_supportedQ {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) : S F A h * supportedQ hF A h = 0 := by
  simp [supportedQ, Matrix.mul_add, S_mul_E, S_mul_Q]

lemma supported_exact_leakage {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) :
    trace (R F A h * supportedQ hF A h) = (2*h^2) • trace (C F A * M A h) := by
  simp [supportedQ, Matrix.mul_add, R_mul_E, exact_leakage]

lemma S_kernel_iff_supported {F : Matrix m m ℂ}
    (A : Matrix m n ℂ) (h : ℝ) (x : m ⊕ n → ℂ) :
    S F A h *ᵥ x = 0 ↔ F *ᵥ ((G A h)ᴴ *ᵥ x) = 0 := by
  rw [graph_factorization, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx
    apply G_mulVec_injective A h
    simpa using hx
  · intro hx
    simp [hx]

lemma supported_representation {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0)
    (x : m ⊕ n → ℂ) (hx : S F A h *ᵥ x = 0) :
    E (n := n) hF *ᵥ x + N A h *ᵥ (x ∘ Sum.inr) = x := by
  have hk := K_fixes_kernel hF ((G A h)ᴴ *ᵥ x) ((S_kernel_iff_supported A h x).mp hx)
  have he : K hF *ᵥ (x ∘ Sum.inl) = x ∘ Sum.inl + h • (A *ᵥ (x ∘ Sum.inr)) := by
    simpa [G, conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA] using hk
  funext i
  cases i with
  | inl i =>
    have hi := congrFun he i
    simpa [E, N, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.add_apply,
      Function.comp_apply, smul_eq_mul, sub_eq_add_neg] using congrArg
        (fun z : ℂ => z - (h • (A *ᵥ (x ∘ Sum.inr))) i) hi
  | inr i => simp [E, N, Matrix.fromBlocks_mulVec]

lemma supportedQ_mul_E {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) :
    supportedQ hF A h * E (n := n) hF = E (n := n) hF := by
  simp [supportedQ, Matrix.add_mul, E_idempotent, Q_mul_E hF A h hA]

lemma supportedQ_mul_N {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) :
    supportedQ hF A h * N A h = N A h := by
  simp [supportedQ, Matrix.add_mul, E_mul_N hF A h hA, Q_mul_N]

lemma supportedQ_fixes_kernel {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0)
    (x : m ⊕ n → ℂ) (hx : S F A h *ᵥ x = 0) : supportedQ hF A h *ᵥ x = x := by
  have he := supported_representation hF A h hA x hx
  calc
    _ = supportedQ hF A h *ᵥ (E (n := n) hF *ᵥ x + N A h *ᵥ (x ∘ Sum.inr)) := by rw [he]
    _ = E (n := n) hF *ᵥ x + N A h *ᵥ (x ∘ Sum.inr) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        supportedQ_mul_E hF A h hA, supportedQ_mul_N hF A h hA]
    _ = x := he

/-- DRE21's full supported kernel projector, with an explicit spectral upper kernel.
`K hF * A = 0` says precisely that the graph slope has no component in ker F. -/
theorem supported_kernel_projection {F : Matrix m m ℂ} (hF : F.IsHermitian)
    (A : Matrix m n ℂ) (h : ℝ) (hA : K hF * A = 0) :
    (supportedQ hF A h)ᴴ = supportedQ hF A h ∧
    supportedQ hF A h * supportedQ hF A h = supportedQ hF A h ∧
    S F A h * supportedQ hF A h = 0 ∧
    ∀ x : m ⊕ n → ℂ, S F A h *ᵥ x = 0 ↔ supportedQ hF A h *ᵥ x = x := by
  refine ⟨(supportedQ_posSemidef hF A h).isHermitian.eq,
    supportedQ_idempotent hF A h hA, S_mul_supportedQ hF A h, ?_⟩
  intro x
  constructor
  · exact supportedQ_fixes_kernel hF A h hA x
  · intro hx
    rw [← hx, Matrix.mulVec_mulVec, S_mul_supportedQ]
    simp

#print axioms E_posSemidef
#print axioms R_mul_E
#print axioms S_mul_E
#print axioms supportedQ_posSemidef
#print axioms supportedQ_idempotent
#print axioms S_mul_supportedQ
#print axioms supported_exact_leakage
#print axioms S_kernel_iff_supported
#print axioms supported_representation
#print axioms supportedQ_mul_E
#print axioms supportedQ_mul_N
#print axioms supportedQ_fixes_kernel
#print axioms supported_kernel_projection

#print axioms K_hermitian
#print axioms K_posSemidef
#print axioms K_idempotent
#print axioms F_mul_K
#print axioms K_mul_F
#print axioms pinv_mul_F
#print axioms K_fixes_kernel
#print axioms E_hermitian
#print axioms E_idempotent
#print axioms E_mul_N
#print axioms E_mul_Q
#print axioms Q_mul_E
end C149.SchurGraph
