module

public import LeanPool.C149.C149.KrausCommonSupport
public import LeanPool.C149.C149.KrausSchurTransport

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
namespace C149.FiniteKraus
variable {k d e a b : Type*} [Fintype k] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma blockLift_coordinates (V : Matrix e d ℂ) :
    (blockLift (a := a) (b := b) V).submatrix (Equiv.sumProdDistrib a b e)
      (Equiv.sumProdDistrib a b d) = lift (a ⊕ b) V := by
  ext ⟨i|i,r⟩ ⟨j|j,s⟩ <;>
    simp [blockLift, lift, Matrix.submatrix, Matrix.one_apply, kronecker_apply]

/-- Literal sum-of-helper-blocks output is the usual helper amplification in packed coordinates. -/
lemma block_channel_coordinates (V : k → Matrix e d ℂ)
    (X : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    (channel (fun j => blockLift (a := a) (b := b) (V j)) X).submatrix
        (Equiv.sumProdDistrib a b e) (Equiv.sumProdDistrib a b e) =
      rectangular V (X.submatrix (Equiv.sumProdDistrib a b d) (Equiv.sumProdDistrib a b d)) := by
  have hterm (j : k) :
      (blockLift (a := a) (b := b) (V j) * X * (blockLift (a := a) (b := b) (V j))ᴴ).submatrix
          (Equiv.sumProdDistrib a b e) (Equiv.sumProdDistrib a b e) =
        lift (a ⊕ b) (V j) *
          X.submatrix (Equiv.sumProdDistrib a b d) (Equiv.sumProdDistrib a b d) *
            (lift (a ⊕ b) (V j))ᴴ := by
    rw [submatrix_mul _ _ _ _ _ (Equiv.sumProdDistrib a b d).bijective,
      submatrix_mul _ _ _ _ _ (Equiv.sumProdDistrib a b d).bijective,
      ← conjTranspose_submatrix, blockLift_coordinates]
  ext i j
  simp only [channel, rectangular, Matrix.sum_apply, submatrix_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (fun Y => Y i j) (hterm l)

def restrictBlockOutput (V : k → Matrix e d ℂ)
    (X : Matrix ((a × e) ⊕ (b × e)) ((a × e) ⊕ (b × e)) ℂ) :=
  restrictOutput V (X.submatrix (Equiv.sumProdDistrib a b e) (Equiv.sumProdDistrib a b e))

/-- The arbitrary common graph noise is faithful on helper tensor supp N(I), after the actual map. -/
theorem block_output_noise_posDef (V : k → Matrix e d ℂ) {m : ℝ} (hm : 0 < m)
    {Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ}
    (hΩ : (Ω - m • 1).PosSemidef) :
    (restrictBlockOutput V (channel (fun j => blockLift (a := a) (b := b) (V j)) Ω)).PosDef := by
  unfold restrictBlockOutput
  rw [block_channel_coordinates]
  apply output_noise_restricted_posDef V hm
  have hp := hΩ.submatrix (Equiv.sumProdDistrib a b d)
  simpa only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply,
    submatrix_one_equiv] using hp

theorem block_output_noise_trace (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    (Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    trace (restrictBlockOutput V
      (channel (fun j => blockLift (a := a) (b := b) (V j)) Ω)) = trace Ω := by
  unfold restrictBlockOutput
  rw [block_channel_coordinates, restrictOutput_channel_trace V hTP]
  exact Equiv.sum_comp (Equiv.sumProdDistrib a b d) (fun i => Ω i i)

/-- Both regularized graph outputs are faithful on their common actual output support. -/
theorem regularized_graph_outputs_posDef (V : k → Matrix e d ℂ)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) (h : ℝ) {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    {Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ}
    (hΩ : (Ω - m • 1).PosSemidef) :
    (restrictBlockOutput V (channel (fun j => blockLift (a := a) (b := b) (V j))
      (SchurGraph.S F A h + ε • Ω))).PosDef ∧
    (restrictBlockOutput V (channel (fun j => blockLift (a := a) (b := b) (V j))
      (SchurGraph.R F A h + ε • Ω))).PosDef := by
  have hn := (block_output_noise_posDef V hm hΩ).smul hε
  have hs := (channel_posSemidef (fun j => blockLift (a := a) (b := b) (V j))
    (SchurGraph.S_posSemidef hF A h)).submatrix (Equiv.sumProdDistrib a b e)
  have hr := (channel_posSemidef (fun j => blockLift (a := a) (b := b) (V j))
    (SchurGraph.R_posSemidef hF A h)).submatrix (Equiv.sumProdDistrib a b e)
  have hs' := hs.conjTranspose_mul_mul_same (lift (a ⊕ b) (supportEmbedding V))
  have hr' := hr.conjTranspose_mul_mul_same (lift (a ⊕ b) (supportEmbedding V))
  have hps := hn.posSemidef_add hs'
  have hpr := hn.posSemidef_add hr'
  constructor
  · simpa [channel_add, channel_smul, restrictBlockOutput, restrictOutput,
      submatrix_add, submatrix_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hps
  · simpa [channel_add, channel_smul, restrictBlockOutput, restrictOutput,
      submatrix_add, submatrix_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hpr

/-- The source allows any one fixed faithful noise matrix, without a commuting assumption. -/
theorem faithful_regularized_graph_outputs (V : k → Matrix e d ℂ) [Nonempty a] [Nonempty d]
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) (h : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ} (hΩ : Ω.PosDef) :
    (restrictBlockOutput V (channel (fun j => blockLift (a := a) (b := b) (V j))
      (SchurGraph.S F A h + ε • Ω))).PosDef ∧
    (restrictBlockOutput V (channel (fun j => blockLift (a := a) (b := b) (V j))
      (SchurGraph.R F A h + ε • Ω))).PosDef := by
  obtain ⟨m,hm,hbound⟩ := posDef_noise_minorant hΩ
  exact regularized_graph_outputs_posDef V hF A h hε hm hbound

#print axioms block_channel_coordinates
#print axioms block_output_noise_posDef
#print axioms block_output_noise_trace
#print axioms regularized_graph_outputs_posDef
#print axioms faithful_regularized_graph_outputs
end C149.FiniteKraus
