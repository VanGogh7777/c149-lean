module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


/-!
Exact normal-form interface. This file defines the target structure and Prop;
the existence proof is in `C149.ProjectionPlaneNormalForm`.
-/
set_option autoImplicit false
noncomputable section
open Matrix

namespace C149.ProjectionPlaneInterface

/-- Exactly N high/low planes for an actual projection on C^N+C^N.
All fields here are desired constructed outputs, not source assumptions. -/
structure PairedNormalForm {N : ℕ}
    (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) where
  high : Matrix.unitaryGroup (Fin N) ℂ
  low : Matrix.unitaryGroup (Fin N) ℂ
  h : Fin N → ℝ
  l : Fin N → ℝ
  r : Fin N → ℝ
  high_mem : ∀ i, 0 ≤ h i ∧ h i ≤ 1
  low_mem : ∀ i, 0 ≤ l i ∧ l i ≤ 1
  coupling_nonneg : ∀ i, 0 ≤ r i
  coupling_square : ∀ i, (r i)^2 = h i * (1 - h i)
  paired_or_singleton : ∀ i,
    (0 < h i ∧ h i < 1 ∧ l i = 1 - h i) ∨
      (r i = 0 ∧ (h i = 0 ∨ h i = 1) ∧ (l i = 0 ∨ l i = 1))
  conjugation :
    let U : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
      fromBlocks (high : Matrix (Fin N) (Fin N) ℂ) 0 0
        (low : Matrix (Fin N) (Fin N) ℂ)
    Uᴴ * P * U =
      fromBlocks (diagonal (fun i => (h i : ℂ))) (diagonal (fun i => (r i : ℂ)))
        (diagonal (fun i => (r i : ℂ))) (diagonal (fun i => (l i : ℂ)))

/-- The exact decomposition goal. Defining this Prop does not assert that it
holds; `C149.ProjectionPlaneNormalForm` proves it. -/
def ActualTwoProjectionDecompositionClaim : Prop :=
  ∀ (N : ℕ) (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ),
    P.IsHermitian → P * P = P → Nonempty (PairedNormalForm P)

end C149.ProjectionPlaneInterface

#print axioms C149.ProjectionPlaneInterface.ActualTwoProjectionDecompositionClaim
