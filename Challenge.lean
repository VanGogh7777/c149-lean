module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-! C149 v0.5, Theorem 1. Physical profile, variational value and attainment. -/

set_option autoImplicit false
noncomputable section

section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C003B.BlockGap

variable {m : Type*} [Fintype m]
/-- Real trace of an actual complex matrix. -/
def rTr (A : Matrix m m ℂ) : ℝ := (Matrix.trace A).re

end C003B.BlockGap

namespace C149.PhysicalHS

variable {k : Type*} [Fintype k] [DecidableEq k]
abbrev Q (k : Type*) := k ⊕ k
/-- Faithful pinched reference, with arbitrary noncommuting helper blocks. -/
def reference (A B : Matrix k k ℂ) : Matrix (Q k) (Q k) ℂ := fromBlocks A 0 0 B
/-- Canonical pure-output pair: columns `(1,0)` and
`(v,sqrt(1-v²))`, tensored with the helper identity. -/
def cqVectors (v : ℝ) : Matrix (Q k) (Q k) ℂ :=
  fromBlocks 1 (v • 1) 0 (Real.sqrt (1-v^2) • 1)

end C149.PhysicalHS

namespace C149.DualGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The two independently indexed helper subspaces embedded in the two
label blocks. `I` and `J` may each be empty. -/
def helperColumns {k : Type*} [Fintype k] [DecidableEq k]
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    Matrix (k ⊕ k) (I ⊕ J) ℂ := fromBlocks U 0 0 V

/-- Actual dual output columns under an arbitrary invertible square output map. -/
def dualColumns {k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix (k ⊕ k) (k ⊕ k) ℂ)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    Matrix (k ⊕ k) (I ⊕ J) ℂ :=
  (Zᴴ)⁻¹ * helperColumns U V

end C149.DualGram

namespace C149.ThresholdMass

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Orthogonal range projection when the rectangular column Gram is invertible. -/
def rangeProjection (W : Matrix n m ℂ) : Matrix n n ℂ :=
  W * (Wᴴ * W)⁻¹ * Wᴴ

end C149.ThresholdMass

namespace C149.DRE43ThresholdSupport

open C003B.BlockGap

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Actual positive-exponent cutoff, with source convention t<gamma. -/
def rateCut (gamma : k → ℝ) (t : ℝ) : Finset k :=
  Finset.univ.filter (fun i => t<gamma i)

/-- Orthonormal columns selected from an arbitrary complex unitary. -/
def cutFrame (E : Matrix.unitaryGroup k ℂ) (S : Finset k) : Matrix k S ℂ :=
  (E : Matrix k k ℂ).submatrix id Subtype.val
def rateMatrix (E : Matrix.unitaryGroup k ℂ) (gamma : k → ℝ) : Matrix k k ℂ :=
  (E : Matrix k k ℂ)*diagonal (fun i => (gamma i:ℂ))*(E : Matrix k k ℂ)ᴴ

/-- The source's literal Y: integral of the physical inverse-dual projection
mass of the actual threshold eigenspaces. -/
def physicalRateOutput {k : Type u_1} [Fintype k] [DecidableEq k]
    (C₀ C₁ : Matrix k k ℂ) (c beta : ℝ)
    (E₀ E₁ : Matrix.unitaryGroup k ℂ) (gamma₀ gamma₁ : k → ℝ) : ℝ :=
  ∫ t in 0..beta,
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
      (C149.PhysicalHS.cqVectors c)ᴴ)*
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c)
          (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))))

end C149.DRE43ThresholdSupport

namespace C149.GeneralRateProfile

open C003B.BlockGap C149.DRE43ThresholdSupport

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Literal feasibility in the source finite-rate optimization. Full unitary
frames allow arbitrary complex eigenbases independently for the two labels.
The crossed caps are beta for label zero and alpha for label one. -/
structure Feasible (tau : Matrix k k ℂ) (alpha beta xi : ℝ)
    (C0 : Matrix k k ℂ) (F0 F1 : Matrix.unitaryGroup k ℂ)
    (gamma0 gamma1 : k → ℝ) : Prop where
  c0_pos : C0.PosSemidef
  c1_pos : (tau-C0).PosSemidef
  gamma0_nonneg : ∀ i, 0 ≤ gamma0 i
  gamma1_nonneg : ∀ i, 0 ≤ gamma1 i
  gamma0_cap : ∀ i, gamma0 i ≤ beta
  gamma1_cap : ∀ i, gamma1 i ≤ alpha
  compatible : rateMatrix F0 gamma0*tau*rateMatrix F1 gamma1=0
  budget : rTr (C0*rateMatrix F0 gamma0)+rTr ((tau-C0)*rateMatrix F1 gamma1) ≤ xi

/-- The set of literal achievable physical spectral-integral outputs, before
any scalar dual or concavification. No attainment is built into this set. -/
def rateValues (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {y | ∃ (C0 : Matrix k k ℂ) (F0 F1 : Matrix.unitaryGroup k ℂ)
      (gamma0 gamma1 : k → ℝ),
    Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 ∧
      y=physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1}

/-- Source rate profile as a supremum of the actual rate-value set. Subsequent
theorems establish nonemptiness and boundedness on the stated physical domain;
this definition makes no unsupported claim that a maximum exists. -/
def profile (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) : ℝ :=
  sSup (rateValues tau c alpha beta xi)

end C149.GeneralRateProfile

end

namespace C003B.PositiveTrace
open scoped MatrixOrder ComplexOrder
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

def rTr (A : Matrix n n ℂ) : ℝ := (Matrix.trace A).re

end C003B.PositiveTrace

namespace C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder
open Matrix Unitary
variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixLog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

def quantumRelEntropy (A B : Matrix n n ℂ) : ℝ :=
  PositiveTrace.rTr (A * (matrixLog A - matrixLog B))

end C003B.QuantumEntropy

namespace C003B.TracialBinaryCQ
open scoped MatrixOrder ComplexOrder Kronecker
open Matrix Unitary
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def helperMarginal (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ b, R (b,i) (b,j)

end C003B.TracialBinaryCQ

namespace C149.SchurGraph
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def K {F : Matrix m m ℂ} (hF : F.IsHermitian) : Matrix m m ℂ :=
  conjStarAlgAut ℂ _ hF.eigenvectorUnitary
    (diagonal fun i => if hF.eigenvalues i = 0 then 1 else 0)

end C149.SchurGraph

namespace C003B.SupportedRegularization
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open C149.SchurGraph
variable {n : Type*} [Fintype n] [DecidableEq n]

def KernelSupported (A B : Matrix n n ℂ) (hB : B.PosSemidef) : Prop :=
  (trace (A*K hB.isHermitian)).re = 0

end C003B.SupportedRegularization

namespace C149.PhysicalHS
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

def physicalLabelBlock (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (b : Fin 2) :
    Matrix k k ℂ := R.submatrix (fun i => (b,i)) (fun i => (b,i))

end C149.PhysicalHS

namespace C149.DRE41.NoisyOutputOrder
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

def coordinate : H ⊕ H → Fin 2 × H := Sum.elim (fun i => (0,i)) (fun i => (1,i))

def lift (σ : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix H H ℂ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ := (σ ⊗ₖ A).submatrix coordinate coordinate

def preparedOutput (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (A₀ A₁ : Matrix H H ℂ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ := lift σ₀ A₀+lift σ₁ A₁

end C149.DRE41.NoisyOutputOrder

namespace C149.DRE41.NoisyOutputOrder
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

def canonicalQubitFrame (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (c : ℂ); 0, (Real.sqrt (1-c^2) : ℂ)]

end C149.DRE41.NoisyOutputOrder

namespace C149Pilot.Noise
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open C149.DRE41.NoisyOutputOrder

def labelProjector (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if j=i then 1 else 0

def purePreparation (V : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ := V*labelProjector i*Vᴴ

def SourceNoise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
    trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
    (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
    (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
    ‖σ₀ T-purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
    ‖σ₁ T-purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)
end C149Pilot.Noise

namespace C149.DRE44.PhysicalProfileSupremum
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder
open C149Pilot.Noise
variable {H : Type*} [Fintype H] [DecidableEq H]

/-! Full coherent positive semidefinite pairs have the same prescribed marginal. A singular unsupported reference gives infinite input cost. -/

structure PSDPair (H : Type*) [Fintype H] [DecidableEq H] where
  comparison : Matrix (Fin 2 × H) (Fin 2 × H) ℂ
  reference : Matrix (Fin 2 × H) (Fin 2 × H) ℂ
  comparison_psd : comparison.PosSemidef
  reference_psd : reference.PosSemidef

def extendedInputCost (P : PSDPair H) : EReal := by
  classical
  exact if KernelSupported P.comparison P.reference P.reference_psd then
    (quantumRelEntropy P.comparison P.reference : EReal) else ⊤

inductive InputMode | exact | budget

def admissiblePairs (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set (PSDPair H) :=
  {P | helperMarginal P.comparison = τ ∧ helperMarginal P.reference = τ ∧
    match mode with
    | .exact => extendedInputCost P = (x : EReal)
    | .budget => extendedInputCost P ≤ (x : EReal)}

def noisyOutputValue (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (P : PSDPair H) : ℝ :=
  quantumRelEntropy
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
      (physicalLabelBlock P.comparison 1))
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
      (physicalLabelBlock P.reference 1))

def noisyOutputValues (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set ℝ :=
  {y | ∃ P ∈ admissiblePairs τ mode x, noisyOutputValue σ₀ σ₁ P = y}

def noisyProfile (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : ℝ :=
  sSup (noisyOutputValues σ₀ σ₁ τ mode x)

end C149.DRE44.PhysicalProfileSupremum

namespace C149.DRE44.FaithfulProfileDomain
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149.DRE44.PhysicalProfileSupremum
open C149Pilot.Noise
open C003B.QuantumEntropy
variable {H : Type*} [Fintype H] [DecidableEq H]

def faithfulAdmissiblePairs (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) :
    Set (PSDPair H) :=
  {P | P ∈ admissiblePairs tau mode x ∧ P.comparison.PosDef ∧ P.reference.PosDef}

def faithfulNoisyOutputValues (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set ℝ :=
  {y | ∃ P ∈ faithfulAdmissiblePairs tau mode x,
    noisyOutputValue sigma0 sigma1 P = y}

def faithfulNoisyProfile (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : ℝ :=
  sSup (faithfulNoisyOutputValues sigma0 sigma1 tau mode x)

end C149.DRE44.FaithfulProfileDomain

namespace C149.CommutingProductWitness
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open C003B.QuantumEntropy C149Pilot.Noise
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

def LabelDiagonal (P : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) : Prop :=
  ∀ (b b' : Fin 2) (i j : H), b≠b' → P (b,i) (b',j)=0

end C149.CommutingProductWitness

namespace C149.GeneralPhysicalProfileLimit
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem four_physical_profiles_tendsto_palomar
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (htrace : trace τ=1)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) ∧
      Tendsto (fun T => faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) := by
  sorry

end C149.GeneralPhysicalProfileLimit

namespace C149.GeneralPhysicalLocalUniform
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile C149.GeneralPhysicalProfileLimit
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem four_physical_profiles_locallyUniformlyOn_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau=1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1) :
    ∀ mode : InputMode,
      TendstoLocallyUniformlyOn
        (fun T z => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) ∧
      TendstoLocallyUniformlyOn
        (fun T z => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) := by
  sorry

end C149.GeneralPhysicalLocalUniform

namespace C149.FullInfiniteInputEndpoint
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem physical_infinite_input_tendsto_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau=1)
    (c alpha beta : ℝ) (hc : 0<c) (hc1 : c<1) (ha : 0<alpha) (hab : alpha≤beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0<kappa) (hK : 0<K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) ∧
    Tendsto (fun T => C149.DRE44.PhysicalProfileSupremum.noisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  sorry

end C149.FullInfiniteInputEndpoint

namespace C149.GeneralProfileAttainment
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem exists_profile_maximizer
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (halphabeta : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C0 : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ),
      Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 ∧
      profile tau c alpha beta xi =
        physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 := by
  sorry

end C149.GeneralProfileAttainment

namespace C149.GeneralProfileRegularity
open Matrix Set
open scoped MatrixOrder ComplexOrder
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.GeneralProfileAttainment
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem profile_lipschitzOn
    (tau : Matrix H H ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) :
    LipschitzOnWith 1 (profile tau c alpha beta) (Ici 0) := by
  sorry

theorem profile_ratio_antitone
    (tau : Matrix H H ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) :
    AntitoneOn (fun x => profile tau c alpha beta x/x) (Ioi 0) := by
  sorry

end C149.GeneralProfileRegularity

namespace C149.LabelDiagonalAttainers
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C003B.QuantumEntropy C149.PhysicalHS
open C149Pilot.Noise
open C149.DRE41.NoisyOutputOrder
open C149.GeneralRateProfile
open C149.CommutingProductWitness
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem exists_labelDiagonal_exact_profile_path_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau=1)
    (alpha beta : ℝ) (ha : 0<alpha) (hab : alpha≤beta)
    (c : ℝ) (hc : 0<c) (hc1 : c<1)
    (kappa K : ℝ) (hkappa : 0<kappa) (hK : 0<K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0<xi)
    (hx : Tendsto (fun T => x T/T) atTop (𝓝 xi)) :
    ∃ R S : ℝ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ,
      (∀ T, LabelDiagonal (R T) ∧ LabelDiagonal (S T)) ∧
      (∀ᶠ T : ℝ in atTop,
        (R T).PosDef ∧ (S T).PosDef ∧
        C003B.TracialBinaryCQ.helperMarginal (R T)=tau ∧
        C003B.TracialBinaryCQ.helperMarginal (S T)=tau ∧
        quantumRelEntropy (R T) (S T)=x T) ∧
      Tendsto (fun T => quantumRelEntropy
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (R T) 0) (physicalLabelBlock (R T) 1))
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (S T) 0) (physicalLabelBlock (S T) 1))/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  sorry

end C149.LabelDiagonalAttainers

namespace C149.GeneralRateProfile
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators
open C003B.BlockGap C149.DRE43ThresholdSupport
variable {k : Type*} [Fintype k] [DecidableEq k]

theorem profile_mono_budget
    (tau : Matrix k k ℂ) (c alpha beta xi eta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) (h : xi ≤ eta) :
    profile tau c alpha beta xi ≤ profile tau c alpha beta eta := by
  sorry

theorem profile_zero
    (tau : Matrix k k ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hab : alpha ≤ beta) :
    profile tau c alpha beta 0=0 := by
  sorry

end C149.GeneralRateProfile

namespace C149.GeneralRawPadding
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
variable {H J₀ J₁ : Type*} [Fintype H] [DecidableEq H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

theorem product_output_le_profile
    (tau : Matrix H H ℂ) (htau : tau.PosSemidef) (ht : trace tau=1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ xi) :
    (1-c^2)*min xi beta ≤ profile tau c alpha beta xi := by
  sorry

end C149.GeneralRawPadding

namespace C149.GeneralSaturation
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder
open C003B.BlockGap C149.DualGram C149.DRE43ThresholdSupport
open C149.GeneralRateProfile
variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

theorem profile_le_sharp_cap_trace_one (tau : Matrix k k ℂ)
    (htau : tau.PosDef) (htr : rTr tau=1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ≤ min xi ((1-c^2)*beta) := by
  sorry

end C149.GeneralSaturation

namespace C149PortBinding

section
open Matrix Filter C149.DRE41.NoisyOutputOrder
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

/-- Literal definition binding for `C149Pilot.Noise.SourceNoise`. -/
theorem pilot_noise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    C149Pilot.Noise.SourceNoise c α β κ K σ₀ σ₁ ↔ (
    ∀ᶠ T : ℝ in atTop,
        (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
        trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
        (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
        (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
        ‖σ₀ T-C149Pilot.Noise.purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
        ‖σ₁ T-C149Pilot.Noise.purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)) := by
  sorry
end

section
open Matrix C003B.QuantumEntropy C149.PhysicalHS C149.DRE41.NoisyOutputOrder
open C149.DRE44.PhysicalProfileSupremum
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Literal definition binding for `C149.DRE44.PhysicalProfileSupremum.noisyOutputValue`. -/
theorem noisy_output (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (P : PSDPair H) :
    C149.DRE44.PhysicalProfileSupremum.noisyOutputValue σ₀ σ₁ P = (
    quantumRelEntropy
        (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
          (physicalLabelBlock P.comparison 1))
        (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
          (physicalLabelBlock P.reference 1))) := by
  sorry
end

end C149PortBinding
