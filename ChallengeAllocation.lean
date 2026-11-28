module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.NormNum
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

/-! C149 v0.5, Theorem 4 and §§6.1–6.2. Finite allocation at repeated spectra and the rounding law. -/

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

def labelProjector (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if j=i then 1 else 0

def purePreparation (V : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ := V*labelProjector i*Vᴴ

end C149.DRE41.NoisyOutputOrder

namespace C149.DRE41.FixedOutputUmegaki
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open C149.DRE41.NoisyOutputOrder
open C003B.QuantumEntropy C003B.PositiveTrace
variable {H J₀ J₁ : Type*}
  [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

/-! The two preparations have uniform lower floors and exponential approach to fixed nonorthogonal columns. -/

def SourceNoise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
    trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
    (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
    (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
    ‖σ₀ T-purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
    ‖σ₁ T-purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)

end C149.DRE41.FixedOutputUmegaki

namespace C149.DRE44.PhysicalProfileSupremum
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder
open C149.DRE41.FixedOutputUmegaki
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
open C149.DRE41.FixedOutputUmegaki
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

namespace C149.OnePlaneScalar

def mPlus (p q z : ℝ) : ℝ := (z+Real.sqrt (z*(z-4*p*q)))/2

end C149.OnePlaneScalar

namespace C149.ScalarSupportMax

open C149.OnePlaneScalar

def aValue (c : ℝ) : ℝ := 1-c^2
def bValue (c z : ℝ) : ℝ := aValue c/(aValue c+c^2*z)
def capacity (p q alpha beta z : ℝ) : ℝ :=
  alpha*z+(beta-alpha)*mPlus p q z
def outputValue (p q c alpha beta z : ℝ) : ℝ :=
  alpha*z*bValue c z+(beta-alpha)*aValue c*mPlus p q z

end C149.ScalarSupportMax

namespace C149.DRE43LocalPhysicalObjective

def bValue (c z : ℝ) : ℝ :=
  (1-c^2)/(1-c^2+c^2*z)

end C149.DRE43LocalPhysicalObjective

namespace C149.DRE44.QubitFaithfulExactLower

open C149.OnePlaneScalar

def fixedZValue (p q c alpha beta z xi : ℝ) : ℝ :=
  C149.DRE43LocalPhysicalObjective.bValue c z * min xi (alpha*z) +
    (1-c^2)*min (max (xi-alpha*z) 0) ((beta-alpha)*mPlus p q z)

end C149.DRE44.QubitFaithfulExactLower

namespace C149.DRE44.QubitPhysicalProfileLower

open C149.DRE44.QubitFaithfulExactLower

def angleMaximum (p q c alpha beta xi : ℝ) : ℝ :=
  sSup ((fun z => fixedZValue p q c alpha beta z xi) '' Set.Icc (4*p*q) 1)

end C149.DRE44.QubitPhysicalProfileLower

namespace C149.GeneralQubitScalar

open C149.OnePlaneScalar C149.ScalarSupportMax
open C149.DRE44.QubitPhysicalProfileLower C149.DRE44.QubitFaithfulExactLower

structure Params where
  p : ℝ
  q : ℝ
  c : ℝ
  alpha : ℝ
  beta : ℝ
  hp : 0 < p
  hq : 0 < q
  hqp : q ≤ p
  hpq : p + q = 1
  hc : 0 ≤ c
  hc1 : c < 1
  ha : 0 < alpha
  hab : alpha ≤ beta

namespace Params
variable (P : Params)
def a : ℝ := aValue P.c
def d : ℝ := 4*P.p*P.q
def B (z : ℝ) : ℝ := bValue P.c z
def w (z : ℝ) : ℝ := z*P.B z
def L (z : ℝ) : ℝ := P.w z-P.a*z
def m (z : ℝ) : ℝ := mPlus P.p P.q z
def Cap (z : ℝ) : ℝ := capacity P.p P.q P.alpha P.beta z
def Y (z : ℝ) : ℝ := outputValue P.p P.q P.c P.alpha P.beta z
def t : ℝ := Real.sqrt P.a/(1+Real.sqrt P.a)
def zs : ℝ := max P.d P.t
def G (z xi : ℝ) : ℝ := fixedZValue P.p P.q P.c P.alpha P.beta z xi
def H (xi : ℝ) : ℝ := max (P.a*min xi P.beta)
  (angleMaximum P.p P.q P.c P.alpha P.beta xi)
def capInv (xi : ℝ) : ℝ :=
  let D := (P.alpha+P.beta)*xi-(P.beta-P.alpha)^2*P.d/4
  2*xi^2/(D+Real.sqrt (D^2-4*P.alpha*P.beta*xi^2))

def sixBranchValue (xi : ℝ) : ℝ :=
  if xi≤P.alpha*P.d then P.B P.d*xi else
  if xi≤P.alpha*P.zs then P.alpha*P.w (xi/P.alpha) else
  if xi≤P.Cap P.zs then P.a*xi+P.alpha*P.L P.zs else
  if xi≤P.Cap 1 then P.a*xi+P.alpha*P.L (P.capInv xi) else
  if xi≤P.beta then P.a*xi else P.a*P.beta

end Params

end C149.GeneralQubitScalar

namespace C149.GeneralQubitScalar.Params

variable (P : C149.GeneralQubitScalar.Params)

def rad (z : ℝ) : ℝ := Real.sqrt (z*(z-P.d))
def mp (z : ℝ) : ℝ := 1/2+(2*z-P.d)/(4*P.rad z)
def wp (z : ℝ) : ℝ := P.B z^2
def cp (z : ℝ) : ℝ := P.alpha+(P.beta-P.alpha)*P.mp z
def yp (z : ℝ) : ℝ := P.alpha*P.wp z+(P.beta-P.alpha)*P.a*P.mp z
def slope (z : ℝ) : ℝ := P.yp z/P.cp z
def J (z : ℝ) : ℝ := P.Y z+(P.beta-P.Cap z)*P.slope z-P.a*P.beta

end C149.GeneralQubitScalar.Params

namespace C149.DRE43TraceScalar

noncomputable def chi (K : ℝ) : ℝ :=
  if K ≤ 2 then 0 else (Real.sqrt K - Real.sqrt 2) ^ 2 / (K - 1)

end C149.DRE43TraceScalar

namespace C149.GeneralAllocationRankUpper

def sourceMargin (p q c : ℝ) : ℝ :=
  1-c^2-C149.DRE43TraceScalar.chi (p/q)*
    ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2))

end C149.GeneralAllocationRankUpper

namespace C149DRE43AnchorRounding

/-- The source active-qubit input `y_j`. -/
def activeInput (N j : ℕ) (beta xi : ℝ) : ℝ :=
  beta - (N : ℝ) * (beta - xi) / (j : ℝ)

/-- The source finite classical candidate `R_j`. -/
def rankValue (H : ℝ → ℝ) (N j : ℕ) (a beta xi : ℝ) : ℝ :=
  (((N : ℝ) - (j : ℝ)) * a * beta +
    (j : ℝ) * H (activeInput N j beta xi)) / (N : ℝ)

/-- The exact strict rounding margin in (43.A) and (43.10). -/
def roundingGap (H : ℝ → ℝ) (a beta ya : ℝ) : ℝ :=
  2 * H ((beta + ya) / 2) - H ya - a * beta

end C149DRE43AnchorRounding

namespace C149.GeneralAllocationScalar

open C149DRE43AnchorRounding

def candidateValue (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ N ∧ 0 ≤ activeInput N m beta xi then
    rankValue H N m a beta xi else a*xi

def finiteAllocation (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) : ℝ :=
  (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (candidateValue H a beta N xi)

def allocationValue (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) : ℝ :=
  if xi ≤ beta then finiteAllocation H a beta N xi else a*beta

end C149.GeneralAllocationScalar

namespace C149.GeneralRepeatedAllocationClassical

open scoped BigOperators

def scalarAllocationValues (H : ℝ → ℝ) (N : ℕ) (xi : ℝ) : Set ℝ :=
  {y | ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧
    (N:ℝ)⁻¹ * ∑ i, v i ≤ xi ∧ (N:ℝ)⁻¹ * ∑ i, H (v i)=y}

end C149.GeneralRepeatedAllocationClassical

namespace C149.TwoEigenvalueGeometricWrapper

open Matrix

/-- The actual fixed repeated-spectrum helper: p/N on N high directions,
q/N on N low directions, with no additional flag or variable weight. -/
def repeatedHelper (N : ℕ) (p q : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim (fun _ => ((p/(N:ℝ) : ℝ) : ℂ))
    (fun _ => ((q/(N:ℝ) : ℝ) : ℂ)))

end C149.TwoEigenvalueGeometricWrapper

namespace C149.GeneralAllocationAdjacent

def theta (beta contact xi : ℝ) : ℝ := (beta-xi)/(beta-contact)

end C149.GeneralAllocationAdjacent

namespace C149.GeneralAllocationTaylor

open C149.GeneralAllocationAdjacent

def contactLine (H : ℝ → ℝ) (a beta contact xi : ℝ) : ℝ :=
  a*beta-deriv H contact*(beta-xi)
def coefficient (H : ℝ → ℝ) (beta contact xi : ℝ) : ℝ :=
  -deriv (deriv H) contact*(beta-contact)^2/(2*theta beta contact xi)

end C149.GeneralAllocationTaylor

namespace C149IntegerRounding

/-- The literal metric distance to the embedded integer lattice. -/
noncomputable def distanceZ (x : ℝ) : ℝ :=
  Metric.infDist x (Set.range (fun z : ℤ => (z : ℝ)))

end C149IntegerRounding

namespace C149.CertifiedPrintedAnchor

open C149.GeneralQubitScalar

def control : Params where
  p := 4/5
  q := 1/5
  c := 1/2
  alpha := 1
  beta := 2
  hp := by norm_num
  hq := by norm_num
  hqp := by norm_num
  hpq := by norm_num
  hc := by norm_num
  hc1 := by norm_num
  ha := by norm_num
  hab := by norm_num

end C149.CertifiedPrintedAnchor

namespace C149.DRE44.FixedAnchorSupport

open C149.DRE44.QubitPhysicalProfileLower

def H (x : ℝ) : ℝ :=
  max ((3/4:ℝ)*min x 2) (angleMaximum (4/5) (1/5) (1/2) 1 2 x)

end C149.DRE44.FixedAnchorSupport

namespace C149.QubitLiteralHDerivatives

abbrev literalH : ℝ → ℝ := C149.DRE44.FixedAnchorSupport.H

end C149.QubitLiteralHDerivatives

namespace C149.RankFourSwitch

open C149.QubitLiteralHDerivatives

/-- The source asymmetric N=2 candidate. -/
def asymmetric (x : ℝ) : ℝ := (3/4:ℝ)+(1/2:ℝ)*literalH (2*x-2)

/-- Asymmetric gain over the same-input allocation. -/
def delta (x : ℝ) : ℝ := asymmetric x-literalH x

end C149.RankFourSwitch

namespace C149.FaithfulAllocationComplete

open Matrix C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain

/-- The state-domain choice combines with the existing exact/budget input
mode to name all four manuscript profile variants without changing the cost. -/
inductive StateDomain where
  | supported
  | faithful
  deriving DecidableEq

def physicalProfile (domain : StateDomain)
    {H : Type*} [Fintype H] [DecidableEq H]
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ) (tau : Matrix H H ℂ)
    (mode : InputMode) (x : ℝ) : ℝ :=
  match domain with
  | .supported => noisyProfile sigma0 sigma1 tau mode x
  | .faithful => faithfulNoisyProfile sigma0 sigma1 tau mode x

end C149.FaithfulAllocationComplete

namespace C149Pilot.Allocation

open Matrix Filter C149.GeneralQubitScalar C149.GeneralAllocationScalar C149.GeneralAllocationRankUpper
open C149.GeneralRepeatedAllocationClassical C149.GeneralRateProfile C149.TwoEigenvalueGeometricWrapper
open C149.GeneralAllocationAdjacent C149.GeneralAllocationTaylor C149IntegerRounding
open C149.DRE41.FixedOutputUmegaki C149.DRE44.PhysicalProfileSupremum C149.FaithfulAllocationComplete
open C149.RankFourSwitch C149.QubitLiteralHDerivatives
open scoped MatrixOrder ComplexOrder Topology

/-- The open-interval contact root and the paper's six sufficient anchor inequalities. -/
structure AnchorAt (P : Params) (ya z : ℝ) : Prop where
  spectrum : P.q < P.p
  noise : 0 < P.c
  exponents : P.alpha < P.beta
  root : z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0
  lower : P.Cap P.zs < ya
  upper : ya < P.Cap z
  midpoint : (P.beta+ya)/2 < P.Cap 1
  slope_pos : 0 < deriv P.H ya
  slope_margin : deriv P.H ya < sourceMargin P.p P.q P.c
  gap : 0 < C149DRE43AnchorRounding.roundingGap P.H P.a P.beta ya

/-- The rank-four piecewise value at the specified crossing s. -/
def rankFourAt (s x : ℝ) : ℝ :=
  if x ≤ s then literalH x else if x ≤ (19/10 : ℝ) then asymmetric x
  else if x ≤ 2 then (3/4 : ℝ)*x else 3/2

/-- For every positive block count, the full repeated-spectrum matrix optimum equals the finite allocation formula at every nonnegative input. -/
theorem repeated_profile_eq_allocationValue (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0<N) (xi : ℝ) (hxi : 0≤xi) :
    profile (repeatedHelper N P.p P.q) P.c P.alpha P.beta xi=
      allocationValue P.H P.a P.beta N xi := by
  sorry

/-- The optimum is attained among every nonnegative allocation with mean input at most the budget. -/
theorem repeated_profile_isGreatest (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    IsGreatest (C149.GeneralRepeatedAllocationClassical.scalarAllocationValues P.H N xi)
      (C149.GeneralRateProfile.profile
        (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
        P.c P.alpha P.beta xi) := by
  sorry

/-- The noise tends to zero at each fixed block count. Both input modes and both state domains have this limit. -/
theorem four_physical_profiles_tendsto_allocationValue (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0<N) (kappa K : ℝ) (hkappa : 0<kappa) (hK : 0<K)
    (sigma0 sigma1 : ℝ→Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise P.c P.alpha P.beta kappa K sigma0 sigma1)
    (x : ℝ→ℝ) (xi : ℝ) (hxi : 0≤xi) (hxnonneg : ∀ᶠ T:ℝ in atTop, 0≤x T)
    (hx : Tendsto (fun T:ℝ=>x T/T) atTop (𝓝 xi)) :
    ∀ mode : C149.DRE44.PhysicalProfileSupremum.InputMode,
      Tendsto (fun T=>C149.DRE44.PhysicalProfileSupremum.noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N P.p P.q) mode (x T)/T) atTop
        (𝓝 (allocationValue P.H P.a P.beta N xi)) ∧
      Tendsto (fun T=>C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N P.p P.q) mode (x T)/T) atTop
        (𝓝 (allocationValue P.H P.a P.beta N xi)) := by
  sorry

/-- Saturation includes the endpoint. -/
theorem allocationValue_saturation (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : P.beta ≤ xi) :
    allocationValue P.H P.a P.beta N xi=P.a*P.beta := by
  sorry

/-- The paper’s exact controls satisfy all six inequalities at anchor input one. -/
theorem certified_anchor : ∃ z : ℝ, AnchorAt C149.CertifiedPrintedAnchor.control 1 z := by
  sorry

/-- At the certified controls there is a unique crossing inside the printed open interval. -/
theorem rank_four_unique_crossing : ∃! s : ℝ, s ∈ Set.Ioo (3/2 : ℝ) (9/5) ∧ delta s = 0 := by
  sorry

/-- The physical rank-four leading limit has the four displayed branches at the exact crossing. -/
theorem four_variant_rankFour_tendsto (s : ℝ) (hs : s ∈ Set.Ioo (3/2 : ℝ) (9/5)) (he : delta s = 0)
    (domain : StateDomain) (mode : InputMode) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1/2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 2 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (rankFourAt s xi)) := by
  sorry

/-- The crossing has the certified decimal enclosure and the upward jump in one-sided derivatives exceeds 47/1000. -/
theorem source_rankFour_quantitative_certificate (s : ℝ) (hs : s ∈ Set.Ioo (3/2 : ℝ) (9/5)) (he : delta s = 0) :
    (1.5078395258455228083149281136527265:ℝ) < s ∧
    s < (1.5078395258455228083149283618069103:ℝ) ∧
    (47/1000:ℝ) <
      derivWithin (rankFourAt s) (Set.Ici s) s-
      derivWithin (rankFourAt s) (Set.Iic s) s := by
  sorry

/-- At rank eight and input 9/5 every physical variant tends to exactly 8433/6200. -/
theorem four_variant_rankEight_control_tendsto
    (domain : StateDomain) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1/2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (9/5:ℝ))) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 4 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (8433/6200:ℝ)) := by
  sorry

/-- The finite allocation meets the contact chord exactly at integral allocation weights, including both ends. -/
theorem allocationValue_eq_contactLine_iff_integer_closed (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : xi∈Set.Icc (P.Cap z) P.beta) :
    allocationValue P.H P.a P.beta N xi=
      contactLine P.H P.a P.beta (P.Cap z) xi ↔
      ∃ k : ℤ, (N:ℝ)*theta P.beta (P.Cap z) xi=(k:ℝ) := by
  sorry

/-- On the open chord only the adjacent floor and ceiling candidates and the product fallback are needed. -/
theorem allocationValue_adjacent (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0<N) (xi : ℝ)
    (hxc : P.Cap z<xi) (hxb : xi<P.beta) :
    allocationValue P.H P.a P.beta N xi=max (P.a*xi)
      (max (candidateValue P.H P.a P.beta N xi
        (Nat.floor ((N:ℝ)*theta P.beta (P.Cap z) xi)))
       (candidateValue P.H P.a P.beta N xi
        (Nat.ceil ((N:ℝ)*theta P.beta (P.Cap z) xi)))) := by
  sorry

/-- After the fixed-rank noise limit, the deficit has a uniform cubic remainder on compact interior intervals. -/
theorem allocationValue_uniform_rounding (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    (L U : ℝ) (hL : P.Cap z<L) (hU : U<P.beta) :
    ∃ C≥0, ∀ᶠ N:ℕ in atTop, ∀ xi∈Set.Icc L U,
      |contactLine P.H P.a P.beta (P.Cap z) xi-
        allocationValue P.H P.a P.beta N xi-
        coefficient P.H P.beta (P.Cap z) xi*
          distanceZ ((N:ℝ)*theta P.beta (P.Cap z) xi)^2/
            (N:ℝ)^2|≤C/(N:ℝ)^3 := by
  sorry

/-- The coefficient multiplying the squared distance to the integer grid is positive. -/
theorem actual_rounding_coefficient_pos (P : Params) (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta)
    {z : ℝ} (hz : z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0)
    (xi : ℝ) (hxb : xi<P.beta) :
    0<coefficient P.H P.beta (P.Cap z) xi := by
  sorry

end C149Pilot.Allocation

namespace C149PortBinding

section
open Matrix Filter C149.DRE41.NoisyOutputOrder
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

/-- Literal definition binding for `C149.DRE41.FixedOutputUmegaki.SourceNoise`. -/
theorem native_noise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    C149.DRE41.FixedOutputUmegaki.SourceNoise c α β κ K σ₀ σ₁ ↔ (
    ∀ᶠ T : ℝ in atTop,
        (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
        trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
        (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
        (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
        ‖σ₀ T-C149.DRE41.NoisyOutputOrder.purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
        ‖σ₁ T-C149.DRE41.NoisyOutputOrder.purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)) := by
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

section
open C149.DRE44.QubitFaithfulExactLower

/-- Literal definition binding for `C149.DRE44.QubitPhysicalProfileLower.angleMaximum`. -/
theorem angle_maximum (p q c alpha beta xi : ℝ) :
    C149.DRE44.QubitPhysicalProfileLower.angleMaximum p q c alpha beta xi = (
    sSup ((fun z => fixedZValue p q c alpha beta z xi) '' Set.Icc (4*p*q) 1)) := by
  sorry
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.d`. -/
theorem qubit_d :
    C149.GeneralQubitScalar.Params.d P = (
    4*P.p*P.q) := by
  sorry
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.mp`. -/
theorem mass_derivative (z : ℝ) :
    C149.GeneralQubitScalar.Params.mp P z = (
    1/2+(2*z-P.d)/(4*P.rad z)) := by
  sorry
end

section
open C149.DRE44.QubitPhysicalProfileLower

/-- Literal definition binding for `C149.DRE44.FixedAnchorSupport.H`. -/
theorem fixed_control_curve (x : ℝ) :
    C149.DRE44.FixedAnchorSupport.H x = (
    max ((3/4:ℝ)*min x 2) (angleMaximum (4/5) (1/5) (1/2) 1 2 x)) := by
  sorry
end


section
/-- The fixed paper controls are the five displayed numerical values. -/
theorem fixed_controls :
    C149.CertifiedPrintedAnchor.control.p = 4/5 ∧
    C149.CertifiedPrintedAnchor.control.q = 1/5 ∧
    C149.CertifiedPrintedAnchor.control.c = 1/2 ∧
    C149.CertifiedPrintedAnchor.control.alpha = 1 ∧
    C149.CertifiedPrintedAnchor.control.beta = 2 := by
  sorry
end


section
open C149.GeneralAllocationScalar

/-- The allocation candidate is the attained maximum of the literal finite list. -/
theorem finite_candidate_maximum (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) :
    IsGreatest (candidateValue H a beta N xi '' (↑(Finset.range (N+1)) : Set ℕ))
      (finiteAllocation H a beta N xi) := by
  sorry
end

section
open C149.GeneralAllocationAdjacent

/-- Literal definition binding for `C149.GeneralAllocationTaylor.coefficient`. -/
theorem rounding_coefficient (H : ℝ → ℝ) (beta contact xi : ℝ) :
    C149.GeneralAllocationTaylor.coefficient H beta contact xi = (
    -deriv (deriv H) contact*(beta-contact)^2/(2*theta beta contact xi)) := by
  sorry
end

section
open C149.QubitLiteralHDerivatives

/-- Literal definition binding for `C149.RankFourSwitch.asymmetric`. -/
theorem rank_four_asymmetric (x : ℝ) :
    C149.RankFourSwitch.asymmetric x = (
    (3/4:ℝ)+(1/2:ℝ)*literalH (2*x-2)) := by
  sorry
end

section
open C149.RankFourSwitch C149.QubitLiteralHDerivatives

/-- Literal definition binding for `C149Pilot.Allocation.rankFourAt`. -/
theorem rank_four_curve (s x : ℝ) :
    C149Pilot.Allocation.rankFourAt s x = (
    if x ≤ s then literalH x else if x ≤ (19/10 : ℝ) then asymmetric x
      else if x ≤ 2 then (3/4 : ℝ)*x else 3/2) := by
  sorry
end

section


/-- Literal definition binding for `C149DRE43AnchorRounding.roundingGap`. -/
theorem anchor_gap (H : ℝ → ℝ) (a beta ya : ℝ) :
    C149DRE43AnchorRounding.roundingGap H a beta ya = (
    2 * H ((beta + ya) / 2) - H ya - a * beta) := by
  sorry
end

section


/-- Literal definition binding for `C149.DRE43TraceScalar.chi`. -/
theorem trace_loss_coefficient (K : ℝ) :
    C149.DRE43TraceScalar.chi K = (
    if K ≤ 2 then 0 else (Real.sqrt K - Real.sqrt 2) ^ 2 / (K - 1)) := by
  sorry
end

end C149PortBinding
