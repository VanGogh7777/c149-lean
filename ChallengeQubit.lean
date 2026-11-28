module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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

/-! C149 v0.5, Theorem 2 and §4.1. Explicit qubit profile, strict nonconcavity and the commuting benchmark. -/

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

namespace C149.DRE43LocalCandidate

open Matrix

def dMat (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, 0; 0, q]

end C149.DRE43LocalCandidate

namespace C149.DRE44OnePlane

open Matrix C149.DRE43LocalCandidate

def liftR {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofRealHom

def tau (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := liftR (dMat p q)

end C149.DRE44OnePlane

namespace C149.CommutingPhysicalUpper

open Matrix C149.PhysicalHS
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Every original pinched helper block is required to commute. Full label
coherences remain allowed in the physical input matrices. -/
def HelperCommuting (tau : Matrix H H ℂ) (R S : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) : Prop :=
  (∀ b : Fin 2, Commute (physicalLabelBlock R b) tau) ∧
  (∀ b : Fin 2, Commute (physicalLabelBlock S b) tau)

end C149.CommutingPhysicalUpper

namespace C149.CommutingPhysicalProfiles

open Matrix C149.CommutingPhysicalUpper C149.DRE44.PhysicalProfileSupremum
open scoped MatrixOrder ComplexOrder
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The original coherent physical domain with exactly the printed four
pinched-helper commutators. The Boolean selects supported or faithful inputs. -/
def physicalPairs (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (faithful : Bool) : Set (PSDPair H) :=
  {P | P∈admissiblePairs tau mode x ∧ HelperCommuting tau P.comparison P.reference ∧
    (faithful=true → P.comparison.PosDef ∧ P.reference.PosDef)}

def physicalValues (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) (faithful : Bool) : Set ℝ :=
  {y | ∃ P∈physicalPairs tau mode x faithful, noisyOutputValue sigma0 sigma1 P=y}

def physicalProfile (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) (faithful : Bool) : ℝ :=
  sSup (physicalValues sigma0 sigma1 tau mode x faithful)

end C149.CommutingPhysicalProfiles

namespace C149Pilot.Qubit

open Matrix Filter C149.GeneralQubitScalar C149.GeneralRateProfile C149.DRE44OnePlane
open C149.DRE41.FixedOutputUmegaki C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.FaithfulProfileDomain C149.CommutingPhysicalProfiles
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The literal finite-dimensional matrix optimizer equals the explicit six-branch value. -/
theorem profile_eq_sixBranchValue (P : Params) (xi : ℝ) (hxi : 0≤xi) :
    profile (tau P.p P.q) P.c P.alpha P.beta xi=P.sixBranchValue xi := by
  sorry

/-- All four original physical qubit profiles converge to the same explicit six-branch value. -/
theorem four_physical_profiles_tendsto_sixBranchValue
    (P : Params) (hc : 0<P.c)
    (kappa K : ℝ) (hkappa : 0<kappa) (hK : 0<K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise P.c P.alpha P.beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0≤xi)
    (hxnonneg : ∀ᶠ T : ℝ in atTop,0≤x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.sixBranchValue xi)) ∧
      Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.sixBranchValue xi)) := by
  sorry

/-- With each of the four pinched blocks commuting with the helper, the limiting curve equals the product benchmark. -/
theorem four_physical_profiles_tendsto_product
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau=1)
    (alpha beta : ℝ) (ha : 0<alpha) (hab : alpha≤beta)
    (c : ℝ) (hc : 0<c) (hc1 : c<1)
    (kappa K : ℝ) (hkappa : 0<kappa) (hK : 0<K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0≤xi)
    (hx : Tendsto (fun T => x T/T) atTop (𝓝 xi)) :
    ∀ (mode : InputMode) (faithful : Bool),
      Tendsto (fun T => physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful/T)
        atTop (𝓝 ((1-c^2)*min xi beta)) := by
  sorry

end C149Pilot.Qubit

namespace C149Pilot.Qubit

open C149.GeneralQubitScalar

variable (P : Params)

/-- Complete six-interval scalar formula, including coinciding branch endpoints. -/
theorem six_source_branches :
    (∀ xi∈Set.Icc 0 (P.alpha*P.d), P.H xi=P.B P.d*xi) ∧
    (∀ xi∈Set.Icc (P.alpha*P.d) (P.alpha*P.zs),
      P.H xi=P.alpha*P.w (xi/P.alpha)) ∧
    (∀ xi∈Set.Icc (P.alpha*P.zs) (P.Cap P.zs),
      P.H xi=P.a*xi+P.alpha*P.L P.zs) ∧
    (∀ xi∈Set.Icc (P.Cap P.zs) (P.Cap 1),
      P.H xi=P.a*xi+P.alpha*P.L (P.capInv xi)) ∧
    (∀ xi∈Set.Icc (P.Cap 1) P.beta,P.H xi=P.a*xi) ∧
    (∀ xi,P.beta≤xi→P.H xi=P.a*P.beta) := by
  sorry

/-- Initial interval at equal preparation exponents. -/
theorem H_equalfloor_initial (he : P.beta=P.alpha) (xi : ℝ)
    (hxi : xi∈Set.Icc 0 (P.alpha*P.d)) : P.H xi=P.B P.d*xi := by
  sorry

/-- Rational middle branch at equal preparation exponents. -/
theorem H_equalfloor_middle (he : P.beta=P.alpha) (xi : ℝ)
    (hxi : xi∈Set.Icc (P.alpha*P.d) P.alpha) :
    P.H xi=P.a*xi/(P.a+P.c^2*xi/P.alpha) := by
  sorry

/-- Saturation at equal preparation exponents. -/
theorem H_equalfloor_plateau (he : P.beta=P.alpha) (xi : ℝ) (hxi : P.alpha≤xi) :
    P.H xi=P.a*P.alpha := by
  sorry

/-- Product curve for a tracial helper. -/
theorem H_tracial (he : P.p=P.q) (xi : ℝ) : P.H xi=P.a*min xi P.beta := by
  sorry

/-- Strict improvement over the product curve for every positive input below the final corner. -/
theorem H_strict_gain (hpq : P.q<P.p) (hc : 0<P.c)
    (xi : ℝ) (hxi : 0<xi) (hxis : xi<P.Cap 1) :
    P.a*min xi P.beta<P.H xi := by
  sorry

/-- Nonconcavity on the finite unsaturated interval for a nontracial helper and unequal noise rates. -/
theorem H_not_concaveOn (hqp : P.q<P.p) (hc : 0<P.c)
    (hab : P.alpha<P.beta) : ¬ConcaveOn ℝ (Set.Icc 0 P.beta) P.H := by
  sorry

end C149Pilot.Qubit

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

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.capInv`. -/
theorem inverse_capacity (xi : ℝ) :
    C149.GeneralQubitScalar.Params.capInv P xi = (
    let D := (P.alpha+P.beta)*xi-(P.beta-P.alpha)^2*P.d/4;
    2*xi^2/(D+Real.sqrt (D^2-4*P.alpha*P.beta*xi^2))) := by
  sorry
end

end C149PortBinding
