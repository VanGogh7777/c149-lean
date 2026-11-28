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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! C149 v0.5, Theorem 3. Physical profile, variational value and attainment. -/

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
def fromK (K c alpha beta : ℝ) (hK : 1<K) (hc : 0≤c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha≤beta) : C149.GeneralQubitScalar.Params where
  p := K/(K+1)
  q := 1/(K+1)
  c := c
  alpha := alpha
  beta := beta
  hp := div_pos (by linarith) (by linarith)
  hq := div_pos (by norm_num) (by linarith)
  hqp := (div_le_div_iff_of_pos_right (by linarith : 0<K+1)).2 (by linarith)
  hpq := by field_simp
  hc := hc
  hc1 := hc1
  ha := ha
  hab := hab
end C149.GeneralQubitScalar.Params

namespace C149.HelperConditionNumber
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
variable {tau : Matrix H H ℂ}
def minEigenIndex (hTau : tau.IsHermitian) : H :=
  Classical.choose (Finset.exists_min_image Finset.univ hTau.eigenvalues Finset.univ_nonempty)
def maxEigenIndex (hTau : tau.IsHermitian) : H :=
  Classical.choose (Finset.exists_max_image Finset.univ hTau.eigenvalues Finset.univ_nonempty)
def minEigenvalue (hTau : tau.IsHermitian) : ℝ := hTau.eigenvalues (minEigenIndex hTau)
def maxEigenvalue (hTau : tau.IsHermitian) : ℝ := hTau.eigenvalues (maxEigenIndex hTau)
/-- Largest eigenvalue divided by smallest eigenvalue; for a faithful helper
the denominator is positive. No Loewner certificate occurs in this definition. -/
def conditionNumber (hTau : tau.IsHermitian) : ℝ := maxEigenvalue hTau/minEigenvalue hTau
end C149.HelperConditionNumber

namespace C149Pilot.Envelope
open C149.GeneralQubitScalar C149.GeneralRateProfile C149.HelperConditionNumber
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149Pilot.Noise
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

/-- Roots of the normalized contact equation on the printed open interval.
The first target proves that this set is a singleton. -/
def contactRoot (P : Params) : ℝ := sInf {z : ℝ | z∈Set.Ioo P.zs 1 ∧ P.J z=0}

/-- Quasi-linear contact chord followed by the saturated plateau. -/
def envelopeValue (P : Params) (xi : ℝ) : ℝ :=
  if xi≤P.Cap (contactRoot P) then P.H xi else
  if xi≤P.beta then P.a*P.beta-P.slope (contactRoot P)*(P.beta-xi)
  else P.a*P.beta

theorem contact_unique (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    ∃! z : ℝ, z∈Set.Ioo P.zs 1 ∧ P.J z=0 := by
  sorry

theorem least_concave_majorant (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    (∀ xi≥0, P.H xi≤envelopeValue P xi) ∧
    ConcaveOn ℝ (Set.Ici 0) (envelopeValue P) ∧
    (∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) f →
      (∀ xi≥0, P.H xi≤f xi) → ∀ xi≥0, envelopeValue P xi≤f xi) := by
  sorry

theorem profile_upper {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (K c alpha beta : ℝ) (hK : 1<K) (hc : 0<c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha<beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau=1)
    (hcond : conditionNumber hTau.isHermitian≤K) (xi : ℝ) (hxi : 0≤xi) :
    profile tau c alpha beta xi≤envelopeValue (Params.fromK K c alpha beta hK hc.le hc1 ha hab.le) xi := by
  sorry

theorem physical_attainment
    (K c alpha beta : ℝ) (hK : 1<K) (hc : 0<c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha<beta) (xi : ℝ) (hxi : 0≤xi) :
    let value := envelopeValue (Params.fromK K c alpha beta hK hc.le hc1 ha hab.le) xi
    ∃ k : ℕ, ∃ tau : Matrix (Fin (k+1)) (Fin (k+1)) ℂ,
    ∃ hTau : tau.PosDef,
      trace tau=1 ∧ conditionNumber hTau.isHermitian≤K ∧
      profile tau c alpha beta xi=value ∧
      ∀ (kappa noiseK : ℝ), 0<kappa → 0<noiseK →
      ∀ (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      SourceNoise c alpha beta kappa noiseK sigma0 sigma1 →
      ∀ (x : ℝ → ℝ), (∀ᶠ T : ℝ in atTop, 0≤x T) →
      Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi) →
      ∀ mode : InputMode,
        Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 value) ∧
        Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 value) := by
  sorry

end C149Pilot.Envelope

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
open C149.GeneralQubitScalar

/-- The condition budget determines the two literal spectral weights. -/
theorem spectral_controls
    (K c alpha beta : ℝ) (hK : 1<K) (hc : 0≤c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha≤beta) :
    let P := Params.fromK K c alpha beta hK hc hc1 ha hab
    P.p = K/(K+1) ∧ P.q = 1/(K+1) ∧ P.c = c ∧ P.alpha = alpha ∧ P.beta = beta := by
  sorry
end

end C149PortBinding
