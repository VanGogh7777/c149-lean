module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

set_option autoImplicit false
noncomputable section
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

namespace C149.RealPolynomialMatrixEncoding

abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

def peval {σ : Type*} (x : σ → ℝ) : Poly σ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

inductive Formula (σ : Type*) where
  | truth : Formula σ
  | eq : Poly σ → Poly σ → Formula σ
  | le : Poly σ → Poly σ → Formula σ
  | lt : Poly σ → Poly σ → Formula σ
  | neg : Formula σ → Formula σ
  | conj : Formula σ → Formula σ → Formula σ
  | disj : Formula σ → Formula σ → Formula σ

def Formula.Holds {σ : Type*} (x : σ → ℝ) : Formula σ → Prop
  | .truth => True
  | .eq p q => peval x p = peval x q
  | .le p q => peval x p ≤ peval x q
  | .lt p q => peval x p < peval x q
  | .neg p => ¬p.Holds x
  | .conj p q => p.Holds x ∧ q.Holds x
  | .disj p q => p.Holds x ∨ q.Holds x

/-- Finite Boolean combinations of rational polynomial conditions. In
particular the definition contains no existential-projection constructor. -/
def IsRationalSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  ∃ p : Formula σ, ∀ x, x ∈ S ↔ p.Holds x

end C149.RealPolynomialMatrixEncoding

namespace C149.PolynomialCoordinates

inductive Public (H : Type) where
  | entry : Bool → H → H → Public H
  | c | alpha | beta | xi | output
  deriving DecidableEq, Fintype

structure Parameters (H : Type) where
  tau : Matrix H H ℂ
  c : ℝ
  alpha : ℝ
  beta : ℝ
  xi : ℝ
  output : ℝ

def decodePublic {H : Type} (x : Public H → ℝ) : Parameters H where
  tau := fun i j => ⟨x (.entry false i j),x (.entry true i j)⟩
  c := x .c
  alpha := x .alpha
  beta := x .beta
  xi := x .xi
  output := x .output

end C149.PolynomialCoordinates

namespace C149.PhysicalDomainFormula

open C149.PolynomialCoordinates

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Literal finite faithful trace-one physical parameter domain. -/
def Valid (p : Parameters H) : Prop :=
  p.tau.PosDef ∧ Matrix.trace p.tau=1 ∧ 0<p.c ∧ p.c<1 ∧
    0<p.alpha ∧ p.alpha≤p.beta ∧ 0≤p.xi

end C149.PhysicalDomainFormula

namespace C149Pilot.Algebraic

open C149 C149.PolynomialCoordinates C149.PhysicalDomainFormula

/-- The actual global physical-domain optimum graph is rational semialgebraic
on all public real assignments in arbitrary finite positive dimension. -/
theorem graph_isRationalSemialgebraic {H : Type} [Fintype H]
    [DecidableEq H] [Nonempty H] :
    RealPolynomialMatrixEncoding.IsRationalSemialgebraic
      {x : Public H → ℝ | Valid (decodePublic x) ∧
        (decodePublic x).output=GeneralRateProfile.profile (decodePublic x).tau
          (decodePublic x).c (decodePublic x).alpha (decodePublic x).beta
          (decodePublic x).xi} := by
  sorry

/-- Actual native profile values are algebraic for algebraic helper entries
and controls on the source faithful trace-one physical domain. The output
coordinate is internal and fixed to zero; no output algebraicity or optimizer
witness is assumed. -/
theorem profile_isAlgebraic {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (htau : tau.PosDef) (htrace : Matrix.trace tau=1)
    (hc : 0<c) (hc1 : c<1) (ha : 0<alpha) (hab : alpha≤beta) (hxi : 0≤xi)
    (htau_re : ∀ i j, IsAlgebraic ℚ (tau i j).re)
    (htau_im : ∀ i j, IsAlgebraic ℚ (tau i j).im)
    (hc_alg : IsAlgebraic ℚ c) (ha_alg : IsAlgebraic ℚ alpha)
    (hb_alg : IsAlgebraic ℚ beta) (hxi_alg : IsAlgebraic ℚ xi) :
    IsAlgebraic ℚ (GeneralRateProfile.profile tau c alpha beta xi) := by
  sorry

end C149Pilot.Algebraic
