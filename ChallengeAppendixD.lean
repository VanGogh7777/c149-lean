/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! C149 v0.6 Appendix D. Optimizer, nested dual and algebraic leading profile. -/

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

namespace C149.DualGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The rectangular dual Gram with the scalar `a` omitted. Its off-diagonal
block is the actual overlap matrix between two independently indexed subspaces. -/
def core (c : ℝ) (Q : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks 1 (-(c • Q)) (-(c • Qᴴ)) 1

end C149.DualGram

namespace C149.DRE43GramCompression

variable {k I J I₀ J₀ : Type*}
  [Fintype k] [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀]

/-- The source's dual Gram, using exactly the accepted core and normalization. -/
def gram (c : ℝ) (S : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  (1-c^2)⁻¹ • C149.DualGram.core c S

end C149.DRE43GramCompression

namespace C149.GeneralOperatorDensity

open C149.DRE43GramCompression
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [Fintype H] [DecidableEq H]
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Literal label-zero inverse of Q, lifted into the ambient helper space. -/
def labelDensity0 (c : ℝ) (U : Matrix H I ℂ) (V : Matrix H J ℂ) : Matrix H H ℂ :=
  U*((gram c (Uᴴ*V))⁻¹).toBlocks₁₁*Uᴴ

/-- Literal label-one inverse of the same Q, lifted into the ambient space. -/
def labelDensity1 (c : ℝ) (U : Matrix H I ℂ) (V : Matrix H J ℂ) : Matrix H H ℂ :=
  V*((gram c (Uᴴ*V))⁻¹).toBlocks₂₂*Vᴴ

end C149.GeneralOperatorDensity

namespace C149.GeneralRateOperators

open C149.DRE43ThresholdSupport C149.GeneralOperatorDensity
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Equation Bi, label zero: the actual finite-threshold matrix Bochner integral. -/
def B0 (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) : Matrix H H ℂ :=
  ∫ t in 0..beta, labelDensity0 c
    (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))

/-- Equation Bi, label one, with the same upper endpoint beta. -/
def B1 (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) : Matrix H H ℂ :=
  ∫ t in 0..beta, labelDensity1 c
    (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))

end C149.GeneralRateOperators

namespace C149.ComparisonEffects

open C003B.BlockGap C149.DRE43ThresholdSupport
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [Fintype H] [DecidableEq H]

def Effect (E : Matrix H H ℂ) : Prop := 0 ≤ E ∧ E ≤ 1

def sandwich (tau E : Matrix H H ℂ) : Matrix H H ℂ := CFC.sqrt tau * E * CFC.sqrt tau

def N (tau G0 G1 : Matrix H H ℂ) : Matrix H H ℂ := sandwich tau (G0-G1)
def M (tau B0 B1 : Matrix H H ℂ) : Matrix H H ℂ := sandwich tau (B0-B1)

def dualObjective (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi lambda : ℝ) : ℝ :=
  rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (M tau B0 B1-lambda • N tau G0 G1)⁺

def nativeFixedValues (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : Set ℝ :=
  {y | ∃ C : Matrix H H ℂ, 0≤C ∧ C≤tau ∧
    rTr (C*rateMatrix F0 g0)+rTr ((tau-C)*rateMatrix F1 g1)≤xi ∧
    y=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1}

def nativeFixedValue (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : ℝ :=
  sSup (nativeFixedValues tau c beta xi F0 F1 g0 g1)

end C149.ComparisonEffects

namespace C149.AlmostProjectiveEffect

open C149.DRE43ThresholdSupport

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A unitary diagonalization of the actual effect with at most one
fractional eigenvalue, counted with multiplicity. -/
def AlmostProjective (E : Matrix H H ℂ) : Prop :=
  ∃ (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ),
    E=rateMatrix F x ∧ (∀ i, 0≤x i ∧ x i≤1) ∧
    (∀ i j, 0<x i → x i<1 → 0<x j → x j<1 → i=j)

end C149.AlmostProjectiveEffect

namespace C149.ActualMaxMinOrder

open C149.DRE43ThresholdSupport C149.ComparisonEffects C149.GeneralRateOperators

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Exactly the outer compatible-generator domain. In particular xi, a
comparison matrix and a comparison budget do not occur in this definition. -/
structure AdmissibleGenerators (tau : Matrix H H ℂ) (alpha beta : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : Prop where
  nonneg0 : ∀i, 0≤g0 i
  nonneg1 : ∀i, 0≤g1 i
  cap0 : ∀i, g0 i≤beta
  cap1 : ∀i, g1 i≤alpha
  compatible : rateMatrix F0 g0*tau*rateMatrix F1 g1=0

/-- Values of the attained inner positive-part minima, parameterized by all
actual admissible generators. This is a nested max/min, not a swapped order. -/
def nestedDualValues (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {v | ∃ (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ),
    AdmissibleGenerators tau alpha beta F0 F1 g0 g1 ∧
      IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1) v}

end C149.ActualMaxMinOrder

namespace C149Pilot.Optimizer

open C149.DRE43ThresholdSupport C149.GeneralRateProfile C149.ComparisonEffects
open C149.GeneralRateOperators C149.AlmostProjectiveEffect C149.ActualMaxMinOrder

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- One concrete maximizing tuple simultaneously has the rate reduction, the
almost-projective comparison/rank reduction, and an attained inner scalar
minimum whose explicit positive-part expression equals the full source profile. -/
theorem exists_simultaneous_optimizer_and_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0≤c) (hc1 : c<1) (ha : 0≤alpha) (hab : alpha≤beta) (hxi : 0≤xi) :
    ∃ (C : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (g0 g1 : H → ℝ) (tstar : ℝ) (lambda : ℝ),
      Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
      profile tau c alpha beta xi=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1 ∧
      (∀i, g0 i=0 ∨ g0 i=alpha ∨ g0 i=beta ∨ g0 i=tstar) ∧
      (∀i, g1 i=0 ∨ g1 i=alpha ∨ g1 i=beta ∨ g1 i=tstar) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      (∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E) ∧
      nativeFixedValue tau c beta xi F0 F1 g0 g1=profile tau c alpha beta xi ∧
      lambda∈Icc 0 1 ∧
      dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi lambda=
          profile tau c alpha beta xi ∧
      (∀mu∈Icc 0 1, profile tau c alpha beta xi≤
        dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
          (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi mu) := by
  sorry

/-- Appendix D's full actual order: the source profile is the maximum of the
attained inner positive-part minima over all compatible crossed-cap generators.
This statement includes xi=0 and uses no assumed duality or optimizer witness. -/
theorem profile_isGreatest_nestedDualValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0≤c) (hc1 : c<1) (ha : 0≤alpha) (hab : alpha≤beta) (hxi : 0≤xi) :
    IsGreatest (nestedDualValues tau c alpha beta xi) (profile tau c alpha beta xi) := by
  sorry

/-- Every admissible generator has an attained scalar minimum equal to its native fixed optimum. -/
theorem nativeFixedValue_isLeast_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0≤c) (hc1 : c<1) (hb : 0≤beta) (hab : alpha≤beta) (hxi : 0≤xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hG : AdmissibleGenerators tau alpha beta F0 F1 g0 g1) :
    IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1)
      (nativeFixedValue tau c beta xi F0 F1 g0 g1) := by
  sorry

end C149Pilot.Optimizer

namespace C149PortBinding

section
open Matrix C003B.BlockGap C149.ComparisonEffects
open scoped MatrixOrder ComplexOrder CStarAlgebra
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Literal definition binding for `C149.ComparisonEffects.dualObjective`. -/
theorem fixed_generator_dual (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi lambda : ℝ) :
    C149.ComparisonEffects.dualObjective tau G0 G1 B0 B1 xi lambda = (
    rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (M tau B0 B1-lambda • N tau G0 G1)⁺) := by
  sorry
end

section
open Matrix C003B.BlockGap C149.ComparisonEffects
open scoped MatrixOrder ComplexOrder CStarAlgebra
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Literal definition binding for `C149.ComparisonEffects.sandwich`. -/
theorem effect_sandwich (tau E : Matrix H H ℂ) :
    C149.ComparisonEffects.sandwich tau E = (
    CFC.sqrt tau * E * CFC.sqrt tau) := by
  sorry
end

end C149PortBinding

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
