module

public import LeanPool.C149.C149PolynomialCoordinates

@[expose] public section


/-! An actual finite first-order polynomial characterization of the source
faithful trace-one helper and strict physical controls. Positive definiteness
is proved equivalent to Gram and inverse witnesses, not inserted as an atom. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.PhysicalDomainFormula
open C149.RealPolynomialMatrixEncoding C149.PolynomialCoordinates
open C149.PolynomialFeasibility

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Literal finite faithful trace-one physical parameter domain. -/
def Valid (p : Parameters H) : Prop :=
  p.tau.PosDef ∧ Matrix.trace p.tau=1 ∧ 0<p.c ∧ p.c<1 ∧
    0<p.alpha ∧ p.alpha≤p.beta ∧ 0≤p.xi

/-- A square PSD factor plus an actual matrix inverse characterizes strict
positivity exactly in arbitrary finite dimension. -/
theorem posDef_iff_exists_gram_inverse (A : Matrix H H ℂ) :
    A.PosDef ↔ ∃ L S : Matrix H H ℂ, A=L*Lᴴ ∧ A*S=1 := by
  constructor
  · intro hA
    obtain ⟨L,hL⟩ := (posSemidef_iff_exists_gram A).mp hA.posSemidef
    obtain ⟨S,hS⟩ := isUnit_iff_exists_inv.mp hA.isUnit
    exact ⟨L,S,hL,hS⟩
  · rintro ⟨L,S,hL,hS⟩
    have hp := (posSemidef_iff_exists_gram A).mpr ⟨L,hL⟩
    exact hp.posDef_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨S,hS⟩)

abbrev DomainWitness (H : Type) := Bool × Bool × H × H

def tauPoly : PMatrix (Public H ⊕ DomainWitness H) H H :=
  varMatrix (fun b i j => .inl (.entry b i j))

def controlPoly (i : Public H) : RealPolynomialMatrixEncoding.Poly (Public H ⊕ DomainWitness H) :=
  MvPolynomial.X (.inl i)

def witnessPoly (s : Bool) : PMatrix (Public H ⊕ DomainWitness H) H H :=
  varMatrix (fun b i j => .inr (s,b,i,j))

def traceIm {σ : Type} (A : PMatrix σ H H) : RealPolynomialMatrixEncoding.Poly σ :=
  ∑ i, A.im i i

@[simp] theorem eval_traceIm {σ : Type} (x : σ → ℝ) (A : PMatrix σ H H) :
    peval x (traceIm A)=(Matrix.trace (A.eval x)).im := by
  simp [traceIm,Matrix.trace,PMatrix.eval]

def body (H : Type) [Fintype H] [DecidableEq H] :
    RealPolynomialMatrixEncoding.Formula (Public H ⊕ DomainWitness H) :=
  RealPolynomialMatrixEncoding.Formula.allList [
    tauPoly.eqFormula ((witnessPoly false).mul (witnessPoly false).conjTranspose),
    (tauPoly.mul (witnessPoly true)).eqFormula PMatrix.one,
    .eq tauPoly.traceRe 1,
    .eq (traceIm tauPoly) 0,
    .lt 0 (controlPoly .c), .lt (controlPoly .c) 1,
    .lt 0 (controlPoly .alpha), .le (controlPoly .alpha) (controlPoly .beta),
    .le 0 (controlPoly .xi)]

def encodeWitness (L S : Matrix H H ℂ) : DomainWitness H → ℝ :=
  fun ⟨s,b,i,j⟩ => part b ((if s then S else L) i j)

def decodeWitness (w : DomainWitness H → ℝ) (s : Bool) : Matrix H H ℂ :=
  fun i j => ⟨w (s,false,i,j),w (s,true,i,j)⟩

@[simp] theorem eval_tau (p : Parameters H) (w : DomainWitness H → ℝ) :
    tauPoly.eval (Sum.elim p.encode w)=p.tau := by
  funext i j
  apply Complex.ext <;> simp [tauPoly,Parameters.encode,part]

@[simp] theorem eval_control (p : Parameters H) (w : DomainWitness H → ℝ) (i : Public H) :
    peval (Sum.elim p.encode w) (controlPoly i)=p.encode i := by
  simp [controlPoly,peval]

@[simp] theorem eval_witness (p : Parameters H) (w : DomainWitness H → ℝ) (s : Bool) :
    (witnessPoly s).eval (Sum.elim p.encode w)=decodeWitness w s := by
  simp only [witnessPoly,eval_varMatrix]
  rfl

@[simp] theorem decode_encoded (L S : Matrix H H ℂ) (s : Bool) :
    decodeWitness (encodeWitness L S) s=if s then S else L := by
  funext i j
  apply Complex.ext <;> simp [decodeWitness,encodeWitness,part]

private theorem holds_body_iff (p : Parameters H) (w : DomainWitness H → ℝ) :
    (body H).Holds (Sum.elim p.encode w) ↔
      p.tau=decodeWitness w false*(decodeWitness w false)ᴴ ∧
      p.tau*decodeWitness w true=1 ∧ Matrix.trace p.tau=1 ∧
      0<p.c ∧ p.c<1 ∧ 0<p.alpha ∧ p.alpha≤p.beta ∧ 0≤p.xi := by
  simp only [body,RealPolynomialMatrixEncoding.Formula.allList,
    RealPolynomialMatrixEncoding.Formula.Holds,PMatrix.holds_eqFormula,
    PMatrix.eval_mul,PMatrix.eval_conjTranspose,eval_tau,eval_witness,PMatrix.eval_one,
    PMatrix.eval_traceRe,eval_traceIm,eval_control,Parameters.encode,
    map_one,map_zero,and_true,C003B.BlockGap.rTr]
  constructor
  · rintro ⟨hL,hS,hr,hi,hc,hc1,ha,hab,hxi⟩
    exact ⟨hL,hS,Complex.ext hr hi,hc,hc1,ha,hab,hxi⟩
  · rintro ⟨hL,hS,ht,hc,hc1,ha,hab,hxi⟩
    exact ⟨hL,hS,congrArg Complex.re ht,congrArg Complex.im ht,hc,hc1,ha,hab,hxi⟩

def domainFormula (H : Type) [Fintype H] [DecidableEq H] :
    FirstOrderPolynomialFormula.Formula (Public H) :=
  FirstOrderPolynomialFormula.Formula.existsFinite (.atom (body H))

/-- Global physical domain has an explicit first-order polynomial formula,
with no implicit positivity or helper-normalization atom. -/
theorem domainFormula_iff (p : Parameters H) :
    (domainFormula H).Holds p.encode ↔ Valid p := by
  simp only [domainFormula,FirstOrderPolynomialFormula.Formula.holds_existsFinite,
    FirstOrderPolynomialFormula.Formula.Holds]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hL,hS,ht,hc,hc1,ha,hab,hxi⟩ := (holds_body_iff p w).mp hw
    exact ⟨(posDef_iff_exists_gram_inverse p.tau).mpr ⟨_,_,hL,hS⟩,
      ht,hc,hc1,ha,hab,hxi⟩
  · rintro ⟨hp,ht,hc,hc1,ha,hab,hxi⟩
    obtain ⟨L,S,hL,hS⟩ := (posDef_iff_exists_gram_inverse p.tau).mp hp
    refine ⟨encodeWitness L S,(holds_body_iff p _).mpr ?_⟩
    simpa only [decode_encoded,Bool.false_eq_true,ite_false,ite_true] using
      (show p.tau=L*Lᴴ ∧ p.tau*S=1 ∧ Matrix.trace p.tau=1 ∧
        0<p.c ∧ p.c<1 ∧ 0<p.alpha ∧ p.alpha≤p.beta ∧ 0≤p.xi from
        ⟨hL,hS,ht,hc,hc1,ha,hab,hxi⟩)

#print axioms posDef_iff_exists_gram_inverse
#print axioms domainFormula_iff
end C149.PhysicalDomainFormula
