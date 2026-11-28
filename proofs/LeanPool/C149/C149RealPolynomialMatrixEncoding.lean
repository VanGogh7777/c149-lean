module

public import LeanPool.C149.C149GeneralRateProfile
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section


/-! Real/imaginary rational-polynomial coordinates for the literal C149
finite-dimensional constraints. `Formula` is genuinely quantifier-free: its
constructors only combine polynomial equalities/inequalities by finite Boolean
operations. This module does not assert closure under real projection. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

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

def Formula.allList {σ : Type*} : List (Formula σ) → Formula σ
  | [] => .truth
  | p :: ps => .conj p (allList ps)

@[simp] theorem Formula.holds_allList {σ : Type*} (x : σ → ℝ)
    (ps : List (Formula σ)) : (Formula.allList ps).Holds x ↔
      ∀ p ∈ ps, p.Holds x := by
  induction ps with
  | nil => simp [Formula.allList, Formula.Holds]
  | cons p ps ih => simp [Formula.allList, Formula.Holds, ih]

def Formula.allFinite {σ ι : Type*} [Fintype ι] (p : ι → Formula σ) : Formula σ :=
  Formula.allList ((Finset.univ : Finset ι).toList.map p)

@[simp] theorem Formula.holds_allFinite {σ ι : Type*} [Fintype ι]
    (x : σ → ℝ) (p : ι → Formula σ) :
    (Formula.allFinite p).Holds x ↔ ∀ i, (p i).Holds x := by
  simp [Formula.allFinite]

/-- Finite Boolean combinations of rational polynomial conditions. In
particular the definition contains no existential-projection constructor. -/
def IsRationalSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  ∃ p : Formula σ, ∀ x, x ∈ S ↔ p.Holds x

structure PMatrix (σ m n : Type*) where
  re : Matrix m n (Poly σ)
  im : Matrix m n (Poly σ)

namespace PMatrix
variable {σ m n l : Type*}

def eval (A : PMatrix σ m n) (x : σ → ℝ) : Matrix m n ℂ :=
  fun i j => ⟨peval x (A.re i j), peval x (A.im i j)⟩

def zero : PMatrix σ m n := ⟨0, 0⟩
def one [DecidableEq n] : PMatrix σ n n := ⟨1, 0⟩
def sub (A B : PMatrix σ m n) : PMatrix σ m n := ⟨A.re-B.re, A.im-B.im⟩
def add (A B : PMatrix σ m n) : PMatrix σ m n := ⟨A.re+B.re, A.im+B.im⟩
def mul [Fintype n] (A : PMatrix σ m n) (B : PMatrix σ n l) : PMatrix σ m l :=
  ⟨A.re*B.re-A.im*B.im, A.re*B.im+A.im*B.re⟩
def conjTranspose (A : PMatrix σ m n) : PMatrix σ n m := ⟨A.reᵀ, -A.imᵀ⟩
def diagonal [DecidableEq n] (g : n → Poly σ) : PMatrix σ n n :=
  ⟨Matrix.diagonal g, 0⟩
def realScale (p : Poly σ) (A : PMatrix σ m n) : PMatrix σ m n :=
  ⟨fun i j => p*A.re i j, fun i j => p*A.im i j⟩
def traceRe [Fintype n] (A : PMatrix σ n n) : Poly σ := ∑ i, A.re i i

@[simp] theorem eval_zero (x : σ → ℝ) : (zero : PMatrix σ m n).eval x=0 := by
  funext i j
  apply Complex.ext <;> simp [zero, eval]

@[simp] theorem eval_one [DecidableEq n] (x : σ → ℝ) :
    (one : PMatrix σ n n).eval x=1 := by
  funext i j
  apply Complex.ext <;>
    by_cases h : i=j <;> simp [one, eval, Matrix.one_apply, h]

@[simp] theorem eval_sub (x : σ → ℝ) (A B : PMatrix σ m n) :
    (A.sub B).eval x=A.eval x-B.eval x := by
  funext i j
  apply Complex.ext <;> simp [sub, eval]

@[simp] theorem eval_add (x : σ → ℝ) (A B : PMatrix σ m n) :
    (A.add B).eval x=A.eval x+B.eval x := by
  funext i j
  apply Complex.ext <;> simp [add, eval]

@[simp] theorem eval_mul [Fintype n] (x : σ → ℝ)
    (A : PMatrix σ m n) (B : PMatrix σ n l) :
    (A.mul B).eval x=A.eval x*B.eval x := by
  funext i j
  apply Complex.ext <;>
    simp [mul, eval, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

@[simp] theorem eval_conjTranspose (x : σ → ℝ) (A : PMatrix σ m n) :
    A.conjTranspose.eval x=(A.eval x)ᴴ := by
  funext i j
  apply Complex.ext <;> simp [conjTranspose, eval, Matrix.conjTranspose_apply]

@[simp] theorem eval_diagonal [DecidableEq n] (x : σ → ℝ) (g : n → Poly σ) :
    (diagonal g).eval x=Matrix.diagonal (fun i => (peval x (g i) : ℂ)) := by
  funext i j
  apply Complex.ext <;>
    by_cases h : i=j <;> simp [diagonal, eval, Matrix.diagonal_apply, h]

@[simp] theorem eval_realScale (x : σ → ℝ) (p : Poly σ) (A : PMatrix σ m n) :
    (A.realScale p).eval x=peval x p • A.eval x := by
  funext i j
  apply Complex.ext <;> simp [realScale, eval]

@[simp] theorem eval_traceRe [Fintype n] (x : σ → ℝ) (A : PMatrix σ n n) :
    peval x A.traceRe=C003B.BlockGap.rTr (A.eval x) := by
  simp [traceRe, C003B.BlockGap.rTr, Matrix.trace, eval]

def eqFormula [Fintype m] [Fintype n] (A B : PMatrix σ m n) : Formula σ :=
  Formula.allFinite (fun ij : m × n =>
    .conj (.eq (A.re ij.1 ij.2) (B.re ij.1 ij.2))
      (.eq (A.im ij.1 ij.2) (B.im ij.1 ij.2)))

@[simp] theorem holds_eqFormula [Fintype m] [Fintype n] (x : σ → ℝ)
    (A B : PMatrix σ m n) : (A.eqFormula B).Holds x ↔ A.eval x=B.eval x := by
  simp only [eqFormula, Formula.holds_allFinite, Formula.Holds]
  constructor
  · intro h
    funext i j
    exact Complex.ext (h (i,j)).1 (h (i,j)).2
  · intro h ⟨i,j⟩
    exact ⟨congrArg Complex.re (congrFun (congrFun h i) j),
      congrArg Complex.im (congrFun (congrFun h i) j)⟩

theorem matrix_equality_isRationalSemialgebraic [Fintype m] [Fintype n]
    (A B : PMatrix σ m n) :
    IsRationalSemialgebraic {x | A.eval x=B.eval x} :=
  ⟨A.eqFormula B, fun x => (holds_eqFormula x A B).symm⟩

end PMatrix

#print axioms PMatrix.eval_mul
#print axioms PMatrix.eval_conjTranspose
#print axioms PMatrix.holds_eqFormula
#print axioms PMatrix.matrix_equality_isRationalSemialgebraic
end C149.RealPolynomialMatrixEncoding
