module

public import LeanPool.C149.C149CHKernelInterface
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section


/-! The uniform finite-test output required from the terminating symbolic CH
induction. This is an explicitly named proposition, not an asserted theorem.
It is independent of the C149 physical model and formula encoding. -/

set_option autoImplicit false
noncomputable section

namespace C149.CohenHormander

open Polynomial C149.PolynomialSignTable

abbrev parameterEval {σ : Type*} (x : σ → ℝ) : MvPolynomial σ ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

def FiniteTableTests (σ : Type*) : Prop :=
  ∀ ps : List (Polynomial (MvPolynomial σ ℚ)),
    ∃ tests : List (MvPolynomial σ ℚ),
      ∀ x y : σ → ℝ,
        (∀ a ∈ tests,
          SignType.sign (parameterEval x a) = SignType.sign (parameterEval y a)) →
        SameTable (ps.map (fun p => p.map (parameterEval x)))
          (ps.map (fun p => p.map (parameterEval y)))

#print axioms FiniteTableTests

end C149.CohenHormander
