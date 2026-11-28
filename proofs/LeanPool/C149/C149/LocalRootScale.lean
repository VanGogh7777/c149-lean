module

public import LeanPool.C149.C149.LocalRangeTransport

@[expose] public section


/-! Relate actual compressed positive helper inverse root
to the q/p swapped weight matrix used in the 2x2 local algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix

namespace C149.DRE43LocalRootScale
open C149.DRE43LocalPlaneFrame

def qMatC (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt q):ℂ), 0; 0, ((Real.sqrt p):ℂ)]

def scale (N : ℕ) (p q : ℝ) : ℝ := Real.sqrt (p*q/(N:ℝ))

theorem sqrt_scaled_pq (N : ℕ) (hN : 0<N)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    Real.sqrt (p/(N:ℝ))*Real.sqrt q = scale N p q ∧
    Real.sqrt (q/(N:ℝ))*Real.sqrt p = scale N p q := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hpn : 0≤p/(N:ℝ) := (div_pos hp hn).le
  have hqn : 0≤q/(N:ℝ) := (div_pos hq hn).le
  have hpqn : 0≤p*q/(N:ℝ) := (div_pos (mul_pos hp hq) hn).le
  constructor
  · have hs : (Real.sqrt (p/(N:ℝ))*Real.sqrt q)^2 = (scale N p q)^2 := by
      rw [mul_pow, Real.sq_sqrt hpn, Real.sq_sqrt hq.le]
      rw [scale, Real.sq_sqrt hpqn]
      ring
    have hleft : 0≤Real.sqrt (p/(N:ℝ))*Real.sqrt q :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hright := Real.sqrt_nonneg (p*q/(N:ℝ))
    dsimp [scale] at hs
    dsimp [scale]
    nlinarith
  · have hs : (Real.sqrt (q/(N:ℝ))*Real.sqrt p)^2 = (scale N p q)^2 := by
      rw [mul_pow, Real.sq_sqrt hqn, Real.sq_sqrt hp.le]
      rw [scale, Real.sq_sqrt hpqn]
      ring
    have hleft : 0≤Real.sqrt (q/(N:ℝ))*Real.sqrt p :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hright := Real.sqrt_nonneg (p*q/(N:ℝ))
    dsimp [scale] at hs
    dsimp [scale]
    nlinarith

theorem scale_pos (N : ℕ) (hN : 0<N)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) : 0<scale N p q := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  exact Real.sqrt_pos.2 (div_pos (mul_pos hp hq) hn)

theorem rootMatC_mul_qMatC (N : ℕ) (hN : 0<N)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    rootMatC N p q * qMatC p q =
      ((scale N p q:ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h0,h1⟩ := sqrt_scaled_pq N hN p q hp hq
  have h0' : Real.sqrt p / Real.sqrt (N:ℝ) * Real.sqrt q = scale N p q := by
    simpa only [Real.sqrt_div hp.le] using h0
  have h1' : Real.sqrt q / Real.sqrt (N:ℝ) * Real.sqrt p = scale N p q := by
    simpa only [Real.sqrt_div hq.le] using h1
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [rootMatC, qMatC, Matrix.mul_apply, Fin.sum_univ_two,
    h0', h1', Matrix.one_apply]
  · exact_mod_cast h0'
  · exact_mod_cast h1'

theorem rootMatC_inverse (N : ℕ) (hN : 0<N)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    (rootMatC N p q)⁻¹ =
      (((scale N p q:ℝ):ℂ)⁻¹) • qMatC p q := by
  have hs : ((scale N p q:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (scale_pos N hN p q hp hq).ne'
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, rootMatC_mul_qMatC N hN p q hp hq]
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

#print axioms sqrt_scaled_pq
#print axioms rootMatC_mul_qMatC
#print axioms rootMatC_inverse
end C149.DRE43LocalRootScale
