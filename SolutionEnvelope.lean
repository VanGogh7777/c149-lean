module

public import LeanPool.C149.C149ConditionEnvelopeAttainment

@[expose] public section

set_option autoImplicit false
noncomputable section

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


private theorem contactRoot_eq (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    contactRoot P = P.contactAngle hqp hc hab := by
  have hmem : P.contactAngle hqp hc hab ∈ {z : ℝ | z∈Set.Ioo P.zs 1 ∧ P.J z=0} :=
    ⟨P.contactAngle_mem hqp hc hab, P.J_contactAngle hqp hc hab⟩
  have hset : {z : ℝ | z∈Set.Ioo P.zs 1 ∧ P.J z=0} = {P.contactAngle hqp hc hab} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr ((P.existsUnique_contact hqp hc hab).unique hz hmem)
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hmem
  rw [contactRoot, hset, csInf_singleton]

private theorem envelopeValue_eq (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    envelopeValue P = P.envelope hqp hc hab := by
  funext xi
  have hroot := contactRoot_eq P hqp hc hab
  by_cases h : xi ≤ P.Cap (contactRoot P)
  · rw [envelopeValue, if_pos h]
    exact (P.envelope_before hqp hc hab xi (by
      simpa only [hroot, Params.contactInput] using h)).symm
  · by_cases hb : xi ≤ P.beta
    · rw [envelopeValue, if_neg h, if_pos hb]
      have hleft : P.contactInput hqp hc hab ≤ xi := by
        simpa only [hroot, Params.contactInput] using (lt_of_not_ge h).le
      simpa only [hroot, Params.contactSlope] using
        (P.envelope_middle hqp hc hab xi ⟨hleft, hb⟩).symm
    · rw [envelopeValue, if_neg h, if_neg hb]
      exact (P.envelope_after hqp hc hab xi (lt_of_not_ge hb).le).symm

theorem contact_unique (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    ∃! z : ℝ, z∈Set.Ioo P.zs 1 ∧ P.J z=0 := by
  exact P.existsUnique_contact hqp hc hab

theorem least_concave_majorant (P : Params)
    (hqp : P.q<P.p) (hc : 0<P.c) (hab : P.alpha<P.beta) :
    (∀ xi≥0, P.H xi≤envelopeValue P xi) ∧
    ConcaveOn ℝ (Set.Ici 0) (envelopeValue P) ∧
    (∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) f →
      (∀ xi≥0, P.H xi≤f xi) → ∀ xi≥0, envelopeValue P xi≤f xi) := by
  rw [envelopeValue_eq P hqp hc hab]
  refine ⟨P.H_le_envelope hqp hc hab, P.concaveOn_envelope hqp hc hab, ?_⟩
  intro f hf hmajor xi hxi
  exact P.envelope_le_of_concave_majorant hqp hc hab f hf hmajor xi hxi

theorem profile_upper {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (K c alpha beta : ℝ) (hK : 1<K) (hc : 0<c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha<beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau=1)
    (hcond : conditionNumber hTau.isHermitian≤K) (xi : ℝ) (hxi : 0≤xi) :
    profile tau c alpha beta xi≤envelopeValue (Params.fromK K c alpha beta hK hc.le hc1 ha hab.le) xi := by
  rw [envelopeValue_eq _ (Params.fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le) hc hab]
  exact Params.profile_le_envelope_fromK K c alpha beta hK hc hc1 ha hab tau hTau hNorm hcond xi hxi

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
  dsimp only
  rw [envelopeValue_eq _ (Params.fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le) hc hab]
  exact C149.ConditionEnvelopeAttainment.exists_conditionNumber_physical_attainment_fromK
    K c alpha beta hK hc hc1 ha hab xi hxi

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
  rfl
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
  rfl
end

section
open C149.DRE44.QubitFaithfulExactLower

/-- Literal definition binding for `C149.DRE44.QubitPhysicalProfileLower.angleMaximum`. -/
theorem angle_maximum (p q c alpha beta xi : ℝ) :
    C149.DRE44.QubitPhysicalProfileLower.angleMaximum p q c alpha beta xi = (
    sSup ((fun z => fixedZValue p q c alpha beta z xi) '' Set.Icc (4*p*q) 1)) := by
  rfl
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.d`. -/
theorem qubit_d :
    C149.GeneralQubitScalar.Params.d P = (
    4*P.p*P.q) := by
  rfl
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.mp`. -/
theorem mass_derivative (z : ℝ) :
    C149.GeneralQubitScalar.Params.mp P z = (
    1/2+(2*z-P.d)/(4*P.rad z)) := by
  rfl
end


section
open C149.GeneralQubitScalar

/-- The condition budget determines the two literal spectral weights. -/
theorem spectral_controls
    (K c alpha beta : ℝ) (hK : 1<K) (hc : 0≤c) (hc1 : c<1)
    (ha : 0<alpha) (hab : alpha≤beta) :
    let P := Params.fromK K c alpha beta hK hc hc1 ha hab
    P.p = K/(K+1) ∧ P.q = 1/(K+1) ∧ P.c = c ∧ P.alpha = alpha ∧ P.beta = beta := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end

end C149PortBinding
