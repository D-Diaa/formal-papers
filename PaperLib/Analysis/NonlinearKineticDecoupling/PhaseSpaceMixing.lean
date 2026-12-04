module

public import PaperLib.Analysis.NonlinearKineticDecoupling.PenroseStability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Phase-Space Plancherel Identities, Weak Mixing, and Symplectic Euler Flows

Under standard Lean axioms, infrastructure on $\mathbb{T}^d \times \mathbb{R}^d$ for quantitative
weak phase-space
relaxation and Liouville Casimir conservation of periodic repulsive Vlasov–Poisson solutions:
mixed space-velocity Plancherel identities and $L^2$ embeddings for `MemGevreySobolev`, Gevrey
monotonicity/closure and stretched-exponential free-streaming phase mixing at rate
$e^{-\lambda (1 + t)^\nu}$, joint regularity/Lipschitz bounds for `vlasovElectricField`,
measure-preserving symplectic Euler approximations along Vlasov–Poisson solutions, and moment
integrability against `standardMaxwellian`.

## Main declarations

- Plancherel & embeddings: `phaseFourierTransform_eq_fourier`,
  `memLp_phaseFourierTransform_of_memGevrey`, `memLp_torusMode_of_memGevrey`,
  `lintegral_sq_uncurry_le_gevrey`, `memLp_uncurry_of_memGevrey`,
  `integral_sq_uncurry_le_gevreyNorm_sq`, `integrable_phaseSpace_mul_conj_of_memGevrey`,
  `integral_phaseSpace_mul_conj_eq_tsum`.
- Gevrey & free-streaming mixing: `gevreySobolevENorm_mono_mu`, `memGevreySobolev_mono_mu`,
  `gevreySobolevNorm_mono_mu`, `memGevreySobolev_zero_add`, `memGevreySobolev_zero_freeStreaming`,
  `memGevreySobolev_zero_one`, `norm_integral_freeStreaming_mul_conj_le`,
  `norm_integral_freeStreaming_sub_mean_le`.
- Electric-field regularity, symplectic Euler flows & Maxwellian moments:
  `continuous_vlasovElectricField_uncurry`, `norm_vlasovElectricField_le`,
  `norm_vlasovElectricField_sub_le`, `symplecticEulerStep`,
  `measurePreserving_symplecticEulerStep`, `symplecticEulerIter`, `symplecticEulerLift`,
  `symplecticEulerIter_eq_lift`, `measurePreserving_symplecticEulerIter`,
  `tendsto_symplecticEulerLift`, `tendsto_vlasov_symplecticEulerIter`,
  `integrable_norm_sq_standardMaxwellian`, `integrable_smul_standardMaxwellian`.
-/

@[expose] public section

open Complex Real FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap

namespace MeasureTheory

/-! ### Section 1: Mixed Phase-Space Plancherel Identities and Gevrey Embeddings -/

section PhaseSpacePlancherel

variable {d : ℕ}

private lemma fourier_eq_ae_of_integrable_memLp {c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Integrable c volume) (hhat : MemLp (𝓕 c) 2 volume) :
    c =ᵐ[volume] (𝓕⁻ (hhat.toLp (𝓕 c)) : Lp ℂ 2 volume) := by
  set w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hhat.toLp (𝓕 c)
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrable.sub ((Lp.memLp (𝓕⁻ w)).locallyIntegrable one_le_two))
    fun g hg hsupp ↦ ?_
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hsupp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ φ
  have h1 : Lp.toTemperedDistribution (𝓕⁻ w) φ = ∫ ξ, ψ ξ • 𝓕 c ξ := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hhat.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only [ψ]; rw [hξ])
  have h2 : ∫ ξ, ψ ξ • 𝓕 c ξ = ∫ x, φ x • c x := by
    have hL : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (innerₗ (EuclideanSpace ℝ (Fin d)) p.1) p.2 := continuous_fst.inner continuous_snd
    have hfl := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
      hL hc (ψ.integrable (μ := volume))
    have hinv : ∀ x, ∫ v, 𝐞 (-inner ℝ x v) • ψ v = φ x := fun x ↦ by
      have h := congr_fun (SchwartzMap.fourier_coe ψ) x; rw [fourier_fourierInv_eq] at h
      simpa [Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm] using h.symm
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm, smul_eq_mul,
      mul_comm, hinv] using hfl
  rw [Lp.toTemperedDistribution_apply, h2] at h1
  have hreal : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, ∫ x, φ x • f x = ∫ x, g x • f x := fun _ ↦
    integral_congr_ae (.of_forall fun _ ↦ Complex.real_smul)
  rw [hreal _, hreal _] at h1; simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub
    (hc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hsupp)
    (((Lp.memLp (𝓕⁻ w)).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hg.continuous hsupp), h1, sub_self]

/-- Factorization of `phaseFourierTransform` as the Euclidean velocity Fourier transform of the
$k$-th spatial torus Fourier coefficient. -/
lemma phaseFourierTransform_eq_fourier {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (k : Fin d → ℤ) :
    phaseFourierTransform g k =
      𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x) := by
  ext η
  rw [phaseFourierTransform_def, ← integral_prod _ (integrable_phaseFourierIntegrand hg k η),
    integral_prod_symm _ (integrable_phaseFourierIntegrand hg k η), Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [Circle.smul_def, smul_eq_mul]
  rw [integral_mul_const, mul_comm, Real.fourierChar_apply]
  congr 1; rw [real_inner_comm]; push_cast; ring_nf

private lemma tsum_lintegral_sq_phaseFourier_le_gevrey {lam nu : ℝ} (hlam : 0 ≤ lam)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2)) ≤
      gevreySobolevENorm lam 0 nu g ^ (2 : ℝ) := by
  rw [gevreySobolevENorm_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one]
  refine tsum_le_tsum fun k ↦ lintegral_mono fun η ↦ by
    rw [Real.rpow_zero, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_exp (by positivity)))

private lemma tsum_lintegral_sq_phaseFourier_lt_top {lam nu : ℝ} (hlam : 0 ≤ lam)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam 0 nu g) :
    (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2)) < ⊤ :=
  lt_of_le_of_lt (tsum_lintegral_sq_phaseFourier_le_gevrey hlam g)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg.gevreySobolevENorm_lt_top.ne)

/-- Each velocity-frequency slice `phaseFourierTransform g k` lies in $L^2(\mathbb{R}^d)$ when
$g \in \mathcal{F}^{\lambda, 0; \nu}$ with $\lambda \ge 0$ and $\nu > 0$. -/
lemma memLp_phaseFourierTransform_of_memGevrey {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam 0 nu g) (k : Fin d → ℤ) :
    MemLp (phaseFourierTransform g k) 2 volume := by
  have hcont : Continuous (phaseFourierTransform g k) := by
    have hc := continuous_gevreyVelocityProfile (lam := 0) hnu hg.integrable_uncurry k
    rwa [show gevreyVelocityProfile 0 nu g k = phaseFourierTransform g k from
      funext fun η ↦ by rw [gevreyVelocityProfile_apply]; simp] at hc
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  exact ⟨(hcont.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (lt_of_le_of_lt (le_tsum (fun m ↦ ∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform g m η‖ ^ 2)) k)
        (tsum_lintegral_sq_phaseFourier_lt_top hlam hg))⟩

private lemma integrable_torusMode_of_integrable
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (k : Fin d → ℤ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x) volume :=
  ((by simpa using integrable_phaseFourierIntegrand hg k 0 :
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2 * UnitAddTorus.mFourier (-k) p.1) (volume.prod volume))).swap.integral_prod_left

/-- Each spatial Fourier mode of $g \in \mathcal{F}^{\lambda, 0; \nu}$ ($\lambda \ge 0$, $\nu > 0$)
lies in $L^2(\mathbb{R}^d)$. -/
lemma memLp_torusMode_of_memGevrey {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam 0 nu g) (k : Fin d → ℤ) :
    MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x) 2 volume := by
  have hhat : MemLp (𝓕 (fun v ↦ ∫ x, g x v * UnitAddTorus.mFourier (-k) x)) 2 volume :=
    phaseFourierTransform_eq_fourier hg.integrable_uncurry k ▸
      memLp_phaseFourierTransform_of_memGevrey hlam hnu hg k
  exact (Lp.memLp (𝓕⁻ (hhat.toLp _))).ae_eq
    (fourier_eq_ae_of_integrable_memLp (integrable_torusMode_of_integrable hg.integrable_uncurry k)
      hhat).symm

private lemma integral_torusMode_mul_conj_eq_phaseFourier {lam₁ lam₂ nu : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemGevreySobolev lam₁ 0 nu g₁) (hg₂ : MemGevreySobolev lam₂ 0 nu g₂) (k : Fin d → ℤ) :
    (∫ v, (∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x) *
      starRingEnd ℂ (∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x)) =
      ∫ η, phaseFourierTransform g₁ k η * starRingEnd ℂ (phaseFourierTransform g₂ k η) := by
  have hhat₁ : MemLp (𝓕 (fun v ↦ ∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x)) 2 volume :=
    phaseFourierTransform_eq_fourier hg₁.integrable_uncurry k ▸
      memLp_phaseFourierTransform_of_memGevrey hlam₁ hnu hg₁ k
  have hhat₂ : MemLp (𝓕 (fun v ↦ ∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x)) 2 volume :=
    phaseFourierTransform_eq_fourier hg₂.integrable_uncurry k ▸
      memLp_phaseFourierTransform_of_memGevrey hlam₂ hnu hg₂ k
  set w₁ := hhat₁.toLp _; set w₂ := hhat₂.toLp _
  have hae₁ := fourier_eq_ae_of_integrable_memLp
    (integrable_torusMode_of_integrable hg₁.integrable_uncurry k) hhat₁
  have hae₂ := fourier_eq_ae_of_integrable_memLp
    (integrable_torusMode_of_integrable hg₂.integrable_uncurry k) hhat₂
  rw [phaseFourierTransform_eq_fourier hg₁.integrable_uncurry k,
    phaseFourierTransform_eq_fourier hg₂.integrable_uncurry k]
  calc (∫ v, (∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x) *
        starRingEnd ℂ (∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x))
      = inner ℂ (𝓕⁻ w₂) (𝓕⁻ w₁) := by
          rw [L2.inner_def]; exact integral_congr_ae (hae₁.mp (hae₂.mono fun _ h2 h1 ↦ by
            simp [RCLike.inner_apply, w₁, w₂, h1, h2]))
    _ = inner ℂ w₂ w₁ := by
          simpa [fourier_fourierInv_eq] using (Lp.inner_fourier_eq (𝓕⁻ w₂) (𝓕⁻ w₁)).symm
    _ = ∫ η, 𝓕 (fun v ↦ ∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x) η *
          starRingEnd ℂ (𝓕 (fun v ↦ ∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x) η) := by
          rw [L2.inner_def]; exact (integral_congr_ae (hhat₁.coeFn_toLp.mp (hhat₂.coeFn_toLp.mono
            fun _ h2 h1 ↦ by simp [RCLike.inner_apply, w₁, w₂, h1, h2]))).symm

private lemma hasSum_torusMode_mul_conj
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc₁ : Continuous (Function.uncurry g₁)) (hc₂ : Continuous (Function.uncurry g₂))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun k : Fin d → ℤ ↦ (∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x) *
      starRingEnd ℂ (∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x))
      (∫ x, g₁ x v * starRingEnd ℂ (g₂ x v)) := by
  have hs := hasSum_prod_mFourierCoeff_continuous
    ⟨fun x ↦ g₂ x v, hc₂.comp (Continuous.prodMk_left v)⟩
    ⟨fun x ↦ g₁ x v, hc₁.comp (Continuous.prodMk_left v)⟩
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] at hs
  simp_rw [mul_comm (UnitAddTorus.mFourier _ _), mul_comm (starRingEnd ℂ _)] at hs; exact hs

private lemma mul_conj_eq_ofRealCLM_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = Complex.ofRealCLM (‖z‖ ^ 2) := by
  simp [mul_conj, Complex.normSq_eq_norm_sq]

private lemma lintegral_sq_torusMode_eq_phaseFourier {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam 0 nu g) (k : Fin d → ℤ) :
    (∫⁻ v : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x‖ ^ 2)) =
      ∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2) := by
  have hi1 := (memLp_torusMode_of_memGevrey hlam hnu hg k).integrable_norm_pow two_ne_zero
  have hi2 :=
    (memLp_phaseFourierTransform_of_memGevrey hlam hnu hg k).integrable_norm_pow two_ne_zero
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  have h := congr_arg Complex.re (integral_torusMode_mul_conj_eq_phaseFourier hlam hlam hnu hg hg k)
  simp_rw [mul_conj_eq_ofRealCLM_norm_sq] at h
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
    Complex.ofRealCLM.integral_comp_comm hi1, Complex.ofRealCLM.integral_comp_comm hi2] at h
  simpa using h

private lemma aemeasurable_ofReal_sq_torusMode
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (k : Fin d → ℤ) :
    AEMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x‖ ^ 2))
      volume :=
  ((integrable_torusMode_of_integrable hg k).aestronglyMeasurable.norm.aemeasurable.pow_const
    2).ennreal_ofReal

private lemma enorm_mul_conj_le_add_sq (a b : ℂ) :
    ‖a * starRingEnd ℂ b‖ₑ ≤ ENNReal.ofReal (‖a‖ ^ 2) + ENNReal.ofReal (‖b‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖a‖ - ‖b‖)])

/-- Extended $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ norm bound by `gevreySobolevENorm` at Sobolev
index $0$ for continuous Gevrey profiles with $\lambda \ge 0$ and $\nu > 0$. -/
lemma lintegral_sq_uncurry_le_gevrey {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous (Function.uncurry g)) (hg : MemGevreySobolev lam 0 nu g) :
    (∫⁻ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖Function.uncurry g p‖ ^ 2) ∂(volume.prod volume)) ≤
      gevreySobolevENorm lam 0 nu g ^ (2 : ℝ) := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  have hv : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖g x v‖ ^ 2)) =
        ∑' k : Fin d → ℤ, ENNReal.ofReal
          (‖∫ x : UnitAddTorus (Fin d), g x v * UnitAddTorus.mFourier (-k) x‖ ^ 2) := fun v ↦ by
    have hix : Integrable (fun x ↦ ‖g x v‖ ^ 2) volume :=
      ((hc.comp (Continuous.prodMk_left v)).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hix (.of_forall fun _ ↦ sq_nonneg _)]
    have hs := Complex.reCLM.hasSum (hasSum_torusMode_mul_conj hc hc v)
    simp_rw [mul_conj_eq_ofRealCLM_norm_sq] at hs
    rw [Complex.ofRealCLM.integral_comp_comm hix] at hs
    simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hs
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable]
  dsimp only [Function.uncurry]; simp_rw [hv]
  rw [lintegral_tsum (fun k ↦ aemeasurable_ofReal_sq_torusMode hg.integrable_uncurry k)]
  simp_rw [lintegral_sq_torusMode_eq_phaseFourier hlam hnu hg]
  exact tsum_lintegral_sq_phaseFourier_le_gevrey hlam g

/-- Every continuous profile in `MemGevreySobolev lam 0 nu` ($\lambda \ge 0$, $\nu > 0$) belongs
to $L^2(\mathbb{T}^d \times \mathbb{R}^d)$. -/
lemma memLp_uncurry_of_memGevrey {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous (Function.uncurry g)) (hg : MemGevreySobolev lam 0 nu g) :
    MemLp (Function.uncurry g) 2 (volume.prod volume) := by
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ⟨(hc.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (lt_of_le_of_lt (lintegral_sq_uncurry_le_gevrey hlam hnu hc hg)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg.gevreySobolevENorm_lt_top.ne))⟩

/-- Real $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ norm-squared bound by `gevreySobolevNorm` squared
at Sobolev index $0$. -/
lemma integral_sq_uncurry_le_gevreyNorm_sq {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous (Function.uncurry g)) (hg : MemGevreySobolev lam 0 nu g) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ‖Function.uncurry g p‖ ^ 2
      ∂(volume.prod volume)) ≤ gevreySobolevNorm lam 0 nu g ^ 2 := by
  have hi := (memLp_uncurry_of_memGevrey hlam hnu hc hg).integrable_norm_pow two_ne_zero
  have hle := lintegral_sq_uncurry_le_gevrey hlam hnu hc hg
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)] at hle
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (ENNReal.rpow_lt_top_of_nonneg
    (y := 2) (by positivity) hg.gevreySobolevENorm_lt_top.ne).ne).mpr hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← ENNReal.toReal_rpow,
    Real.rpow_two, ← gevreySobolevNorm_def] at hreal

/-- Joint phase-space integrability of $g_1(x, v) \overline{g_2(x, v)}$ for continuous Gevrey
profiles $g_1, g_2$ at Sobolev index $0$. -/
lemma integrable_phaseSpace_mul_conj_of_memGevrey {lam₁ lam₂ nu : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc₁ : Continuous (Function.uncurry g₁)) (hc₂ : Continuous (Function.uncurry g₂))
    (hg₁ : MemGevreySobolev lam₁ 0 nu g₁) (hg₂ : MemGevreySobolev lam₂ 0 nu g₂) :
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g₁ p.1 p.2 * starRingEnd ℂ (g₂ p.1 p.2)) (volume.prod volume) :=
  (((Complex.conjCLE.toContinuousLinearMap).comp_memLp'
    (memLp_uncurry_of_memGevrey hlam₂ hnu hc₂ hg₂)).integrable_mul
    (memLp_uncurry_of_memGevrey hlam₁ hnu hc₁ hg₁)).congr (.of_forall fun _ ↦ mul_comm _ _)

private lemma tsum_lintegral_sq_torusMode_add_lt_top {lam₁ lam₂ nu : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemGevreySobolev lam₁ 0 nu g₁) (hg₂ : MemGevreySobolev lam₂ 0 nu g₂) :
    (∑' k : Fin d → ℤ, ∫⁻ v : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x‖ ^ 2) +
      ENNReal.ofReal (‖∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x‖ ^ 2)) < ⊤ := by
  simp_rw [lintegral_add_left' (aemeasurable_ofReal_sq_torusMode hg₁.integrable_uncurry _),
    tsum_add, lintegral_sq_torusMode_eq_phaseFourier hlam₁ hnu hg₁,
    lintegral_sq_torusMode_eq_phaseFourier hlam₂ hnu hg₂]
  exact ENNReal.add_lt_top.mpr ⟨tsum_lintegral_sq_phaseFourier_lt_top hlam₁ hg₁,
    tsum_lintegral_sq_phaseFourier_lt_top hlam₂ hg₂⟩

/-- Phase-space Plancherel identity on $\mathbb{T}^d \times \mathbb{R}^d$: for continuous functions
$g_1, g_2$ in `MemGevreySobolev` at Sobolev index $0$ with $\lambda_1, \lambda_2 \ge 0$ and
$\nu > 0$, their $L^2$ inner product equals the $\ell^2(\mathbb{Z}^d) \times L^2(\mathbb{R}^d)$
inner product of their `phaseFourierTransform` coefficients. -/
theorem integral_phaseSpace_mul_conj_eq_tsum {lam₁ lam₂ nu : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc₁ : Continuous (Function.uncurry g₁)) (hc₂ : Continuous (Function.uncurry g₂))
    (hg₁ : MemGevreySobolev lam₁ 0 nu g₁) (hg₂ : MemGevreySobolev lam₂ 0 nu g₂) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        g₁ p.1 p.2 * starRingEnd ℂ (g₂ p.1 p.2) ∂(volume.prod volume)) =
      ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        phaseFourierTransform g₁ k η * starRingEnd ℂ (phaseFourierTransform g₂ k η) := by
  rw [integral_prod_symm _
    (integrable_phaseSpace_mul_conj_of_memGevrey hlam₁ hlam₂ hnu hc₁ hc₂ hg₁ hg₂)]
  simp_rw [fun v ↦ (hasSum_torusMode_mul_conj hc₁ hc₂ v).tsum_eq.symm,
    ← integral_torusMode_mul_conj_eq_phaseFourier hlam₁ hlam₂ hnu hg₁ hg₂]
  exact integral_tsum (fun k ↦ ((integrable_torusMode_of_integrable hg₁.integrable_uncurry
    k).aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable
      (integrable_torusMode_of_integrable hg₂.integrable_uncurry k).aestronglyMeasurable)))
    (lt_of_le_of_lt (tsum_le_tsum fun k ↦ lintegral_mono fun v ↦ enorm_mul_conj_le_add_sq _ _)
      (tsum_lintegral_sq_torusMode_add_lt_top hlam₁ hlam₂ hnu hg₁ hg₂)).ne

end PhaseSpacePlancherel

/-! ### Section 2: Gevrey–Sobolev Monotonicity, Closure, and Free-Streaming Phase Mixing -/

section FreeStreamingPhaseMixing

variable {d : ℕ}

private lemma rpow_add_le_add_rpow {a b nu : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hnu₀ : 0 < nu)
    (hnu₁ : nu ≤ 1) : (a + b) ^ nu ≤ a ^ nu + b ^ nu := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hnu₀.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hsum : 1 ≤ (a / (a + b)) ^ nu + (b / (a + b)) ^ nu := by
      linarith [show a / (a + b) + b / (a + b) = 1 by rw [← add_div, div_self hpos.ne'],
        Real.self_le_rpow_of_le_one (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith))
          hnu₁,
        Real.self_le_rpow_of_le_one (div_nonneg hb hpos.le) ((div_le_one hpos).mpr (by linarith))
          hnu₁]
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    exact (one_le_div (Real.rpow_pos_of_pos hpos nu)).mp hsum

private lemma gevrey_exponent_lower_bound {k : Fin d → ℤ} (hk : k ≠ 0) {t nu : ℝ}
    (ht : 0 ≤ t) (hnu₀ : 0 < nu) (hnu₁ : nu ≤ 1) (η : EuclideanSpace ℝ (Fin d)) :
    (1 + t) ^ nu ≤ (‖intModeToEuclid k‖ + ‖η + t • intModeToEuclid k‖) ^ nu +
      (‖intModeToEuclid k‖ + ‖η‖) ^ nu := by
  have hk1 : 1 ≤ ‖intModeToEuclid k‖ := by
    nlinarith [penrose_one_le_norm_intModeToEuclid hk, norm_nonneg (intModeToEuclid k)]
  have htri : t * ‖intModeToEuclid k‖ ≤ ‖η + t • intModeToEuclid k‖ + ‖η‖ := by
    have h := norm_add_le (t • intModeToEuclid k + η) (-η)
    rwa [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_of_nonneg ht, add_comm _ η] at h
  exact (Real.rpow_le_rpow (by positivity) (by nlinarith) hnu₀.le).trans
    (rpow_add_le_add_rpow (by positivity) (by positivity) hnu₀ hnu₁)

/-- Monotonicity of `gevreySobolevENorm` with respect to the Sobolev weight exponent $\mu$. -/
lemma gevreySobolevENorm_mono_mu {lam mu₁ mu₂ nu : ℝ} (hmu : mu₁ ≤ mu₂)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    gevreySobolevENorm lam mu₁ nu g ≤ gevreySobolevENorm lam mu₂ nu g := by
  rw [gevreySobolevENorm_def, gevreySobolevENorm_def]
  exact ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ lintegral_mono fun η ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [sq_nonneg ‖intModeToEuclid k‖, sq_nonneg ‖η‖]) hmu) (by positivity)))
    (by positivity)

/-- Monotonicity of `MemGevreySobolev` with respect to decreasing the Sobolev exponent $\mu$. -/
lemma memGevreySobolev_mono_mu {lam mu₁ mu₂ nu : ℝ} (hmu : mu₁ ≤ mu₂)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam mu₂ nu g) : MemGevreySobolev lam mu₁ nu g :=
  ⟨hg.integrable_uncurry,
    lt_of_le_of_lt (gevreySobolevENorm_mono_mu hmu g) hg.gevreySobolevENorm_lt_top⟩

/-- Monotonicity of `gevreySobolevNorm` in the Sobolev exponent $\mu$ on `MemGevreySobolev`. -/
lemma gevreySobolevNorm_mono_mu {lam mu₁ mu₂ nu : ℝ} (hmu : mu₁ ≤ mu₂)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam mu₂ nu g) :
    gevreySobolevNorm lam mu₁ nu g ≤ gevreySobolevNorm lam mu₂ nu g := by
  rw [gevreySobolevNorm_def, gevreySobolevNorm_def]
  exact (ENNReal.toReal_le_toReal (memGevreySobolev_mono_mu hmu hg).gevreySobolevENorm_lt_top.ne
    hg.gevreySobolevENorm_lt_top.ne).mpr (gevreySobolevENorm_mono_mu hmu g)

private lemma measurable_gevreyZeroIntegrand {lam nu : ℝ} (hnu : 0 < nu)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (k : Fin d → ℤ) :
    Measurable fun η : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal
      (‖phaseFourierTransform g k η‖ ^ 2 *
        Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu)) := by
  rw [show (fun η ↦ ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
      Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) =
      fun η ↦ ENNReal.ofReal (‖gevreyVelocityProfile lam nu g k η‖ ^ 2) from funext fun η ↦ by
    rw [gevreyVelocityProfile_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      ← Real.exp_nat_mul]; congr 1; ring_nf]
  exact (ENNReal.continuous_ofReal.comp
    ((continuous_gevreyVelocityProfile (lam := lam) hnu hg k).norm.pow 2)).measurable

/-- Closure of `MemGevreySobolev lam 0 nu` under pointwise addition for any $\nu > 0$. -/
lemma memGevreySobolev_zero_add {lam nu : ℝ} (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemGevreySobolev lam 0 nu g₁) (hg₂ : MemGevreySobolev lam 0 nu g₂) :
    MemGevreySobolev lam 0 nu (fun x v ↦ g₁ x v + g₂ x v) := by
  have hint : Integrable (Function.uncurry (fun x v ↦ g₁ x v + g₂ x v)) (volume.prod volume) :=
    hg₁.integrable_uncurry.add hg₂.integrable_uncurry
  refine ⟨hint, ?_⟩
  have hadd : ∀ k η, phaseFourierTransform (fun x v ↦ g₁ x v + g₂ x v) k η =
      phaseFourierTransform g₁ k η + phaseFourierTransform g₂ k η := fun k η ↦ by
    rw [phaseFourierTransform_def, phaseFourierTransform_def, phaseFourierTransform_def,
      ← integral_prod _ (integrable_phaseFourierIntegrand hint k η),
      ← integral_prod _ (integrable_phaseFourierIntegrand hg₁.integrable_uncurry k η),
      ← integral_prod _ (integrable_phaseFourierIntegrand hg₂.integrable_uncurry k η),
      ← integral_add (integrable_phaseFourierIntegrand hg₁.integrable_uncurry k η)
        (integrable_phaseFourierIntegrand hg₂.integrable_uncurry k η)]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  let F : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) → (Fin d → ℤ) →
      EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun g k η ↦ ENNReal.ofReal
    (‖phaseFourierTransform g k η‖ ^ 2 * Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))
  have hle : ∀ k, (∫⁻ η, F (fun x v ↦ g₁ x v + g₂ x v) k η) ≤
      2 * (∫⁻ η, F g₁ k η) + 2 * (∫⁻ η, F g₂ k η) := fun k ↦ by
    have hm1 := measurable_gevreyZeroIntegrand (lam := lam) hnu hg₁.integrable_uncurry k
    have hm2 := measurable_gevreyZeroIntegrand (lam := lam) hnu hg₂.integrable_uncurry k
    rw [← lintegral_const_mul 2 hm1, ← lintegral_const_mul 2 hm2,
      ← lintegral_add_left (hm1.const_mul 2)]
    refine lintegral_mono fun η ↦ ?_; dsimp only [F]
    rw [hadd k η, two_mul (ENNReal.ofReal _), two_mul (ENNReal.ofReal _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (by
      have hsq : ‖phaseFourierTransform g₁ k η + phaseFourierTransform g₂ k η‖ ^ 2 ≤
          2 * ‖phaseFourierTransform g₁ k η‖ ^ 2 + 2 * ‖phaseFourierTransform g₂ k η‖ ^ 2 := by
        nlinarith [norm_add_le (phaseFourierTransform g₁ k η) (phaseFourierTransform g₂ k η),
          norm_nonneg (phaseFourierTransform g₁ k η + phaseFourierTransform g₂ k η),
          sq_nonneg (‖phaseFourierTransform g₁ k η‖ - ‖phaseFourierTransform g₂ k η‖)]
      linarith [mul_le_mul_of_nonneg_right hsq
        (Real.exp_nonneg (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))])
  rw [gevreySobolevENorm_def]; simp only [Real.rpow_zero, mul_one]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lt_of_le_of_lt (tsum_le_tsum hle) ?_).ne)
  simp only [tsum_add, ENNReal.tsum_mul_left]
  have hfin : ∀ {g}, MemGevreySobolev lam 0 nu g → (∑' k, ∫⁻ η, F g k η) < ⊤ := fun hg ↦ by
    have h := ENNReal.rpow_lt_top_of_nonneg (y := 2) (by positivity) hg.gevreySobolevENorm_lt_top.ne
    rw [gevreySobolevENorm_def] at h
    simpa only [Real.rpow_zero, mul_one, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one] using h
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (hfin hg₁),
    ENNReal.mul_lt_top (by simp) (hfin hg₂)⟩

private lemma uncurry_freeStreaming_eq
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) :
    Function.uncurry (freeStreaming g t) = Function.uncurry g ∘ torusShearMeasurableEquiv (-t) := by
  ext ⟨x, v⟩; simp [torusShearMeasurableEquiv_apply, freeStreaming_apply, sub_eq_add_neg, neg_smul]

/-- Uniform $L^2$ Cauchy–Schwarz bound for the phase-space pairing of `freeStreaming` against a
continuous test profile $\varphi$ via their `gevreySobolevNorm` values at Sobolev index $0$. -/
lemma norm_integral_freeStreaming_mul_conj_le {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 < nu)
    {g φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcg : Continuous (Function.uncurry g)) (hcφ : Continuous (Function.uncurry φ))
    (hg : MemGevreySobolev lam 0 nu g) (hφ : MemGevreySobolev lam 0 nu φ) (t : ℝ) :
    ‖∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        freeStreaming g t p.1 p.2 * starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume)‖ ≤
      gevreySobolevNorm lam 0 nu g * gevreySobolevNorm lam 0 nu φ := by
  have hm_fs : MemLp (Function.uncurry (freeStreaming g t)) (ENNReal.ofReal 2)
      (volume.prod volume) := by
    rw [ENNReal.ofReal_ofNat, uncurry_freeStreaming_eq]
    exact (memLp_uncurry_of_memGevrey hlam hnu hcg hg).comp_measurePreserving
      (measurePreserving_torusShear (-t))
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖freeStreaming g t p.1 p.2 * starRingEnd ℂ (φ p.1 p.2)‖) =
      fun p ↦ ‖Function.uncurry (freeStreaming g t) p‖ * ‖Function.uncurry φ p‖ from
    funext fun p ↦ by simp [Function.uncurry]]
  refine (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hm_fs
    (by rw [ENNReal.ofReal_ofNat]; exact memLp_uncurry_of_memGevrey hlam hnu hcφ hφ)).trans ?_
  simp_rw [Real.rpow_two]
  rw [show (∫ p, ‖Function.uncurry (freeStreaming g t) p‖ ^ 2 ∂(volume.prod volume)) =
      ∫ p, ‖Function.uncurry g p‖ ^ 2 ∂(volume.prod volume) by
    simp_rw [uncurry_freeStreaming_eq]
    exact (measurePreserving_torusShear (-t)).integral_comp'
      (g := fun q ↦ ‖Function.uncurry g q‖ ^ 2)]
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b ^ 2 → a ^ (1 / 2 : ℝ) ≤ b := fun {a b} ha hb h ↦
    (Real.rpow_le_rpow ha h (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; norm_num)
  exact mul_le_mul (hsq (integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg
      (integral_sq_uncurry_le_gevreyNorm_sq hlam hnu hcg hg))
    (hsq (integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg
      (integral_sq_uncurry_le_gevreyNorm_sq hlam hnu hcφ hφ))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) ENNReal.toReal_nonneg

private lemma tsum_mul_rpow_half_le {ι : Type*} [Countable ι] (a b : ι → ℝ≥0∞) :
    (∑' i, (a i) ^ (1 / 2 : ℝ) * (b i) ^ (1 / 2 : ℝ)) ≤
      (∑' i, a i) ^ (1 / 2 : ℝ) * (∑' i, b i) ^ (1 / 2 : ℝ) := by
  let : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two (f := fun i ↦ (a i) ^ (1 / 2 : ℝ))
    (g := fun i ↦ (b i) ^ (1 / 2 : ℝ))
    (Measurable.aemeasurable fun _ _ ↦ trivial) (Measurable.aemeasurable fun _ _ ↦ trivial)
  simpa only [Pi.mul_apply, lintegral_count, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] using h

/-- `freeStreaming` maps `MemGevreySobolev lam 0 nu` ($\lambda \ge 0$) into
`MemGevreySobolev 0 0 nu` at every time $t \in \mathbb{R}$. -/
lemma memGevreySobolev_zero_freeStreaming {lam nu : ℝ} (hlam : 0 ≤ lam)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemGevreySobolev lam 0 nu g) (t : ℝ) :
    MemGevreySobolev 0 0 nu (freeStreaming g t) := by
  refine ⟨by rw [uncurry_freeStreaming_eq]
             exact (measurePreserving_torusShear (-t)).integrable_comp_of_integrable
               hg.integrable_uncurry, ?_⟩
  rw [gevreySobolevENorm_def]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.rpow_zero]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hshift : ∀ k, (∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform (freeStreaming g t) k η‖ ^ 2)) =
      ∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2) := fun k ↦ by
    simp_rw [phaseFourierTransform_freeStreaming hg.integrable_uncurry t k]
    exact lintegral_add_right_eq_self
      (fun η ↦ ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2)) (t • intModeToEuclid k)
  simp_rw [hshift]; exact (tsum_lintegral_sq_phaseFourier_lt_top hlam hg).ne

private lemma ofReal_gevreyVelocityProfile_sq (lam nu : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ‖gevreyVelocityProfile lam nu h k ξ‖ ^ (2 : ℝ) =
      ENNReal.ofReal (‖phaseFourierTransform h k ξ‖ ^ 2 *
        Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖ξ‖) ^ nu)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), Real.rpow_two]
  congr 1; rw [gevreyVelocityProfile_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; push_cast; ring

private lemma lintegral_mode_freeStreaming_le {lam nu : ℝ}
    (hlam : 0 ≤ lam) (hnu₀ : 0 < nu) (hnu₁ : nu ≤ 1)
    {g φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable (Function.uncurry g) (volume.prod volume))
    (hφ : Integrable (Function.uncurry φ) (volume.prod volume))
    {t : ℝ} (ht : 0 ≤ t) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ‖phaseFourierTransform g k (η + t • intModeToEuclid k) *
          starRingEnd ℂ (phaseFourierTransform φ k η)‖) ≤
      ENNReal.ofReal (Real.exp (-lam * (1 + t) ^ nu)) *
        ((∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) ^ (1 / 2 : ℝ) *
         (∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform φ k η‖ ^ 2 *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) ^ (1 / 2 : ℝ)) := by
  let A : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal ‖gevreyVelocityProfile lam nu g k (η + t • intModeToEuclid k)‖
  let B : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal ‖gevreyVelocityProfile lam nu φ k η‖
  refine (lintegral_mono (g := fun η ↦ ENNReal.ofReal (Real.exp (-lam * (1 + t) ^ nu)) *
      (A η * B η)) fun η ↦ ?_).trans ?_
  · dsimp only [A, B]
    rw [gevreyVelocityProfile_apply, gevreyVelocityProfile_apply,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, RCLike.norm_conj, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : 1 ≤ Real.exp (-lam * (1 + t) ^ nu) *
        Real.exp (lam * (‖intModeToEuclid k‖ + ‖η + t • intModeToEuclid k‖) ^ nu) *
        Real.exp (lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left (gevrey_exponent_lower_bound hk ht hnu₀ hnu₁ η) hlam])
    exact (le_mul_of_one_le_left (by positivity) hexp).trans_eq (by ring)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two (f := A) (g := B)
      (ENNReal.continuous_ofReal.comp ((continuous_gevreyVelocityProfile hnu₀ hg k).comp
        (continuous_id.add continuous_const)).norm).aemeasurable
      (ENNReal.continuous_ofReal.comp
        (continuous_gevreyVelocityProfile hnu₀ hφ k).norm).aemeasurable).trans_eq ?_
    dsimp only [A, B]
    simp_rw [ofReal_gevreyVelocityProfile_sq lam nu g k, ofReal_gevreyVelocityProfile_sq lam nu φ k]
    rw [lintegral_add_right_eq_self (fun η ↦ ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
      Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) (t • intModeToEuclid k)]

private lemma phaseFourier_zero_inner_eq_spatial_mean
    {g φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcφ : Continuous (Function.uncurry φ))
    (hg : MemGevreySobolev 0 0 1 g) (hφ : MemGevreySobolev 0 0 1 φ) :
    (∫ η : EuclideanSpace ℝ (Fin d), phaseFourierTransform g 0 η *
        starRingEnd ℂ (phaseFourierTransform φ 0 η)) =
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ y : UnitAddTorus (Fin d), g y p.2) * starRingEnd ℂ (φ p.1 p.2)
          ∂(volume.prod volume) := by
  rw [← integral_torusMode_mul_conj_eq_phaseFourier (le_refl 0) (le_refl 0) zero_lt_one hg hφ 0]
  have hm_mean : MemLp (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin d), g x p.2) 2 (volume.prod volume) :=
    (memLp_torusMode_of_memGevrey (le_refl 0) zero_lt_one hg 0).comp_snd volume
      |>.ae_eq (.of_forall fun p ↦ by simp [UnitAddTorus.mFourier_zero])
  have hmean : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (∫ y : UnitAddTorus (Fin d), g y p.2) * starRingEnd ℂ (φ p.1 p.2)) (volume.prod volume) :=
    (((Complex.conjCLE.toContinuousLinearMap).comp_memLp'
      (memLp_uncurry_of_memGevrey (le_refl 0) zero_lt_one hcφ hφ)).integrable_mul hm_mean).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  rw [integral_prod_symm _ hmean]
  refine integral_congr_ae (hφ.integrable_uncurry.prod_left_ae.mono fun v _ ↦ ?_)
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one,
    integral_const_mul, integral_conj]

private lemma summable_phaseFourier_inner {lam₁ lam₂ nu : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hnu : 0 < nu)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemGevreySobolev lam₁ 0 nu g₁) (hg₂ : MemGevreySobolev lam₂ 0 nu g₂) :
    Summable fun k : Fin d → ℤ ↦ ∫ η : EuclideanSpace ℝ (Fin d),
      phaseFourierTransform g₁ k η * starRingEnd ℂ (phaseFourierTransform g₂ k η) := by
  simp_rw [← integral_torusMode_mul_conj_eq_phaseFourier hlam₁ hlam₂ hnu hg₁ hg₂]
  refine Summable.of_norm_bounded (g := fun k ↦ (∫⁻ v, ENNReal.ofReal
      (‖∫ x, g₁ x v * UnitAddTorus.mFourier (-k) x‖ ^ 2) +
    ENNReal.ofReal (‖∫ x, g₂ x v * UnitAddTorus.mFourier (-k) x‖ ^ 2)).toReal)
    (ENNReal.summable_toReal (tsum_lintegral_sq_torusMode_add_lt_top hlam₁ hlam₂ hnu hg₁ hg₂).ne)
    fun k ↦ ?_
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  refine ENNReal.toReal_mono ?_ ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun _ ↦ enorm_mul_conj_le_add_sq _ _))
  rw [lintegral_add_left' (aemeasurable_ofReal_sq_torusMode hg₁.integrable_uncurry k)]
  have f1 := (memLp_torusMode_of_memGevrey hlam₁ hnu hg₁ k).integrable_norm_pow two_ne_zero |>.2
  have f2 := (memLp_torusMode_of_memGevrey hlam₂ hnu hg₂ k).integrable_norm_pow two_ne_zero |>.2
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)] at f1 f2
  exact (ENNReal.add_lt_top.mpr ⟨f1, f2⟩).ne

/-- Dropping a non-negative Gevrey weight embeds `MemGevreySobolev lam 0 nu` into
`MemGevreySobolev 0 0 1`. -/
lemma memGevreySobolev_zero_one {lam nu : ℝ} (hlam : 0 ≤ lam)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemGevreySobolev lam 0 nu g) :
    MemGevreySobolev 0 0 1 g := by
  refine ⟨hg.integrable_uncurry, ?_⟩
  rw [gevreySobolevENorm_def]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.rpow_zero]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (tsum_lintegral_sq_phaseFourier_lt_top hlam hg).ne

/-- Quantitative weak phase-space mixing for free streaming: for continuous $g, \varphi \in
\mathcal{F}^{\lambda, 0; \nu}(\mathbb{T}^d \times \mathbb{R}^d)$ with $\lambda \ge 0$ and
$0 < \nu \le 1$, the $L^2$ pairing of $(x, v) \mapsto g(x - t v, v)$ against $\varphi$ converges to
the spatial-average pairing at rate $\exp(-\lambda (1 + t)^\nu)$ for $t \ge 0$. -/
theorem norm_integral_freeStreaming_sub_mean_le {lam nu : ℝ}
    (hlam : 0 ≤ lam) (hnu₀ : 0 < nu) (hnu₁ : nu ≤ 1)
    {g φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcg : Continuous (Function.uncurry g)) (hcφ : Continuous (Function.uncurry φ))
    (hg : MemGevreySobolev lam 0 nu g) (hφ : MemGevreySobolev lam 0 nu φ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        freeStreaming g t p.1 p.2 * starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume)) -
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ y : UnitAddTorus (Fin d), g y p.2) * starRingEnd ℂ (φ p.1 p.2)
          ∂(volume.prod volume)‖ ≤
      gevreySobolevNorm lam 0 nu g * gevreySobolevNorm lam 0 nu φ *
        Real.exp (-lam * (1 + t) ^ nu) := by
  have hfs := memGevreySobolev_zero_freeStreaming hlam hg t
  have hcfs : Continuous (Function.uncurry (freeStreaming g t)) := by
    rw [show Function.uncurry (freeStreaming g t) = fun p ↦
        Function.uncurry g (p.1 - toUnitAddTorus (t • p.2), p.2) from
      funext fun ⟨x, v⟩ ↦ freeStreaming_apply g t x v]; fun_prop
  rw [integral_phaseSpace_mul_conj_eq_tsum (le_refl 0) hlam hnu₀ hcfs hcφ hfs hφ,
    ← phaseFourier_zero_inner_eq_spatial_mean hcφ (memGevreySobolev_zero_one hlam hg)
      (memGevreySobolev_zero_one hlam hφ)]
  let c : (Fin d → ℤ) → ℂ := fun k ↦
    ∫ η, phaseFourierTransform (freeStreaming g t) k η * starRingEnd ℂ (phaseFourierTransform φ k η)
  have hc : Summable c := summable_phaseFourier_inner (le_refl 0) hlam hnu₀ hfs hφ
  have hc_ite : Summable (fun k ↦ ‖if k = (0 : Fin d → ℤ) then 0 else c k‖) :=
    hc.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
  rw [show (∑' k, c k) = c 0 + ∑' k, if k = 0 then 0 else c k from hc.tsum_eq_add_tsum_ite 0,
    show c 0 = ∫ η, phaseFourierTransform g 0 η * starRingEnd ℂ (phaseFourierTransform φ 0 η) by
      simp [c, phaseFourierTransform_freeStreaming hg.integrable_uncurry], add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hc_ite).trans ?_
  rw [gevreySobolevNorm_def, gevreySobolevNorm_def,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (Real.exp_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc_ite]
  refine (tsum_le_tsum (g := fun k ↦
      ENNReal.ofReal (Real.exp (-lam * (1 + t) ^ nu)) *
        ((∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform g k η‖ ^ 2 *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) ^ (1 / 2 : ℝ) *
         (∫⁻ η, ENNReal.ofReal (‖phaseFourierTransform φ k η‖ ^ 2 *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu))) ^ (1 / 2 : ℝ)))
      fun k ↦ ?_).trans ?_
  · by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, ofReal_norm]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [← ofReal_norm, phaseFourierTransform_freeStreaming hg.integrable_uncurry]
      exact lintegral_mode_freeStreaming_le hlam hnu₀ hnu₁ hg.integrable_uncurry
        hφ.integrable_uncurry ht hk
  · rw [ENNReal.tsum_mul_left,
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_comm]
    gcongr; refine (tsum_mul_rpow_half_le _ _).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hg.gevreySobolevENorm_lt_top.ne,
      ENNReal.ofReal_toReal hφ.gevreySobolevENorm_lt_top.ne]
    simp [gevreySobolevENorm_def, Real.rpow_zero]

end FreeStreamingPhaseMixing

/-! ### Section 3: Electrostatic Field Regularity and Spatial Lipschitz Bounds -/

section ElectricFieldRegularity

open Set Metric Filter
open scoped NNReal Topology

variable {d : ℕ}

private lemma summable_inv_one_add_intMode_sq_pow (d : ℕ) :
    Summable fun k : Fin d → ℤ ↦ ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr one_lt_two)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by
        rw [Real.rpow_two]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
  have h1d : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ :=
    Summable.of_nat_of_neg (by simpa using hnat) (by simpa using hnat)
  have hprod : ∀ m : ℕ, Summable fun k : Fin m → ℤ ↦ ∏ i : Fin m, (1 + (k i : ℝ) ^ 2)⁻¹ := by
    intro m; induction m with
    | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
    | succ m ih =>
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ ℤ).summable_iff]
      exact (h1d.mul_of_nonneg ih (fun _ ↦ by positivity)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).congr
        fun p ↦ by simp [Fin.prod_univ_succ]; ring
  refine (hprod d).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) ?_
  have hle : ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ≤ ∏ _i : Fin d, (1 + ‖intModeToEuclid k‖ ^ 2) := by
    simp_rw [← sq_abs (k _ : ℝ)]; gcongr with i
    exact (PiLp.norm_apply_le (intModeToEuclid k) i).trans_eq' (by simp [intModeToEuclid_apply])
  simpa using hle

private lemma integrable_mFourier_mul_vlasov
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (t : ℝ) (k : Fin d → ℤ) :
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      UnitAddTorus.mFourier (-k) p.1 * (f t p.1 p.2 : ℂ)) (volume.prod volume) := by
  refine (hf.integrable_uncurry t).mono' (((UnitAddTorus.mFourier (-k)).continuous.comp
    continuous_fst).aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hf.integrable_uncurry t).aestronglyMeasurable)) (.of_forall fun p ↦ ?_)
  have h1 : ‖UnitAddTorus.mFourier (-k) p.1‖ = 1 := by simp [UnitAddTorus.mFourier]
  simp [Function.uncurry, h1, abs_of_nonneg (hf.nonneg t p.1 p.2)]

private lemma integral_vlasovChargeFluctuation_mode_eq
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (t : ℝ) (k : Fin d → ℤ) :
    torusSpatialMode (vlasovChargeFluctuation f t) k =
      (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        UnitAddTorus.mFourier (-k) p.1 * (f t p.1 p.2 : ℂ) ∂(volume.prod volume)) -
      ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x := by
  simp only [torusSpatialMode_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    vlasovChargeFluctuation_def, vlasovSpatialDensity_def, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_one, mul_sub, mul_one]
  have hi1 := integrable_mFourier_mul_vlasov hf t k
  have hrow : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x * Complex.ofRealCLM (∫ v, f t x v) =
        ∫ v : EuclideanSpace ℝ (Fin d), UnitAddTorus.mFourier (-k) x * (f t x v : ℂ) := fun x ↦ by
    rw [integral_const_mul, ← Complex.ofRealCLM.integral_comp_comm (hf.integrable_vel t x)]; rfl
  simp only [← Complex.ofRealCLM_apply, hrow]; simp only [Complex.ofRealCLM_apply]
  rw [integral_sub hi1.integral_prod_left (Continuous.integrable_of_hasCompactSupport
    (UnitAddTorus.mFourier (-k)).continuous (.of_compactSpace _)), integral_prod _ hi1]

private lemma norm_setIntegral_mFourier_compl_le
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) {B : ℝ}
    (hmom : ∀ t, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * f t p.1 p.2) (volume.prod volume))
    (hmom_le : ∀ t, (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * f t p.1 p.2 ∂(volume.prod volume)) ≤ B)
    (k : Fin d → ℤ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖∫ p in (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        UnitAddTorus.mFourier (-k) p.1 * (f t p.1 p.2 : ℂ) ∂(volume.prod volume)‖ ≤
      (R ^ 2)⁻¹ * B := by
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (integrable_mFourier_mul_vlasov hf t k).norm.integrableOn
    ((hmom t).const_mul (R ^ 2)⁻¹).integrableOn
    (MeasurableSet.univ.prod measurableSet_closedBall).compl fun p hp ↦ ?_).trans ?_)
  · have hvR : R < ‖p.2‖ := by simpa [mem_closedBall, dist_zero_right] using hp
    have h1 : ‖UnitAddTorus.mFourier (-k) p.1‖ = 1 := by simp [UnitAddTorus.mFourier]
    rw [norm_mul, h1, one_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg t p.1 p.2),
      ← mul_assoc]
    exact le_mul_of_one_le_left (hf.nonneg t p.1 p.2)
      ((le_inv_mul_iff₀ (sq_pos_of_pos hR)).mpr (by nlinarith))
  · rw [integral_const_mul]; gcongr
    exact (setIntegral_le_integral (hmom t)
      (.of_forall fun p ↦ mul_nonneg (sq_nonneg _) (hf.nonneg t p.1 p.2))).trans (hmom_le t)

private lemma continuous_setIntegral_mFourier_closedBall
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous (fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v))
    (k : Fin d → ℤ) (R : ℝ) :
    Continuous fun t : ℝ ↦ ∫ p in univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      UnitAddTorus.mFourier (-k) p.1 * (f t p.1 p.2 : ℂ) ∂(volume.prod volume) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let G : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ :=
    fun ⟨t, x, v⟩ ↦ UnitAddTorus.mFourier (-k) x * (f t x v : ℂ)
  have hGc : Continuous G :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp (continuous_fst.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp hcont)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)))
      |>.exists_bound_of_continuousOn hGc.continuousOn
  have hfin : (volume.prod volume)
      ((univ : Set (UnitAddTorus (Fin d))) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top (volume : Measure (UnitAddTorus (Fin d))) univ)
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top
  exact (continuousOn_of_dominated
      (fun t _ ↦ (hGc.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_closedBall)).mono
        fun p hp ↦ hM (t, p) ⟨ht, hp⟩)
      (integrableOn_const (hs := hfin.ne))
      (.of_forall fun p ↦ (hGc.comp (Continuous.prodMk_left p)).continuousOn)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private lemma continuous_torusSpatialMode_vlasovChargeFluctuation
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f)
    (hcont : Continuous (fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hmom : ∀ t, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * f t p.1 p.2) (volume.prod volume))
    (hmom_le : ∀ t, (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * f t p.1 p.2 ∂(volume.prod volume)) ≤ B)
    (k : Fin d → ℤ) :
    Continuous fun t : ℝ ↦ torusSpatialMode (vlasovChargeFluctuation f t) k := by
  simp_rw [integral_vlasovChargeFluctuation_mode_eq hf _ k]
  refine Continuous.sub ?_ continuous_const
  refine TendstoUniformly.continuous (p := atTop) (F := fun (n : ℕ) (t : ℝ) ↦
      ∫ p in univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1),
        UnitAddTorus.mFourier (-k) p.1 * (f t p.1 p.2 : ℂ) ∂(volume.prod volume)) ?_
    (Frequently.of_forall fun n : ℕ ↦
      continuous_setIntegral_mFourier_closedBall hcont k ((n : ℝ) + 1))
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (B / ε))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn t
  rw [dist_eq_norm, ← integral_add_compl (MeasurableSet.univ.prod measurableSet_closedBall)
    (integrable_mFourier_mul_vlasov hf t k), add_sub_cancel_left]
  refine (norm_setIntegral_mFourier_compl_le hf hmom hmom_le k (by positivity) t).trans_lt ?_
  have hsq : B / ε < ((n : ℝ) + 1) ^ 2 := (Real.sq_sqrt (div_nonneg hB0 hε.le)).symm.trans_lt
    (sq_lt_sq' (by linarith [Real.sqrt_nonneg (B / ε)])
      (by linarith [(by exact_mod_cast hn : (N : ℝ) ≤ n)]))
  rw [div_lt_iff₀ hε] at hsq
  exact (inv_mul_lt_iff₀ (by positivity)).mpr (by linarith)

private lemma norm_mFourier_toUnitAddTorus_sub_le (k : Fin d → ℤ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖UnitAddTorus.mFourier k (toUnitAddTorus x) - UnitAddTorus.mFourier k (toUnitAddTorus y)‖ ≤
      2 * Real.pi * ‖intModeToEuclid k‖ * ‖x - y‖ := by
  have heq : ∀ w : EuclideanSpace ℝ (Fin d), UnitAddTorus.mFourier k (toUnitAddTorus w) =
      Complex.exp ((2 * Real.pi * inner ℝ (intModeToEuclid k) w : ℝ) * Complex.I) := fun w ↦ by
    have h := mFourier_neg_toUnitAddTorus (-k) w
    have hneg : intModeToEuclid (-k) = -intModeToEuclid k := by
      ext i; simp [intModeToEuclid_apply]
    rw [neg_neg, hneg, inner_neg_left, Complex.ofReal_neg] at h
    exact h.trans (by congr 1; push_cast; ring)
  rw [heq x, heq y]
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
    (f' := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I)
    (fun s _ ↦ (((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp.congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun s _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    convex_univ (mem_univ _) (mem_univ _)).trans ?_
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [one_mul, Real.norm_eq_abs, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg h2pi]
  linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (intModeToEuclid k) (x - y)) h2pi]

private lemma norm_vecSobolev_mode_le {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : ℕ} (hmem : LandauDampingMemVecSobolev (2 * (m : ℝ) + 2) E) {BE : ℝ} (hBE0 : 0 ≤ BE)
    (hBE : landauDampingVecSobolevNorm (2 * (m : ℝ) + 2) E ≤ BE) (i : Fin d) (k : Fin d → ℤ) :
    ‖torusSpatialMode (fun x ↦ E x i) k‖ ≤
      BE * ((1 + ‖intModeToEuclid k‖ ^ 2) ^ (m + 1))⁻¹ := by
  let g : (Fin d → ℤ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
    ((1 + ‖intModeToEuclid q‖ ^ 2) ^ (2 * (m : ℝ) + 2) *
      ∑ j : Fin d, ‖torusSpatialMode (fun x ↦ E x j) q‖ ^ 2)
  have hen_lt : (∑' q, g q) ≠ ⊤ := fun htop ↦ by
    have hlt := hmem.enorm_lt_top
    rw [landauDampingVecSobolevENorm_apply, show (∑' q, _) = ∑' q, g q from rfl, htop,
      ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hsingle : ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ (2 * (m : ℝ) + 2) *
      ‖torusSpatialMode (fun x ↦ E x i) k‖ ^ 2) ≤ ENNReal.ofReal (BE ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : Fin d ↦ ‖torusSpatialMode (fun x ↦ E x j) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (by positivity))).trans
      ((le_tsum g k).trans ?_)
    rw [← ENNReal.toReal_le_toReal hen_lt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sq_nonneg BE)]
    rw [landauDampingVecSobolevNorm_apply, landauDampingVecSobolevENorm_apply] at hBE
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hBE 2
    rwa [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg BE)).mp hsingle
  rw [show (1 + ‖intModeToEuclid k‖ ^ 2) ^ (2 * (m : ℝ) + 2) =
      ((1 + ‖intModeToEuclid k‖ ^ 2) ^ (m + 1)) ^ 2 by
    rw [show 2 * (m : ℝ) + 2 = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      mul_comm, pow_mul], ← mul_pow] at hreal
  exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith [(abs_le_of_sq_le_sq' hreal hBE0).2])

private lemma norm_vecSobolev_mode_le_d {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmem : LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) E) {BE : ℝ} (hBE0 : 0 ≤ BE)
    (hBE : landauDampingVecSobolevNorm (2 * (d : ℝ) + 2) E ≤ BE) (i : Fin d) (k : Fin d → ℤ) :
    ‖torusSpatialMode (fun x ↦ E x i) k‖ ≤ BE * ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹ :=
  (norm_vecSobolev_mode_le hmem hBE0 hBE i k).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [sq_nonneg ‖intModeToEuclid k‖]) (Nat.le_succ d))) hBE0)

private lemma hasSum_vlasovElectricField_apply
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) {BE : ℝ} (hBE0 : 0 ≤ BE) (t : ℝ)
    (hmem : LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) (vlasovElectricField f t))
    (hBE : landauDampingVecSobolevNorm (2 * (d : ℝ) + 2) (vlasovElectricField f t) ≤ BE)
    (i : Fin d) (x : UnitAddTorus (Fin d)) :
    HasSum (fun k : Fin d → ℤ ↦
      (torusSpatialMode (fun y ↦ vlasovElectricField f t y i) k * UnitAddTorus.mFourier k x).re)
      (vlasovElectricField f t x i) := by
  have hcE : Continuous (fun y : UnitAddTorus (Fin d) ↦ (vlasovElectricField f t y i : ℂ)) := by
    have heq : (fun y : UnitAddTorus (Fin d) ↦ vlasovElectricField f t y i) =
        fun y ↦ -torusFDeriv (vlasovElectricPotential f t) y (EuclideanSpace.single i 1) :=
      funext fun y ↦ by rw [vlasovElectricField_def, PiLp.neg_apply, unitTorusGrad_apply]
    exact Complex.continuous_ofReal.comp (heq ▸ (landauDamping_continuous_torusFDeriv
      (fun x₀ ↦ (hf.contDiff_vlasovElectricPotential t x₀).of_le one_le_two) _).neg)
  let gC : C(UnitAddTorus (Fin d), ℂ) := ⟨fun y ↦ (vlasovElectricField f t y i : ℂ), hcE⟩
  have hsum : Summable (UnitAddTorus.mFourierCoeff gC) :=
    Summable.of_norm_bounded ((summable_inv_one_add_intMode_sq_pow d).mul_left BE)
      fun k ↦ norm_vecSobolev_mode_le_d hmem hBE0 hBE i k
  simpa [gC, torusSpatialMode_def, smul_eq_mul] using
    Complex.reCLM.hasSum (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum x)

/-- Joint space-time continuity of `vlasovElectricField` for a continuous classical Vlasov–Poisson
solution with uniformly bounded second velocity moment and uniform $H^{2d + 2}(\mathbb{T}^d)$
electric-field control. -/
lemma continuous_vlasovElectricField_uncurry
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f)
    (hcont : Continuous (fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v))
    {Bm BE : ℝ} (hBm0 : 0 ≤ Bm) (hBE0 : 0 ≤ BE)
    (hmom : ∀ t, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * f t p.1 p.2) (volume.prod volume))
    (hmom_le : ∀ t, (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * f t p.1 p.2 ∂(volume.prod volume)) ≤ Bm)
    (hmem : ∀ t, LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) (vlasovElectricField f t))
    (hBE : ∀ t, landauDampingVecSobolevNorm (2 * (d : ℝ) + 2) (vlasovElectricField f t) ≤ BE) :
    Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦ vlasovElectricField f q.1 q.2 := by
  suffices hc : Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦
      (vlasovElectricField f q.1 q.2).ofLp from
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous.comp hc
  rw [continuous_pi_iff]; intro i
  simp_rw [fun q : ℝ × UnitAddTorus (Fin d) ↦
    (hasSum_vlasovElectricField_apply hf hBE0 q.1 (hmem q.1) (hBE q.1) i q.2).tsum_eq.symm]
  refine continuous_tsum (fun k ↦ Complex.continuous_re.comp ((by
    simp_rw [electricEnergy_mFourierCoeff_vlasovElectricField hf _ i k]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact continuous_const.mul ((continuous_torusSpatialMode_vlasovChargeFluctuation
        hf hcont hBm0 hmom hmom_le k).comp continuous_fst) :
    Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦
      torusSpatialMode (fun y ↦ vlasovElectricField f q.1 y i) k).mul
      ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)))
    ((summable_inv_one_add_intMode_sq_pow d).mul_left BE) fun k q ↦ ?_
  rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
  have h1 : ‖UnitAddTorus.mFourier k q.2‖ = 1 := by simp [UnitAddTorus.mFourier]
  rw [norm_mul, h1, mul_one]; exact norm_vecSobolev_mode_le_d (hmem q.1) hBE0 (hBE q.1) i k

private lemma mFourier_apply_add (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma euclidean_norm_le_sqrt_mul {w : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hcoord : ∀ i : Fin d, ‖w i‖ ≤ M) : ‖w‖ ≤ Real.sqrt d * M := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

/-- Pointwise spatial $L^\infty$ bound on `vlasovElectricField` from $H^{2d + 2}(\mathbb{T}^d)$
Sobolev control. -/
lemma norm_vlasovElectricField_le
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) {BE : ℝ} (hBE0 : 0 ≤ BE) (t : ℝ)
    (hmem : LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) (vlasovElectricField f t))
    (hBE : landauDampingVecSobolevNorm (2 * (d : ℝ) + 2) (vlasovElectricField f t) ≤ BE)
    (x : UnitAddTorus (Fin d)) :
    ‖vlasovElectricField f t x‖ ≤
      Real.sqrt d * (BE * ∑' k : Fin d → ℤ, ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹) := by
  have hs := (summable_inv_one_add_intMode_sq_pow d).mul_left BE
  refine euclidean_norm_le_sqrt_mul (mul_nonneg hBE0 (tsum_nonneg fun _ ↦ by positivity)) fun i ↦ ?_
  have hbd : ∀ k : Fin d → ℤ, ‖(torusSpatialMode (fun y ↦ vlasovElectricField f t y i) k *
      UnitAddTorus.mFourier k x).re‖ ≤ BE * ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹ := fun k ↦ by
    rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
    have h1 : ‖UnitAddTorus.mFourier k x‖ = 1 := by simp [UnitAddTorus.mFourier]
    rw [norm_mul, h1, mul_one]; exact norm_vecSobolev_mode_le_d hmem hBE0 hBE i k
  have hsn := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [← (hasSum_vlasovElectricField_apply hf hBE0 t hmem hBE i x).tsum_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hbd hsn hs)

/-- Uniform spatial Lipschitz bound on lifted coordinates of `vlasovElectricField` from
$H^{2d + 2}(\mathbb{T}^d)$ Sobolev control. -/
lemma norm_vlasovElectricField_sub_le
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) {BE : ℝ} (hBE0 : 0 ≤ BE) (t : ℝ)
    (hmem : LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) (vlasovElectricField f t))
    (hBE : landauDampingVecSobolevNorm (2 * (d : ℝ) + 2) (vlasovElectricField f t) ≤ BE)
    (x₀ : UnitAddTorus (Fin d)) (u w : EuclideanSpace ℝ (Fin d)) :
    ‖vlasovElectricField f t (x₀ + toUnitAddTorus u) -
        vlasovElectricField f t (x₀ + toUnitAddTorus w)‖ ≤
      (Real.sqrt d * (2 * Real.pi * BE *
        ∑' k : Fin d → ℤ, ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹)) * ‖u - w‖ := by
  set C := 2 * Real.pi * BE * ‖u - w‖
  have hs := (summable_inv_one_add_intMode_sq_pow d).mul_left C
  have hbd : ∀ (i : Fin d) (k : Fin d → ℤ),
      ‖(torusSpatialMode (fun y ↦ vlasovElectricField f t y i) k *
          UnitAddTorus.mFourier k (x₀ + toUnitAddTorus u)).re -
        (torusSpatialMode (fun y ↦ vlasovElectricField f t y i) k *
          UnitAddTorus.mFourier k (x₀ + toUnitAddTorus w)).re‖ ≤
      C * ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹ := fun i k ↦ by
    rw [Real.norm_eq_abs, ← Complex.sub_re]; refine (Complex.abs_re_le_norm _).trans ?_
    rw [← mul_sub, mFourier_apply_add, mFourier_apply_add, ← mul_sub, norm_mul, norm_mul,
      show ‖UnitAddTorus.mFourier k x₀‖ = 1 by simp [UnitAddTorus.mFourier], one_mul]
    have hpos : 0 < 1 + ‖intModeToEuclid k‖ ^ 2 := by positivity
    refine (mul_le_mul (norm_vecSobolev_mode_le hmem hBE0 hBE i k)
      ((norm_mFourier_toUnitAddTorus_sub_le k u w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (show ‖intModeToEuclid k‖ ≤ 1 + ‖intModeToEuclid k‖ ^ 2 by
            nlinarith [sq_nonneg (‖intModeToEuclid k‖ - 1 / 2)])
          (by positivity)) (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [C]; rw [pow_succ, mul_inv]; field_simp [hpos.ne']
  refine (euclidean_norm_le_sqrt_mul
      (M := C * ∑' k : Fin d → ℤ, ((1 + ‖intModeToEuclid k‖ ^ 2) ^ d)⁻¹)
      (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)) fun i ↦ ?_).trans_eq
    (by dsimp only [C]; ring)
  have hsn := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd i)
  rw [PiLp.sub_apply, ← ((hasSum_vlasovElectricField_apply hf hBE0 t hmem hBE i
    (x₀ + toUnitAddTorus u)).sub (hasSum_vlasovElectricField_apply hf hBE0 t hmem hBE i
    (x₀ + toUnitAddTorus w))).tsum_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum (hbd i) hsn hs)

end ElectricFieldRegularity

/-! ### Section 4: Symplectic Euler Flow and Characteristic Convergence -/

section SymplecticEulerFlow

open Set Metric Filter
open scoped NNReal Topology

variable {d : ℕ}

private lemma hasDerivWithinAt_vlasov_along_curve
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (x₀ : UnitAddTorus (Fin d))
    {γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ
      ((γ t).2, vlasovElectricField f t (x₀ + toUnitAddTorus (γ t).1)) s t) :
    HasDerivWithinAt (fun r ↦ f r (x₀ + toUnitAddTorus (γ r).1) (γ r).2) 0 s t := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ × (E × E) → ℝ := fun ⟨r, u, w⟩ ↦ f r (x₀ + toUnitAddTorus u) w
  have h1 : HasFDerivAt F (fderiv ℝ F (t, γ t)) (t, γ t) :=
    (hf.differentiable x₀ (t, γ t)).hasFDerivAt
  have hdt : deriv (fun r ↦ f r (x₀ + toUnitAddTorus (γ t).1) (γ t).2) t =
      fderiv ℝ F (t, γ t) (1, 0) := by
    have hc := h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))
    exact hc.deriv
  have hdx : torusFDeriv (fun y ↦ f t y (γ t).2) (x₀ + toUnitAddTorus (γ t).1) (γ t).2 =
      fderiv ℝ F (t, γ t) (0, ((γ t).2, 0)) := by
    have hin : HasFDerivAt (fun h : E ↦ (t, ((γ t).1 + h, (γ t).2)))
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) 0 :=
      (hasFDerivAt_const t 0).prodMk
        (((hasFDerivAt_id 0).const_add (γ t).1).prodMk (hasFDerivAt_const (γ t).2 0))
    have h1' : HasFDerivAt F (fderiv ℝ F (t, γ t)) (t, ((γ t).1 + 0, (γ t).2)) := by
      convert h1 using 2; ext <;> simp
    have heq : (fun h : E ↦ f t ((x₀ + toUnitAddTorus (γ t).1) + toUnitAddTorus h) (γ t).2) =
        F ∘ fun h : E ↦ (t, ((γ t).1 + h, (γ t).2)) := by
      ext h; simp [F, ← toUnitAddTorus_add, add_assoc]
    rw [torusFDeriv_def, heq, (h1'.comp 0 hin).fderiv]; rfl
  have hdv : fderiv ℝ (fun w : E ↦ f t (x₀ + toUnitAddTorus (γ t).1) w) (γ t).2
      (vlasovElectricField f t (x₀ + toUnitAddTorus (γ t).1)) =
      fderiv ℝ F (t, γ t) (0, (0, vlasovElectricField f t (x₀ + toUnitAddTorus (γ t).1))) := by
    have hin : HasFDerivAt (fun w : E ↦ (t, ((γ t).1, w)))
        ((0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) (γ t).2 :=
      (hasFDerivAt_const t (γ t).2).prodMk
        ((hasFDerivAt_const (γ t).1 (γ t).2).prodMk (hasFDerivAt_id (γ t).2))
    rw [show (fun w : E ↦ f t (x₀ + toUnitAddTorus (γ t).1) w) = F ∘ fun w ↦ (t, ((γ t).1, w))
      from rfl, (h1.comp (γ t).2 hin).fderiv]; rfl
  refine (h1.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t s).prodMk hγ)).congr_deriv ?_
  have hop := hf.vlasovPoissonOp_eq_zero t (x₀ + toUnitAddTorus (γ t).1) (γ t).2
  rw [vlasovPoissonOp_def, freeTransportOp_def, hdt, hdx, hdv, ← map_add, ← map_add] at hop
  exact Eq.trans (congrArg (fderiv ℝ F (t, γ t)) (by ext <;> simp)) hop

/-- One symplectic Euler kick-drift step on $\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def symplecticEulerStep (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1 + toUnitAddTorus (h • (p.2 + h • E p.1)), p.2 + h • E p.1)

/-- Evaluation formula for `symplecticEulerStep`. -/
@[simp, grind =] lemma symplecticEulerStep_apply
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticEulerStep E h p = (p.1 + toUnitAddTorus (h • (p.2 + h • E p.1)), p.2 + h • E p.1) :=
  rfl

/-- Each symplectic Euler kick-drift step preserves product Lebesgue measure for continuous $E$. -/
lemma measurePreserving_symplecticEulerStep
    {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : Continuous E) (h : ℝ) :
    MeasurePreserving (symplecticEulerStep E h) (volume.prod volume) (volume.prod volume) := by
  let kick : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) →
      UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2 + h • E p.1)
  have hkick : MeasurePreserving kick (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      ((continuous_snd.add ((continuous_const (y := h)).smul (hE.comp continuous_fst))).measurable)
      (.of_forall fun x ↦ (measurePreserving_add_right volume (h • E x)).map_eq)
  rw [show symplecticEulerStep E h = torusShearMeasurableEquiv h ∘ kick by
    ext p <;> simp [symplecticEulerStep_apply, kick, torusShearMeasurableEquiv_apply]]
  exact (measurePreserving_torusShear h).comp hkick

/-- The $k$-step symplectic Euler iterate on $\mathbb{T}^d \times \mathbb{R}^d$ from time $a$. -/
noncomputable def symplecticEulerIter
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (a h : ℝ) :
    ℕ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) →
      UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, p => p
  | k + 1, p => symplecticEulerStep (E (a + k * h)) h (symplecticEulerIter E a h k p)

/-- Zero-step base case of `symplecticEulerIter`. -/
@[simp, grind =] lemma symplecticEulerIter_zero
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (a h : ℝ)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) : symplecticEulerIter E a h 0 p = p := rfl

/-- Inductive step formula for `symplecticEulerIter`. -/
@[simp, grind =] lemma symplecticEulerIter_succ
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (a h : ℝ) (k : ℕ)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticEulerIter E a h (k + 1) p =
      symplecticEulerStep (E (a + k * h)) h (symplecticEulerIter E a h k p) := rfl

/-- Euclidean displacement lift of `symplecticEulerIter` starting at $(0, v_0)$ over $x_0$. -/
noncomputable def symplecticEulerLift
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) (a h : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (0, v₀)
  | k + 1 =>
      let z := symplecticEulerLift E x₀ v₀ a h k
      let v' := z.2 + h • E (a + k * h) (x₀ + toUnitAddTorus z.1)
      (z.1 + h • v', v')

/-- Zero-step base case of `symplecticEulerLift`. -/
@[simp, grind =] lemma symplecticEulerLift_zero
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (x₀ : UnitAddTorus (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) (a h : ℝ) : symplecticEulerLift E x₀ v₀ a h 0 = (0, v₀) := rfl

/-- Inductive step formula for `symplecticEulerLift`. -/
@[simp, grind =] lemma symplecticEulerLift_succ
    (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (x₀ : UnitAddTorus (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) (a h : ℝ) (k : ℕ) :
    symplecticEulerLift E x₀ v₀ a h (k + 1) =
      let z := symplecticEulerLift E x₀ v₀ a h k
      let v' := z.2 + h • E (a + k * h) (x₀ + toUnitAddTorus z.1)
      (z.1 + h • v', v') := rfl

/-- Projection identity expressing `symplecticEulerIter` via `symplecticEulerLift`. -/
lemma symplecticEulerIter_eq_lift (E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) (a h : ℝ) (k : ℕ) :
    symplecticEulerIter E a h k (x₀, v₀) =
      (x₀ + toUnitAddTorus (symplecticEulerLift E x₀ v₀ a h k).1,
        (symplecticEulerLift E x₀ v₀ a h k).2) := by
  induction k with
  | zero => simp [toUnitAddTorus_zero]
  | succ k ih =>
    rw [symplecticEulerIter_succ, ih, symplecticEulerStep_apply, symplecticEulerLift_succ]
    dsimp only; rw [toUnitAddTorus_add, add_assoc]

/-- Every $k$-step `symplecticEulerIter` preserves product Lebesgue measure for continuous $E$. -/
lemma measurePreserving_symplecticEulerIter
    {E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcontE : Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦ E q.1 q.2) (a h : ℝ) (k : ℕ) :
    MeasurePreserving (symplecticEulerIter E a h k) (volume.prod volume) (volume.prod volume) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact (measurePreserving_symplecticEulerStep
      (hcontE.comp (continuous_const.prodMk continuous_id)) h).comp ih

private lemma discrete_gronwall_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {u : ℕ → ℝ} {n : ℕ}
    (hu0 : u 0 ≤ 0) (hstep : ∀ k < n, u (k + 1) ≤ (1 + A) * u k + B) :
    u n ≤ n * Real.exp (n * A) * B := by
  have h1 : ∀ j ≤ n, u j ≤ (∑ i ∈ Finset.range j, (1 + A) ^ i) * B := fun j hj ↦ by
    induction j with
    | zero => simpa using hu0
    | succ j ih =>
      have hsum : ∑ i ∈ Finset.range (j + 1), (1 + A) ^ i =
          (1 + A) * (∑ i ∈ Finset.range j, (1 + A) ^ i) + 1 := by
        rw [Finset.sum_range_succ' (f := fun i ↦ (1 + A) ^ i), pow_zero, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' (1 + A) i
      rw [hsum]; nlinarith [hstep j hj, ih (Nat.le_of_succ_le hj)]
  refine (h1 n le_rfl).trans (mul_le_mul_of_nonneg_right ?_ hB)
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (n * A)) fun i hi ↦ ?_).trans_eq (by simp)
  have hin : (i : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
  exact (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp A]) i).trans
    ((Real.exp_nat_mul A i).symm.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hin hA)))

private lemma symplecticEulerLift_error_step
    {E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M K : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hEnorm : ∀ t x, ‖E t x‖ ≤ M)
    (hElip : ∀ t x₀ u w, ‖E t (x₀ + toUnitAddTorus u) - E t (x₀ + toUnitAddTorus w)‖ ≤ K * ‖u - w‖)
    (x₀ : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) {a h : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (k : ℕ) {η : ℝ}
    (hγ_step : ‖γ (a + (k + 1 : ℕ) * h) - γ (a + k * h) - h • ((γ (a + k * h)).2,
      E (a + k * h) (x₀ + toUnitAddTorus (γ (a + k * h)).1))‖ ≤ |h| * η) :
    ‖symplecticEulerLift E x₀ v₀ a h (k + 1) - γ (a + (k + 1 : ℕ) * h)‖ ≤
      (1 + (1 + K) * |h|) * ‖symplecticEulerLift E x₀ v₀ a h k - γ (a + k * h)‖ +
        |h| * (η + |h| * M) := by
  let z := symplecticEulerLift E x₀ v₀ a h k; let τ := a + k * h; let w := γ τ
  let Ez := E τ (x₀ + toUnitAddTorus z.1); let Ew := E τ (x₀ + toUnitAddTorus w.1)
  have hdecomp : symplecticEulerLift E x₀ v₀ a h (k + 1) - γ (a + (k + 1 : ℕ) * h) =
      (z - w) + h • (z.2 - w.2, Ez - Ew) + (h ^ 2 • Ez, 0) -
        (γ (a + (k + 1 : ℕ) * h) - w - h • (w.2, Ew)) := by
    simp only [symplecticEulerLift_succ]; dsimp only [z, τ, w, Ez, Ew]; ext i <;> simp <;> ring
  have h1 : ‖h • (z.2 - w.2, Ez - Ew)‖ ≤ (1 + K) * |h| * ‖z - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, Prod.norm_def]; dsimp only
    have hd : ‖z.2 - w.2‖ ≤ (1 + K) * ‖z - w‖ := (le_max_right ‖z.1 - w.1‖ _).trans
      (le_mul_of_one_le_left (norm_nonneg (z - w)) (by linarith only [hK0]))
    have hE : ‖Ez - Ew‖ ≤ (1 + K) * ‖z - w‖ :=
      ((hElip τ x₀ z.1 w.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK0)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hK0]) (norm_nonneg (z - w)))
    exact (mul_le_mul_of_nonneg_left (max_le hd hE) (abs_nonneg h)).trans_eq (by ring)
  have h2 : ‖((h ^ 2 • Ez : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d)))‖ ≤
      |h| * (|h| * M) := by
    rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_pow, sq, mul_assoc]
    exact max_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hEnorm τ _) (abs_nonneg h)) (abs_nonneg h)) (by positivity)
  rw [hdecomp]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) h2)) hγ_step).trans ?_)
  dsimp only [z, τ, w] at h1 ⊢; linarith only [h1]

private lemma mem_Icc_grid_point (a b : ℝ) {n j : ℕ} (hn0 : 0 < n) (hj : j ≤ n) :
    a + (j : ℝ) * ((b - a) / (n : ℝ)) ∈ Icc (min a b) (max a b) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
  have hj1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hj)
  rw [show a + (j : ℝ) * ((b - a) / (n : ℝ)) =
    (1 - (j : ℝ) / (n : ℝ)) * a + ((j : ℝ) / (n : ℝ)) * b by field_simp [hn_pos.ne']; ring]
  exact ⟨by nlinarith [min_le_left a b, min_le_right a b],
    by nlinarith [le_max_left a b, le_max_right a b]⟩

private lemma norm_ode_euler_defect_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ Φ : ℝ → E} {a b : ℝ} (hγd : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt γ (Φ t) (Icc (min a b) (max a b)) t)
    {n k : ℕ} (hn0 : 0 < n) (hk : k < n) {η : ℝ}
    (hΦ : ∀ s ∈ uIcc (a + k * ((b - a) / (n : ℝ))) (a + (k + 1 : ℕ) * ((b - a) / (n : ℝ))),
      ‖Φ s - Φ (a + k * ((b - a) / (n : ℝ)))‖ ≤ η) :
    ‖γ (a + (k + 1 : ℕ) * ((b - a) / (n : ℝ))) - γ (a + k * ((b - a) / (n : ℝ))) -
        ((b - a) / (n : ℝ)) • Φ (a + k * ((b - a) / (n : ℝ)))‖ ≤
      |(b - a) / (n : ℝ)| * η := by
  set tₖ := a + k * ((b - a) / (n : ℝ)); set tₖ₁ := a + (k + 1 : ℕ) * ((b - a) / (n : ℝ))
  have hsub : uIcc tₖ tₖ₁ ⊆ Icc (min a b) (max a b) :=
    uIcc_subset_Icc (mem_Icc_grid_point a b hn0 hk.le) (mem_Icc_grid_point a b hn0 hk)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ γ s - (s - tₖ) • Φ tₖ) (f' := fun s ↦ Φ s - Φ tₖ)
    (fun s hs ↦ ((hγd s (hsub hs)).mono hsub).sub (by simpa only [id_eq, one_smul] using
      ((hasDerivWithinAt_id s (uIcc tₖ tₖ₁)).sub_const tₖ).smul_const (Φ tₖ)))
    hΦ (convex_uIcc tₖ tₖ₁) left_mem_uIcc right_mem_uIcc
  rwa [sub_self tₖ, zero_smul, sub_zero,
    show tₖ₁ - tₖ = (b - a) / (n : ℝ) by dsimp only [tₖ, tₖ₁]; push_cast; ring,
    Real.norm_eq_abs, mul_comm η, sub_right_comm] at hmv

/-- Convergence of the $n$-step `symplecticEulerLift` with step size $(b - a) / n$ to $\gamma(b)$
for any continuous, bounded, spatially Lipschitz force field $E$ and characteristic $\gamma$. -/
theorem tendsto_symplecticEulerLift
    {E : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcontE : Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦ E q.1 q.2)
    {M K : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hEnorm : ∀ t x, ‖E t x‖ ≤ M)
    (hElip : ∀ t x₀ u w, ‖E t (x₀ + toUnitAddTorus u) - E t (x₀ + toUnitAddTorus w)‖ ≤ K * ‖u - w‖)
    {a b : ℝ} (x₀ : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d))
    {γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hγa : γ a = (0, v₀))
    (hγd : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt γ ((γ t).2, E t (x₀ + toUnitAddTorus (γ t).1))
        (Icc (min a b) (max a b)) t) :
    Tendsto (fun n : ℕ ↦ symplecticEulerLift E x₀ v₀ a ((b - a) / (n : ℝ)) n)
      atTop (nhds (γ b)) := by
  have hγc : ContinuousOn γ (Icc (min a b) (max a b)) := fun t ht ↦ (hγd t ht).continuousWithinAt
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuous_snd.comp_continuousOn hγc).prodMk (hcontE.comp_continuousOn
      (continuousOn_id.prodMk (((continuous_const (y := x₀)).add
        continuous_toUnitAddTorus).comp_continuousOn (continuous_fst.comp_continuousOn hγc)))))
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := |b - a| * Real.exp ((1 + K) * |b - a|) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (3 * C)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (|b - a| / δ) (3 * C * |b - a| * M / ε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := (b - a) / (n : ℝ); have hN_lt := hN.trans_le (Nat.cast_le.mpr hn)
  have hn_pos : (0 : ℝ) < n := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN_lt)
  have hn0 : 0 < n := Nat.cast_pos.mp hn_pos
  have hh_abs : |h| = |b - a| / (n : ℝ) := by dsimp only [h]; rw [abs_div, abs_of_pos hn_pos]
  have hh_lt_δ : |h| < δ := by
    rw [hh_abs, div_lt_iff₀ hn_pos, mul_comm]
    exact (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hN_lt))
  have hgr := discrete_gronwall_le (A := (1 + K) * |h|) (B := |h| * (ε / (3 * C) + |h| * M))
    (u := fun k ↦ ‖symplecticEulerLift E x₀ v₀ a h k - γ (a + k * h)‖) (n := n)
    (by positivity) (by positivity)
    (by rw [symplecticEulerLift_zero, Nat.cast_zero, zero_mul, add_zero, hγa, sub_self, norm_zero])
    fun k hk ↦ symplecticEulerLift_error_step hM0 hK0 hEnorm hElip x₀ v₀ k
      (norm_ode_euler_defect_le hγd hn0 hk fun s hs ↦ by
        have hds : dist s (a + k * h) ≤ |h| := (Real.dist_eq _ _).trans_le
          ((abs_sub_left_of_mem_uIcc hs).trans_eq (by dsimp only [h]; congr 1; push_cast; ring))
        rw [← dist_eq_norm]
        exact (huc_δ s (uIcc_subset_Icc (mem_Icc_grid_point a b hn0 hk.le)
          (mem_Icc_grid_point a b hn0 hk) hs) _ (mem_Icc_grid_point a b hn0 hk.le)
          (hds.trans_lt hh_lt_δ)).le)
  have hp1 : (n : ℝ) * |h| = |b - a| := by rw [hh_abs]; field_simp [hn_pos.ne']
  rw [show a + (n : ℝ) * h = b by dsimp only [h]; field_simp [hn_pos.ne']; ring,
    show (n : ℝ) * ((1 + K) * |h|) = (1 + K) * |b - a| by
      rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc, hp1]] at hgr
  have hbound : (n : ℝ) * Real.exp ((1 + K) * |b - a|) * (|h| * (ε / (3 * C) + |h| * M)) ≤
      C * (ε / (3 * C) + |h| * M) := by
    rw [← mul_assoc ((n : ℝ) * _), mul_right_comm (n : ℝ) _ |h|, hp1]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  have h3 : 3 * C * |b - a| * M / n ≤ ε := (div_le_iff₀ hn_pos).mpr (by
    linarith only [(div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt
      hN_lt))])
  have hhM : C * (|h| * M) ≤ ε / 3 := by
    rw [hh_abs]; linarith [show C * (|b - a| / n * M) = (3 * C * |b - a| * M / n) / 3 by ring]
  have hCc : C * (ε / (3 * C)) = ε / 3 := by field_simp [hC_pos.ne']
  rw [dist_eq_norm]; linarith [hgr.trans hbound, mul_add C (ε / (3 * C)) (|h| * M)]

/-- Pointwise convergence of a continuous classical Vlasov–Poisson solution evaluated along the
$n$-step `symplecticEulerIter` back to time $a$ when $|b - a| \le 1 / 2$. -/
theorem tendsto_vlasov_symplecticEulerIter
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsVlasovPoissonSolution f)
    (hcont : Continuous fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v)
    (hcontE : Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦ vlasovElectricField f q.1 q.2)
    {M K : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hEnorm : ∀ t x, ‖vlasovElectricField f t x‖ ≤ M)
    (hElip : ∀ t x₀ u w,
      ‖vlasovElectricField f t (x₀ + toUnitAddTorus u) -
        vlasovElectricField f t (x₀ + toUnitAddTorus w)‖ ≤ K * ‖u - w‖)
    {a b : ℝ} (hab : |b - a| ≤ 1 / 2)
    (p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ f b
      (symplecticEulerIter (vlasovElectricField f) a ((b - a) / (n : ℝ)) n p).1
      (symplecticEulerIter (vlasovElectricField f) a ((b - a) / (n : ℝ)) n p).2)
      atTop (nhds (f a p.1 p.2)) := by
  rcases p with ⟨x₀, v₀⟩
  have hpl : IsPicardLindelof
      (fun t (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (z.2, vlasovElectricField f t (x₀ + toUnitAddTorus z.1)))
      (⟨a, min_le_left a b, le_max_left a b⟩ : Set.Icc (min a b) (max a b))
      (0, v₀) (‖v₀‖ + M + 1).toNNReal 0 (2 * ‖v₀‖ + 2 * M + 1).toNNReal (1 + K).toNNReal := by
    refine ⟨fun t _ ↦ ?_, fun z _ ↦ (continuous_const.prodMk
      (hcontE.comp (continuous_id.prodMk continuous_const))).continuousOn, fun t _ z hz ↦ ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_).lipschitzOnWith
      have hd0 : 0 ≤ max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := le_max_of_le_left dist_nonneg
      rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq, Prod.dist_eq]; dsimp only
      refine max_le ((le_max_right _ _).trans (le_mul_of_one_le_left hd0 (by linarith only [hK0])))
        ((dist_eq_norm _ _).trans_le ((hElip t x₀ z₁.1 z₂.1).trans ?_))
      rw [← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hK0).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hK0]) hd0)
    · rw [Metric.mem_closedBall, Prod.dist_eq, Real.coe_toNNReal _ (by positivity)] at hz
      have h2 : ‖z.2 - v₀‖ ≤ ‖v₀‖ + M + 1 := by
        simpa [dist_eq_norm] using (le_max_right _ _).trans hz
      rw [Prod.norm_def, Real.coe_toNNReal _ (by positivity)]; dsimp only
      exact max_le (by linarith only [h2, norm_sub_norm_le z.2 v₀, hM0])
        (by linarith only [hEnorm t (x₀ + toUnitAddTorus z.1), norm_nonneg v₀, hM0])
    · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        NNReal.coe_zero, sub_zero]
      have hmax : max (max a b - a) (a - min a b) ≤ 1 / 2 := by
        rcases le_total a b with h | h
        · rw [max_eq_right h, min_eq_left h, sub_self, max_eq_left (sub_nonneg.mpr h)]
          linarith only [(abs_le.mp hab).2]
        · rw [max_eq_left h, min_eq_right h, sub_self, max_eq_right (sub_nonneg.mpr h)]
          linarith only [(abs_le.mp hab).1]
      exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans
        (by linarith only [norm_nonneg v₀, hM0])
  obtain ⟨γ, hγa, hγd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ hasDerivWithinAt_vlasov_along_curve hf x₀ (hγd t ht))
    (fun _ _ ↦ le_of_eq norm_zero) (convex_Icc _ _)
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f b (x₀ + toUnitAddTorus z.1) z.2 :=
    hcont.comp (continuous_const.prodMk (((continuous_const (y := x₀)).add
      (continuous_toUnitAddTorus.comp continuous_fst)).prodMk continuous_snd))
  simp_rw [symplecticEulerIter_eq_lift, ← (by simpa [hγa, toUnitAddTorus_zero] using hle :
    f b (x₀ + toUnitAddTorus (γ b).1) (γ b).2 = f a x₀ v₀)]
  exact hc.continuousAt.tendsto.comp
    (tendsto_symplecticEulerLift hcontE hM0 hK0 hEnorm hElip x₀ v₀ hγa hγd)

end SymplecticEulerFlow

/-! ### Section 5: Standard Maxwellian Moment Integrability -/

section StandardMaxwellianMoments

/-- Integrability of $v \mapsto \lVert v \rVert^2 \mathcal{M}(v)$ against `standardMaxwellian`. -/
lemma integrable_norm_sq_standardMaxwellian (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * standardMaxwellian d v) volume := by
  refine (integrable_rpow_norm_standardMaxwellian d 1).mono'
    (((continuous_norm.pow 2).mul (contDiff_standardMaxwellian d).continuous).aestronglyMeasurable)
    (.of_forall fun v ↦ ?_)
  have hpos : 0 ≤ standardMaxwellian d v :=
    standardMaxwellian_apply d v ▸ (globalMaxwellian_pos one_pos one_pos 0 v).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpos), Real.rpow_one]; nlinarith

/-- Integrability of $v \mapsto \mathcal{M}(v) v$ against `standardMaxwellian`. -/
lemma integrable_smul_standardMaxwellian (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d v • v) volume := by
  refine ((integrable_standardMaxwellian d).add (integrable_norm_sq_standardMaxwellian d)).mono'
    (((contDiff_standardMaxwellian d).continuous.smul continuous_id).aestronglyMeasurable)
    (.of_forall fun v ↦ ?_)
  have hpos : 0 ≤ standardMaxwellian d v :=
    standardMaxwellian_apply d v ▸ (globalMaxwellian_pos one_pos one_pos 0 v).le
  rw [norm_smul, Real.norm_of_nonneg hpos, Pi.add_apply]; nlinarith [sq_nonneg (‖v‖ - 1)]

end StandardMaxwellianMoments

end MeasureTheory
