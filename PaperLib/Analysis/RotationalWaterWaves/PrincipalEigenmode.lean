module

public import PaperLib.Analysis.RotationalWaterWaves.DispersionSpectrum

import PaperLib.Analysis.ODE.Sturm
import PaperLib.Analysis.RotationalWaterWaves.StripHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Principal Dispersion Eigenmode, Spectral Gap, and Exponential Barrier Profiles

This module establishes the spectral ingredients on the vertical interval $[0, 1]$ required for
Hur's far-field exponential decay theorem for supercritical rotational solitary water waves
($I(s) < 1$):

- Construction of the Sturm–Liouville initial-value shooting family $(y_1(\mu, p), y_2(\mu, p))$
  solving $y_1' = H_p(p; s)^3 y_2$, $y_2' = -\mu H_p(p; s)^{-1} y_1$, $(y_1(0), y_2(0)) = (0, 1)$
  via `TauCeti.dysonSeriesLeft`, with joint continuity in $(\mu, p)$ and Sturm–Picone comparison;
- Existence of the normalized principal positive dispersion eigenpair $(\lambda_1, \varphi_1)$
  satisfying `IsPrincipalDispersionEigenpair Ω s λ₁ φ₁`, $\varphi_1(1) = 1$, and
  $C^2([0, 1])$ regularity when $\omega$ is continuous;
- An explicit quantitative spectral gap inequality
  $\int_0^1 \frac{(u')^2}{H_p^3} - u(1)^2 \ge (\lambda_1^2 + \delta_\mu) \int_0^1 \frac{u^2}{H_p}$
  for all $u \in C^1([0, 1])$ with $u(0) = 0$ and $\int_0^1 \frac{u \varphi_1}{H_p} = 0$;
- Explicit $C^2([0, 1])$ subsolution and supersolution profiles $\tilde{\varphi}$ and
  $\varphi_{\mathrm{sup}}$ used to rule out vanishing leading amplitude $a = 0$.

## Main declarations

- `WaterWave.exists_isPrincipalDispersionEigenpair`: existence of the principal dispersion
  eigenpair $(\lambda_1, \varphi_1)$ with $\varphi_1(1) = 1$ whenever $I(s) < 1$.
- `WaterWave.IsPrincipalDispersionEigenpair.contDiffOn_two`: $C^2([0, 1])$ regularity and explicit
  second-derivative identity for $\varphi_1$.
- `WaterWave.exists_spectral_gap_of_isPrincipalDispersionEigenpair`: quantitative spectral gap
  above $\lambda_1^2$ on the $H_p^{-1}$-orthogonal complement of $\varphi_1$.
- `WaterWave.exists_subsolution_profile_of_lt`, `WaterWave.exists_supersolution_profile`:
  explicit $C^2([0, 1])$ vertical profiles for exponential sub- and supersolutions.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### Private calculus helpers on $[0, 1]$ -/

section PrivateCalculusHelpers

private lemma contDiffOn_two_Icc_of_hasDerivWithinAt {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' p) (Icc (0 : ℝ) 1) p)
    (hd2 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' p) (Icc (0 : ℝ) 1) p)
    (hf'' : ContinuousOn f'' (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (derivWithin f (Icc (0 : ℝ) 1)) (f'' p) (Icc (0 : ℝ) 1) p := by
  have heq1 : EqOn (derivWithin f (Icc (0 : ℝ) 1)) f' (Icc (0 : ℝ) 1) :=
    fun p hp ↦ (hd1 p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hd2' : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin f (Icc (0 : ℝ) 1)) (f'' p) (Icc (0 : ℝ) 1) p :=
    fun p hp ↦ (hd2 p hp).congr heq1 (heq1 hp)
  have hcd2 : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun p hp ↦ (hd1 p hp).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun p hp ↦ (hd2' p hp).differentiableWithinAt, ?_⟩
    exact hf''.congr fun p hp ↦ (hd2' p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  exact ⟨hcd2, hd2'⟩

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b)) :
    (∫ τ in a..b, g₁ τ * g₂ τ) ^ 2 ≤
      (∫ τ in a..b, g₁ τ ^ 2) * (∫ τ in a..b, g₂ τ ^ 2) := by
  let J₁ : ℝ := ∫ τ in a..b, g₁ τ ^ 2
  let J₂ : ℝ := ∫ τ in a..b, g₂ τ ^ 2
  let K : ℝ := ∫ τ in a..b, g₁ τ * g₂ τ
  have hJ₁_nn : 0 ≤ J₁ := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * J₁ + 2 * t * K + J₂ := fun t ↦ by
    have hnn : 0 ≤ ∫ τ in a..b, (t * g₁ τ + g₂ τ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun τ ↦ (t * g₁ τ + g₂ τ) ^ 2) =
        fun τ ↦ (t ^ 2 * g₁ τ ^ 2 + 2 * t * (g₁ τ * g₂ τ)) + g₂ τ ^ 2 := by funext τ; ring
    have hi1 : IntervalIntegrable (fun τ ↦ t ^ 2 * g₁ τ ^ 2) volume a b :=
      (continuousOn_const.mul (hg₁.pow 2)).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun τ ↦ 2 * t * (g₁ τ * g₂ τ)) volume a b :=
      (continuousOn_const.mul (hg₁.mul hg₂)).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun τ ↦ g₂ τ ^ 2) volume a b :=
      (hg₂.pow 2).intervalIntegrable_of_Icc hab
    rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  change K ^ 2 ≤ J₁ * J₂
  by_cases hJ₁0 : J₁ = 0
  · have hK0 : K = 0 := by
      by_contra hne
      have h1 := hquad (-(J₂ + 1) / (2 * K))
      rw [hJ₁0, mul_zero, zero_add, show 2 * (-(J₂ + 1) / (2 * K)) * K = -(J₂ + 1) by
        field_simp [hne]] at h1
      linarith
    rw [hK0, hJ₁0]; norm_num
  · have hJ₁_pos : 0 < J₁ := lt_of_le_of_ne hJ₁_nn (Ne.symm hJ₁0)
    have h1 := hquad (-K / J₁)
    rw [show (-K / J₁) ^ 2 * J₁ + 2 * (-K / J₁) * K + J₂ = (J₁ * J₂ - K ^ 2) / J₁ by
      field_simp [hJ₁_pos.ne']; ring, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
  congr 1; push_cast; ring

end PrivateCalculusHelpers

/-! ### Sturm–Liouville shooting family via Dyson series -/

section ShootingFamily

/-- Clamp a real number into $[0, 1]$. -/
private def clamp01 (p : ℝ) : ℝ := max 0 (min 1 p)

private lemma clamp01_mem_Icc (p : ℝ) : clamp01 p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clamp01 p = p := by
  simp [clamp01, min_eq_right hp.2, max_eq_right hp.1]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Continuous generator $M(\mu, p) : \mathbb{R}^2 \to \mathbb{R}^2$ for the Sturm–Liouville
first-order system $y_1' = H_p(p)^3 y_2$, $y_2' = -\mu H_p(p)^{-1} y_1$ extended constantly
outside $[0, 1]$. -/
private noncomputable def slGen (Ω : ℝ → ℝ) (s μ p : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (laminarDerivProfile Ω s (clamp01 p) ^ 3) •
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
    (-μ * (laminarDerivProfile Ω s (clamp01 p))⁻¹) •
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma slGen_apply (Ω : ℝ → ℝ) (s μ p : ℝ) (v : ℝ × ℝ) :
    slGen Ω s μ p v =
      (laminarDerivProfile Ω s (clamp01 p) ^ 3 * v.2,
        -μ * (laminarDerivProfile Ω s (clamp01 p))⁻¹ * v.1) := by
  ext <;> simp [slGen]

private lemma continuous_slGen {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    Continuous (Function.uncurry (slGen Ω s)) := by
  have hHp : Continuous (fun p : ℝ ↦ laminarDerivProfile Ω s (clamp01 p)) :=
    (continuousOn_laminarDerivProfile hΩ hs).comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hHp_ne : ∀ p : ℝ, laminarDerivProfile Ω s (clamp01 p) ≠ 0 := fun p ↦
    (laminarDerivProfile_pos (hs.radicand_pos (clamp01_mem_Icc p))).ne'
  have h1 : Continuous (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s (clamp01 z.2) ^ 3) :=
    (hHp.comp continuous_snd).pow 3
  have h2 : Continuous (fun z : ℝ × ℝ ↦ -z.1 * (laminarDerivProfile Ω s (clamp01 z.2))⁻¹) :=
    continuous_fst.neg.mul ((hHp.comp continuous_snd).inv₀ fun z ↦ hHp_ne z.2)
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

private lemma continuous_slGen_mu {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ : ℝ) : Continuous (slGen Ω s μ) := by
  have hHp : Continuous (fun p : ℝ ↦ laminarDerivProfile Ω s (clamp01 p)) :=
    (continuousOn_laminarDerivProfile hΩ hs).comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hHp_ne : ∀ p : ℝ, laminarDerivProfile Ω s (clamp01 p) ≠ 0 := fun p ↦
    (laminarDerivProfile_pos (hs.radicand_pos (clamp01_mem_Icc p))).ne'
  exact ((hHp.pow 3).smul continuous_const).add
    ((continuous_const.mul (hHp.inv₀ hHp_ne)).smul continuous_const)

/-- Fundamental shooting solution $(y_1(\mu, p), y_2(\mu, p))$ with
$(y_1(\mu, 0), y_2(\mu, 0)) = (0, 1)$. -/
private noncomputable def slSol (Ω : ℝ → ℝ) (s μ p : ℝ) : ℝ × ℝ :=
  TauCeti.dysonSeriesLeft (slGen Ω s μ) p (0, 1)

private noncomputable def slY1 (Ω : ℝ → ℝ) (s μ p : ℝ) : ℝ := (slSol Ω s μ p).1

private noncomputable def slY2 (Ω : ℝ → ℝ) (s μ p : ℝ) : ℝ := (slSol Ω s μ p).2

private lemma slY1_zero (Ω : ℝ → ℝ) (s μ : ℝ) : slY1 Ω s μ 0 = 0 := by
  simp [slY1, slSol, TauCeti.dysonSeriesLeft_zero]

private lemma slY2_zero (Ω : ℝ → ℝ) (s μ : ℝ) : slY2 Ω s μ 0 = 1 := by
  simp [slY2, slSol, TauCeti.dysonSeriesLeft_zero]

private lemma hasDerivAt_slY1 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ p : ℝ) :
    HasDerivAt (slY1 Ω s μ) (laminarDerivProfile Ω s (clamp01 p) ^ 3 * slY2 Ω s μ p) p := by
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_slGen_mu hΩ hs μ) ((0 : ℝ), 1) p
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hd
  rw [slGen_apply] at h1
  exact h1

private lemma hasDerivAt_slY2 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ p : ℝ) :
    HasDerivAt (slY2 Ω s μ) (-μ * (laminarDerivProfile Ω s (clamp01 p))⁻¹ * slY1 Ω s μ p) p := by
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_slGen_mu hΩ hs μ) ((0 : ℝ), 1) p
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hd
  rw [slGen_apply] at h1
  exact h1

private lemma hasDerivWithinAt_slY1_Icc {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (slY1 Ω s μ) (laminarDerivProfile Ω s p ^ 3 * slY2 Ω s μ p)
      (Icc (0 : ℝ) 1) p := by
  simpa [clamp01_eq_self hp] using (hasDerivAt_slY1 hΩ hs μ p).hasDerivWithinAt

private lemma hasDerivWithinAt_slY2_Icc {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (slY2 Ω s μ) (-μ * (laminarDerivProfile Ω s p)⁻¹ * slY1 Ω s μ p)
      (Icc (0 : ℝ) 1) p := by
  simpa [clamp01_eq_self hp] using (hasDerivAt_slY2 hΩ hs μ p).hasDerivWithinAt

private lemma continuous_slSol {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : Continuous (fun z : ℝ × ℝ ↦ slSol Ω s z.1 z.2) :=
  (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp
    (TauCeti.continuous_parametric_dysonSeriesLeft (p := slGen Ω s) (continuous_slGen hΩ hs))

private lemma continuous_slY1 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : Continuous (fun z : ℝ × ℝ ↦ slY1 Ω s z.1 z.2) :=
  continuous_fst.comp (continuous_slSol hΩ hs)

private lemma continuous_slY2 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : Continuous (fun z : ℝ × ℝ ↦ slY2 Ω s z.1 z.2) :=
  continuous_snd.comp (continuous_slSol hΩ hs)

private lemma isSturmLiouvilleSolOn_slY {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ : ℝ) :
    ODE.IsSturmLiouvilleSolOn
      (fun p ↦ (laminarDerivProfile Ω s p ^ 3)⁻¹)
      (fun p ↦ μ * (laminarDerivProfile Ω s p)⁻¹)
      (slY1 Ω s μ) (slY2 Ω s μ) (Icc (0 : ℝ) 1) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro p hp
  refine ⟨inv_pos.mpr (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3), ?_, ?_⟩
  · exact (hasDerivWithinAt_slY1_Icc hΩ hs μ hp).congr_deriv (by rw [div_inv_eq_mul, mul_comm])
  · exact (hasDerivWithinAt_slY2_Icc hΩ hs μ hp).congr_deriv (by ring)

private lemma slY2_zero_mu {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (p : ℝ) : slY2 Ω s 0 p = 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (slY2 Ω s 0) 0 t := fun t ↦ by
    simpa using hasDerivAt_slY2 hΩ hs 0 t
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) fun t ↦ (hd t).deriv
  exact (hconst p 0).trans (slY2_zero Ω s 0)

private lemma slY1_zero_mu_eq_integral {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    slY1 Ω s 0 p = ∫ τ in (0 : ℝ)..p, laminarDerivProfile Ω s τ ^ 3 := by
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp.1
    (f := slY1 Ω s 0) (f' := fun τ ↦ laminarDerivProfile Ω s τ ^ 3)
    (fun τ hτ ↦ by
      have h1 := hasDerivWithinAt_slY1_Icc hΩ hs 0 ⟨hτ.1, hτ.2.trans hp.2⟩
      rw [slY2_zero_mu hΩ hs τ, mul_one] at h1
      exact h1.mono (Icc_subset_Icc_right hp.2))
    (((continuousOn_laminarDerivProfile hΩ hs).pow 3).mono (Icc_subset_Icc_right hp.2))
  rw [slY1_zero, sub_zero] at hint
  exact hint.symm

private lemma slY1_zero_mu_pos {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    0 < slY1 Ω s 0 p := by
  rw [slY1_zero_mu_eq_integral hΩ hs ⟨hp.1.le, hp.2⟩]
  have hcont := ((continuousOn_laminarDerivProfile hΩ hs).pow 3).mono (Icc_subset_Icc_right hp.2)
  exact intervalIntegral.integral_pos hp.1 hcont
    (fun τ hτ ↦
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos ⟨hτ.1.le, hτ.2.trans hp.2⟩)) 3).le)
    ⟨p, right_mem_Icc.mpr hp.1.le,
      pow_pos (laminarDerivProfile_pos (hs.radicand_pos ⟨hp.1.le, hp.2⟩)) 3⟩

private lemma slY1_nonneg_of_pos_below {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s μD : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hμD_pos : 0 < μD)
    (hpos_below : ∀ μ ∈ Ico (0 : ℝ) μD, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ p) :
    ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ slY1 Ω s μD p := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [slY1_zero]
  · have harg : Tendsto (fun n : ℕ ↦ (μD * (1 - 1 / ((n : ℝ) + 2)), p)) atTop (𝓝 (μD, p)) := by
      have h2 : Tendsto (fun n : ℕ ↦ μD * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (μD * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_two)
      simpa using h2.prodMk_nhds tendsto_const_nhds
    have ht := ((continuous_slY1 hΩ hs).continuousAt (x := (μD, p))).tendsto.comp harg
    refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ (hpos_below _ ?_ p ⟨hp_pos, hp.2⟩).le)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨mul_nonneg hμD_pos.le (by linarith), by nlinarith⟩

/-- Near any parameter $\mu_0$, the initial slope $y_1'(\mu, 0) = H_p(0)^3 > 0$ keeps $y_1(\mu, p)$
strictly positive on a uniform interval $(0, \eta]$. -/
private lemma exists_pos_near_zero_slY1 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (μ₀ : ℝ) :
    ∃ δ > 0, ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ μ : ℝ, |μ - μ₀| < δ → ∀ p ∈ Ioc (0 : ℝ) η, 0 < slY1 Ω s μ p := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ slY2 Ω s z.1 z.2) := continuous_slY2 hΩ hs
  have hval : slY2 Ω s μ₀ 0 = 1 := slY2_zero Ω s μ₀
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (μ₀, 0))) (1 / 2)
    (by norm_num)
  let η : ℝ := min (r / 2) (1 / 2)
  have hη_mem : η ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hr_pos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨r, hr_pos, η, hη_mem, fun μ hμ p hp ↦ ?_⟩
  have hderiv_pos : ∀ τ ∈ Icc (0 : ℝ) p,
      0 < laminarDerivProfile Ω s τ ^ 3 * slY2 Ω s μ τ := by
    intro τ hτ
    have hτ_r : |τ| < r := by
      rw [abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt (hp.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)))
    have hdist : dist (μ, τ) (μ₀, 0) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hμ hτ_r
    have hclose := hr hdist
    rw [hval, Real.dist_eq] at hclose
    have hy2_pos : 0 < slY2 Ω s μ τ := by linarith [(abs_lt.mp hclose).1]
    have hHp_pos : 0 < laminarDerivProfile Ω s τ ^ 3 :=
      pow_pos (laminarDerivProfile_pos
        (hs.radicand_pos ⟨hτ.1, hτ.2.trans (hp.2.trans hη_mem.2.le)⟩)) 3
    exact mul_pos hHp_pos hy2_pos
  have hcont_int : ContinuousOn (fun τ ↦ laminarDerivProfile Ω s τ ^ 3 * slY2 Ω s μ τ)
      (Icc (0 : ℝ) p) :=
    (((continuousOn_laminarDerivProfile hΩ hs).pow 3).mono
      (Icc_subset_Icc_right (hp.2.trans hη_mem.2.le))).mul
      (((continuous_slY2 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp.1.le
    (f := slY1 Ω s μ) (f' := fun τ ↦ laminarDerivProfile Ω s τ ^ 3 * slY2 Ω s μ τ)
    (fun τ hτ ↦ (hasDerivWithinAt_slY1_Icc hΩ hs μ
      ⟨hτ.1, hτ.2.trans (hp.2.trans hη_mem.2.le)⟩).mono
      (Icc_subset_Icc_right (hp.2.trans hη_mem.2.le)))
    hcont_int
  rw [slY1_zero, sub_zero] at hint
  rw [← hint]
  exact intervalIntegral.integral_pos hp.1 hcont_int
    (fun τ hτ ↦ (hderiv_pos τ (Ioc_subset_Icc_self hτ)).le)
    ⟨p, right_mem_Icc.mpr hp.1.le, hderiv_pos p (right_mem_Icc.mpr hp.1.le)⟩

/-- Openness of the set of parameters $\mu$ for which $y_1(\mu, \cdot) > 0$ on $(0, 1]$. -/
private lemma exists_nhds_pos_on_Ioc_slY1 {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {μ₀ : ℝ}
    (hpos : ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ₀ p) :
    ∃ δ > 0, ∀ μ : ℝ, |μ - μ₀| < δ → ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ p := by
  obtain ⟨δ₁, hδ₁, η, hη, hnear⟩ := exists_pos_near_zero_slY1 hΩ hs μ₀
  have hcont_y1 : Continuous (fun z : ℝ × ℝ ↦ slY1 Ω s z.1 z.2) := continuous_slY1 hΩ hs
  have hcomp_Icc : IsCompact (Icc η 1) := isCompact_Icc
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp_Icc.exists_isMinOn ⟨η, left_mem_Icc.mpr hη.2.le⟩
    ((hcont_y1.comp (continuous_const.prodMk continuous_id)).continuousOn)
  have hm_pos : 0 < slY1 Ω s μ₀ p₀ := hpos p₀ ⟨hη.1.trans_le hp₀_mem.1, hp₀_mem.2⟩
  let m : ℝ := slY1 Ω s μ₀ p₀
  have hloc : ∀ p ∈ Icc η 1, ∃ r > 0, ∀ μ : ℝ, |μ - μ₀| < r →
      ∀ p' ∈ Icc η 1, |p' - p| < r → m / 2 < slY1 Ω s μ p' := by
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hcont_y1.continuousAt (x := (μ₀, p)))
      (m / 2) (half_pos hm_pos)
    refine ⟨r, hr, fun μ hμ p' _ hp' ↦ ?_⟩
    have hdist : dist (μ, p') (μ₀, p) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hμ hp'
    have hclose := hball hdist
    rw [Real.dist_eq] at hclose
    have hge : m ≤ slY1 Ω s μ₀ p := hp₀_min hp
    linarith [(abs_lt.mp hclose).1]
  choose r hr hprop using fun p : Icc η 1 ↦ hloc p.1 p.2
  obtain ⟨t, ht_cov⟩ := hcomp_Icc.elim_finite_subcover
    (fun p : Icc η 1 ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr ⟨p, hp⟩)⟩)
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hmem := ht_cov (left_mem_Icc.mpr hη.2.le)
    simp [h] at hmem
  let δ₂ : ℝ := t.inf' ht_ne r
  have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hr p
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ p hp ↦ ?_⟩
  by_cases hpη : p ≤ η
  · exact hnear μ (hμ.trans_le (min_le_left _ _)) p ⟨hp.1, hpη⟩
  · push Not at hpη
    have hp_Icc : p ∈ Icc η 1 := ⟨hpη.le, hp.2⟩
    obtain ⟨q, hqt, hp_ball⟩ := mem_iUnion₂.mp (ht_cov hp_Icc)
    have hμ_r : |μ - μ₀| < r q :=
      (hμ.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le r hqt)
    have hp_r : |p - q.1| < r q := by simpa [Metric.mem_ball, Real.dist_eq] using hp_ball
    exact (half_pos hm_pos).trans (hprop q μ hμ_r p hp_Icc hp_r)

/-- For sufficiently large $\mu > 0$, Sturm–Picone comparison forces $y_1(\mu, \cdot)$ to vanish
in $(0, 1)$. -/
private lemma exists_zero_slY1_large_mu {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    ∃ μ > 0, ∃ p ∈ Ioo (0 : ℝ) 1, slY1 Ω s μ p = 0 := by
  have hcontHp := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcontHp
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcontHp
  let m : ℝ := laminarDerivProfile Ω s pmin
  let M : ℝ := laminarDerivProfile Ω s pmax
  have hm_pos : 0 < m := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  have hM_pos : 0 < M := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  let c₁ : ℝ := (m ^ 3)⁻¹
  let q₁c : ℝ := c₁ * Real.pi ^ 2
  let μ : ℝ := M * (q₁c + 1)
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (pow_pos hm_pos 3)
  have hμ_pos : 0 < μ := by positivity
  have hq_ge : ∀ p ∈ Icc (0 : ℝ) 1, q₁c + 1 ≤ μ * (laminarDerivProfile Ω s p)⁻¹ := by
    intro p hp
    have hHp_pos : 0 < laminarDerivProfile Ω s p := laminarDerivProfile_pos (hs.radicand_pos hp)
    have hge : 1 ≤ M * (laminarDerivProfile Ω s p)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hHp_pos]
      exact hpmax hp
    have hfac : μ * (laminarDerivProfile Ω s p)⁻¹ =
        (q₁c + 1) * (M * (laminarDerivProfile Ω s p)⁻¹) := by dsimp [μ]; ring
    rw [hfac]
    nlinarith [show (0 : ℝ) < q₁c + 1 by positivity]
  have hsin_sol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ c₁) (fun _ ↦ q₁c)
      (fun t ↦ Real.sin (Real.pi * t)) (fun t ↦ c₁ * Real.pi * Real.cos (Real.pi * t))
      (Icc (0 : ℝ) 1) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t _
    have hmul : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    refine ⟨hc₁_pos, ?_, ?_⟩
    · refine ((Real.hasDerivAt_sin (Real.pi * t)).comp t hmul).hasDerivWithinAt.congr_deriv ?_
      field_simp [hc₁_pos.ne']
    · have hd := (((Real.hasDerivAt_cos (Real.pi * t)).comp t hmul).const_mul
        (c₁ * Real.pi)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      refine hd.congr_deriv ?_
      dsimp [q₁c]
      ring
  have hcont_q2 : ContinuousOn (fun p ↦ μ * (laminarDerivProfile Ω s p)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (hcontHp.inv₀ fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
  have hcomp := ODE.exists_mem_Ioo_eq_zero_of_lt_q (a := (0 : ℝ)) (b := 1) zero_lt_one
    continuousOn_const continuousOn_const
    ((hcontHp.pow 3).inv₀ fun p hp ↦ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne')
    hcont_q2
    (fun p hp ↦ inv_anti₀ (pow_pos hm_pos 3) (pow_le_pow_left₀ hm_pos.le (hpmin hp) 3))
    (fun p hp ↦ by linarith [hq_ge p hp])
    hsin_sol (isSturmLiouvilleSolOn_slY hΩ hs μ)
    (by simp) (by simp)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by linarith [hq_ge (1 / 2) ⟨by norm_num, by norm_num⟩], by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact one_ne_zero⟩
  exact ⟨μ, hμ_pos, hcomp⟩

/-- Existence of the first Dirichlet eigenvalue $\mu_D > 0$: $y_1(\mu, p) > 0$ on $(0, 1]$ for all
$\mu \in [0, \mu_D)$, $y_1(\mu_D, 1) = 0$, and $y_2(\mu_D, 1) < 0$. -/
private lemma exists_first_dirichlet_eigenvalue {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    ∃ μD > 0,
      (∀ μ ∈ Ico (0 : ℝ) μD, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ p) ∧
      slY1 Ω s μD 1 = 0 ∧ slY2 Ω s μD 1 < 0 := by
  let Z : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ ∃ p ∈ Ioc (0 : ℝ) 1, slY1 Ω s μ p = 0}
  obtain ⟨μ_big, hμ_big_pos, p_big, hp_big, hzero_big⟩ := exists_zero_slY1_large_mu hΩ hs
  have hZ_ne : Z.Nonempty := ⟨μ_big, hμ_big_pos.le, p_big, Ioo_subset_Ioc_self hp_big, hzero_big⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hμ ↦ hμ.1⟩
  let μD : ℝ := sInf Z
  have hpos_below : ∀ μ ∈ Ico (0 : ℝ) μD, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ p := by
    intro μ hμ p hp
    have hnot_zero : ∀ p' ∈ Ioc (0 : ℝ) 1, slY1 Ω s μ p' ≠ 0 := fun p' hp' hz ↦
      not_lt_of_ge (csInf_le hZ_bdd ⟨hμ.1, p', hp', hz⟩) hμ.2
    obtain ⟨δ₀, hδ₀, η, hη, hnear⟩ := exists_pos_near_zero_slY1 hΩ hs μ
    have hη_pos : 0 < slY1 Ω s μ η := hnear μ (by simp [hδ₀]) η ⟨hη.1, le_rfl⟩
    by_contra hle
    push Not at hle
    have hlt : slY1 Ω s μ p < 0 := lt_of_le_of_ne hle (hnot_zero p hp)
    rcases le_total p η with hpe | hep
    · exact not_lt_of_ge hlt.le (hnear μ (by simp [hδ₀]) p ⟨hp.1, hpe⟩)
    · have hcont' : ContinuousOn (slY1 Ω s μ) (Icc η p) :=
        ((continuous_slY1 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨p', hp'_mem, hp'_eq⟩ := intermediate_value_Icc' hep hcont' ⟨hlt.le, hη_pos.le⟩
      exact hnot_zero p' ⟨hη.1.trans_le hp'_mem.1, hp'_mem.2.trans hp.2⟩ hp'_eq
  have hμD_pos : 0 < μD := by
    obtain ⟨δ, hδ, hopen⟩ :=
      exists_nhds_pos_on_Ioc_slY1 hΩ hs (fun p hp ↦ slY1_zero_mu_pos hΩ hs hp)
    have hle : δ ≤ μD := le_csInf hZ_ne fun μ hμ ↦ by
      by_contra hlt
      push Not at hlt
      obtain ⟨p, hp, hzero⟩ := hμ.2
      have hμ_abs : |μ - 0| < δ := by rwa [sub_zero, abs_of_nonneg hμ.1]
      exact (hopen μ hμ_abs p hp).ne' hzero
    exact hδ.trans_le hle
  have hseq : ∀ n : ℕ, ∃ μ ∈ Z, μ < μD + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_csInf_lt hZ_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose μSeq hμSeq_mem hμSeq_lt using hseq
  choose pSeq hpSeq_mem hpSeq_zero using fun n ↦ (hμSeq_mem n).2
  have hμSeq_tend : Tendsto μSeq atTop (𝓝 μD) := by
    have hlim : Tendsto (fun n : ℕ ↦ μD + 1 / ((n : ℝ) + 1)) atTop (𝓝 μD) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ csInf_le hZ_bdd (hμSeq_mem n)) (fun n ↦ (hμSeq_lt n).le)
  obtain ⟨pStar, hpStar_Icc, φ, hφ_mono, hpSeq_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun n ↦ Ioc_subset_Icc_self (hpSeq_mem n))
  have hpair_tend : Tendsto (fun n ↦ (μSeq (φ n), pSeq (φ n))) atTop (𝓝 (μD, pStar)) :=
    (hμSeq_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hpSeq_tend
  have hpStar_zero : slY1 Ω s μD pStar = 0 := by
    have ht := ((continuous_slY1 hΩ hs).continuousAt (x := (μD, pStar))).tendsto.comp hpair_tend
    have hzero_tend : Tendsto
        ((fun z : ℝ × ℝ ↦ slY1 Ω s z.1 z.2) ∘ fun n ↦ (μSeq (φ n), pSeq (φ n)))
        atTop (𝓝 (0 : ℝ)) := by
      simp [Function.comp_def, hpSeq_zero]
    exact tendsto_nhds_unique ht hzero_tend
  obtain ⟨δD, hδD, ηD, hηD, hnearD⟩ := exists_pos_near_zero_slY1 hΩ hs μD
  have hpStar_pos : 0 < pStar := by
    have hμ_close : ∀ᶠ n in atTop, |μSeq (φ n) - μD| < δD := by
      have hball := (hμSeq_tend.comp hφ_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds μD hδD)
      exact hball.mono fun n hn ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hn
    have hev : ∀ᶠ n in atTop, ηD ≤ pSeq (φ n) := by
      filter_upwards [hμ_close] with n hn
      by_contra hlt
      push Not at hlt
      exact (hnearD (μSeq (φ n)) hn (pSeq (φ n)) ⟨(hpSeq_mem (φ n)).1, hlt.le⟩).ne'
        (hpSeq_zero (φ n))
    exact hηD.1.trans_le (ge_of_tendsto hpSeq_tend hev)
  have hnonneg_μD : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ slY1 Ω s μD p :=
    slY1_nonneg_of_pos_below hΩ hs hμD_pos hpos_below
  have hsolD := isSturmLiouvilleSolOn_slY hΩ hs μD
  have hcont_p_wt : ContinuousOn (fun p ↦ (laminarDerivProfile Ω s p ^ 3)⁻¹) (Icc (0 : ℝ) 1) :=
    ((continuousOn_laminarDerivProfile hΩ hs).pow 3).inv₀ fun p hp ↦
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne'
  have hcont_q_pot : ContinuousOn (fun p ↦ μD * (laminarDerivProfile Ω s p)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_laminarDerivProfile hΩ hs).inv₀ fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
  have hy2_ne_zero : ∀ p ∈ Icc (0 : ℝ) 1, slY1 Ω s μD p = 0 → slY2 Ω s μD p ≠ 0 := by
    intro p hp hz1 hz2
    have hall := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn hcont_p_wt hcont_q_pot hsolD hp hz1 hz2
    have h0 := (hall 0 (left_mem_Icc.mpr zero_le_one)).2
    rw [slY2_zero] at h0
    exact one_ne_zero h0
  have hpStar_eq_one : pStar = 1 := by
    by_contra hne
    have hpStar_lt : pStar < 1 := lt_of_le_of_ne hpStar_Icc.2 hne
    have hmin : IsLocalMin (slY1 Ω s μD) pStar := by
      filter_upwards [Icc_mem_nhds hpStar_pos hpStar_lt] with p hp
      rw [hpStar_zero]; exact hnonneg_μD p hp
    have hd_eq := (hasDerivAt_slY1 hΩ hs μD pStar).deriv
    rw [clamp01_eq_self hpStar_Icc, hmin.deriv_eq_zero] at hd_eq
    have hHp_ne : laminarDerivProfile Ω s pStar ^ 3 ≠ 0 :=
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hpStar_Icc)) 3).ne'
    exact hy2_ne_zero pStar hpStar_Icc hpStar_zero ((mul_eq_zero.mp hd_eq.symm).resolve_left hHp_ne)
  subst hpStar_eq_one
  have hy2_neg : slY2 Ω s μD 1 < 0 := by
    have hne : slY2 Ω s μD 1 ≠ 0 := hy2_ne_zero 1 (right_mem_Icc.mpr zero_le_one) hpStar_zero
    refine lt_of_le_of_ne ?_ hne
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_slY1 hΩ hs μD 1)
    rw [clamp01_eq_self (right_mem_Icc.mpr zero_le_one)] at hslope
    let pSeq' : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hpSeq'_tend : Tendsto pSeq' atTop (𝓝[≠] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_add_two,
        Eventually.of_forall fun n ↦ ne_of_lt (sub_lt_self 1 (by positivity))⟩
    have hle0 : laminarDerivProfile Ω s 1 ^ 3 * slY2 Ω s μD 1 ≤ 0 := by
      refine le_of_tendsto (hslope.comp hpSeq'_tend) (Eventually.of_forall fun n ↦ ?_)
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hp_mem : pSeq' n ∈ Icc (0 : ℝ) 1 :=
        ⟨by dsimp [pSeq']; linarith, by dsimp [pSeq']; linarith⟩
      change slope (slY1 Ω s μD) 1 (pSeq' n) ≤ 0
      rw [slope_def_field, hpStar_zero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hnonneg_μD (pSeq' n) hp_mem)
        (by dsimp [pSeq']; linarith)
    exact nonpos_of_mul_nonpos_right hle0
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3)
  exact ⟨μD, hμD_pos, hpos_below, hpStar_zero, hy2_neg⟩

/-- **Existence of the normalized principal dispersion eigenpair** $(\lambda_1, \varphi_1)$ with
$\varphi_1(1) = 1$ in the supercritical regime $I(s) < 1$. -/
theorem exists_isPrincipalDispersionEigenpair {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hdisp : laminarDispersionIntegral Ω s < 1) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ), IsPrincipalDispersionEigenpair Ω s lam φ ∧ φ 1 = 1 := by
  obtain ⟨μD, hμD_pos, hpos_below, hy1D, hy2D⟩ := exists_first_dirichlet_eigenvalue hΩ hs
  let D : ℝ → ℝ := fun μ ↦ slY2 Ω s μ 1 - slY1 Ω s μ 1
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) μD) :=
    (((continuous_slY2 hΩ hs).comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_slY1 hΩ hs).comp (continuous_id.prodMk continuous_const))).continuousOn
  have hD0 : 0 < D 0 := by
    dsimp [D]
    rw [slY2_zero_mu hΩ hs 1, slY1_zero_mu_eq_integral hΩ hs (right_mem_Icc.mpr zero_le_one)]
    rw [laminarDispersionIntegral_apply] at hdisp; linarith
  have hDD : D μD < 0 := by dsimp [D]; rw [hy1D, sub_zero]; exact hy2D
  obtain ⟨μ₁, hμ₁_mem, hDμ₁⟩ := intermediate_value_Icc' hμD_pos.le hD_cont ⟨hDD.le, hD0.le⟩
  have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁_mem.1 (fun h ↦ by rw [← h] at hDμ₁; linarith)
  have hμ₁_lt : μ₁ < μD := lt_of_le_of_ne hμ₁_mem.2 (fun h ↦ by rw [h] at hDμ₁; linarith)
  have hpos_y1 : ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ₁ p := hpos_below μ₁ ⟨hμ₁_pos.le, hμ₁_lt⟩
  have hc_pos : 0 < slY1 Ω s μ₁ 1 := hpos_y1 1 (right_mem_Ioc.mpr zero_lt_one)
  let c : ℝ := slY1 Ω s μ₁ 1
  let lam : ℝ := Real.sqrt μ₁
  let φ : ℝ → ℝ := fun p ↦ slY1 Ω s μ₁ p / c
  have hlam_sq : lam ^ 2 = μ₁ := Real.sq_sqrt hμ₁_pos.le
  have hφ_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (laminarDerivProfile Ω s p ^ 3 * slY2 Ω s μ₁ p / c) (Icc (0 : ℝ) 1) p :=
    fun p hp ↦ (hasDerivWithinAt_slY1_Icc hΩ hs μ₁ hp).div_const c
  have hφ_derivWithin : ∀ p ∈ Icc (0 : ℝ) 1,
      derivWithin φ (Icc (0 : ℝ) 1) p = laminarDerivProfile Ω s p ^ 3 * slY2 Ω s μ₁ p / c :=
    fun p hp ↦ (hφ_deriv p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hφ_cd1 : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun p hp ↦ (hφ_deriv p hp).differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (fun p ↦ laminarDerivProfile Ω s p ^ 3 * slY2 Ω s μ₁ p / c)
        (Icc (0 : ℝ) 1) :=
      (((continuousOn_laminarDerivProfile hΩ hs).pow 3).mul
        ((continuous_slY2 hΩ hs).comp
          (continuous_const.prodMk continuous_id)).continuousOn).div_const c
    exact hcont.congr fun p hp ↦ hφ_derivWithin p hp
  have hφ_one : φ 1 = 1 := div_self hc_pos.ne'
  refine ⟨lam, φ, ?_, hφ_one⟩
  rw [isPrincipalDispersionEigenpair_iff, isDispersionRobinEigenpair_iff]
  refine ⟨Real.sqrt_pos.mpr hμ₁_pos,
    ⟨hφ_cd1, ⟨1, right_mem_Icc.mpr zero_le_one, by rw [hφ_one]; exact one_ne_zero⟩,
      by simp [φ, slY1_zero], ?_, ?_⟩, fun p hp ↦ div_pos (hpos_y1 p hp) hc_pos⟩
  · rw [hφ_derivWithin 1 (right_mem_Icc.mpr zero_le_one), hφ_one, mul_one,
      show slY2 Ω s μ₁ 1 = c from sub_eq_zero.mp hDμ₁, mul_div_cancel_right₀ _ hc_pos.ne']
  · intro p hp
    have hcongr : EqOn (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / laminarDerivProfile Ω s τ ^ 3)
        (fun τ ↦ slY2 Ω s μ₁ τ / c) (Icc (0 : ℝ) 1) := by
      intro τ hτ
      dsimp only
      have hHp_ne : laminarDerivProfile Ω s τ ≠ 0 :=
        (laminarDerivProfile_pos (hs.radicand_pos hτ)).ne'
      rw [hφ_derivWithin τ hτ]
      field_simp [hHp_ne, hc_pos.ne']
    have hd := (hasDerivWithinAt_slY2_Icc hΩ hs μ₁ hp).div_const c
    refine (hd.congr hcongr (hcongr hp)).congr_deriv ?_
    rw [hlam_sq]; dsimp [φ]
    field_simp [(laminarDerivProfile_pos (hs.radicand_pos hp)).ne', hc_pos.ne']

end ShootingFamily

/-! ### $C^2$ regularity of the principal eigenfunction and explicit spectral gap -/

section SpectralGap

/-- For a continuous vorticity $\omega$ on $[0, 1]$, any principal dispersion eigenfunction
$\varphi_1$ is $C^2([0, 1])$ and satisfies the non-divergence Sturm–Liouville ODE
$H_p^{-2} \varphi_1'' - 3 \omega \varphi_1' + \lambda_1^2 \varphi_1 = 0$ on $[0, 1]$. -/
theorem IsPrincipalDispersionEigenpair.contDiffOn_two {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ) :
    ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (derivWithin φ (Icc (0 : ℝ) 1))
          (3 * ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 2 *
              derivWithin φ (Icc (0 : ℝ) 1) p -
            lam ^ 2 * laminarDerivProfile (vorticityPrimitive ω) s p ^ 2 * φ p)
          (Icc (0 : ℝ) 1) p := by
  set Ω := vorticityPrimitive ω
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hflux_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / laminarDerivProfile Ω s τ ^ 3)
        (-lam ^ 2 * (φ p / laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) p := hpe.robin.2.2.2.2
  refine contDiffOn_two_Icc_of_hasDerivWithinAt (f := φ)
    (f' := derivWithin φ (Icc (0 : ℝ) 1))
    (fun p hp ↦ hpe.robin.hasDerivWithinAt_phi hp) (fun p hp ↦ ?_) ?_
  · have hHp3_d : HasDerivWithinAt (fun τ ↦ laminarDerivProfile Ω s τ ^ 3)
        (3 * laminarDerivProfile Ω s p ^ 2 * (ω p * laminarDerivProfile Ω s p ^ 3))
        (Icc (0 : ℝ) 1) p :=
      ((hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp).pow 3).congr_deriv (by norm_num; rfl)
    have hprod := (hflux_deriv p hp).mul hHp3_d
    have hcongr : EqOn (fun τ ↦
        (derivWithin φ (Icc (0 : ℝ) 1) τ / laminarDerivProfile Ω s τ ^ 3) *
          laminarDerivProfile Ω s τ ^ 3) (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      fun τ hτ ↦ div_mul_cancel₀ _
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hτ)) 3).ne'
    refine (hprod.congr (fun τ hτ ↦ (hcongr hτ).symm) (hcongr hp).symm).congr_deriv ?_
    exact (fun H (hne : H ≠ 0) ↦ by field_simp [hne]; ring) (laminarDerivProfile Ω s p)
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  · exact (((continuousOn_const.mul hω).mul (hHp_cont.pow 2)).mul
      hpe.robin.continuousOn_derivWithin).sub
      ((continuousOn_const.mul (hHp_cont.pow 2)).mul hpe.robin.continuousOn_phi)

/-- **Explicit Sturm–Liouville spectral gap inequality**: for any principal dispersion eigenpair
$(\lambda_1, \varphi_1)$, there exists $\delta_\mu > 0$ depending only on
$(\Omega, s, \lambda_1, \varphi_1)$ such that every $u \in C^1([0, 1])$ with $u(0) = 0$ and
$\int_0^1 \frac{u \varphi_1}{H_p} = 0$ satisfies
$\int_0^1 \frac{(u')^2}{H_p^3} - u(1)^2 \ge (\lambda_1^2 + \delta_\mu) \int_0^1 \frac{u^2}{H_p}$.
-/
theorem exists_spectral_gap_of_isPrincipalDispersionEigenpair {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hpe : IsPrincipalDispersionEigenpair Ω s lam φ) :
    ∃ δμ > 0, ∀ u : ℝ → ℝ,
      ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1) → u 0 = 0 →
      (∫ p in (0 : ℝ)..1, u p * φ p / laminarDerivProfile Ω s p) = 0 →
      (lam ^ 2 + δμ) * (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) ≤
        (∫ p in (0 : ℝ)..1,
            derivWithin u (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) -
          u 1 ^ 2 := by
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let m : ℝ := laminarDerivProfile Ω s pmin
  let M : ℝ := laminarDerivProfile Ω s pmax
  have hm_pos : 0 < m := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  have hM_pos : 0 < M := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hpe.exists_pos_mul_le_phi hΩ hs
  obtain ⟨pφm, _, hpφm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hpe.robin.continuousOn_derivWithin.abs
  let C₁ : ℝ := max (|derivWithin φ (Icc (0 : ℝ) 1) pφm|) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le_C₁ : ∀ p ∈ Icc (0 : ℝ) 1, φ p ≤ C₁ * p := by
    intro p hp
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp.1
      (fun τ hτ ↦ (hpe.robin.hasDerivWithinAt_phi ⟨hτ.1, hτ.2.trans hp.2⟩).mono
        (Icc_subset_Icc_right hp.2))
      (hpe.robin.continuousOn_derivWithin.mono (Icc_subset_Icc_right hp.2))
    rw [hpe.robin.2.2.1, sub_zero] at hint
    rw [← hint]
    calc ∫ τ in (0 : ℝ)..p, derivWithin φ (Icc (0 : ℝ) 1) τ
        ≤ ∫ _ in (0 : ℝ)..p, C₁ :=
          intervalIntegral.integral_mono_on hp.1
            ((hpe.robin.continuousOn_derivWithin.mono
              (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
            intervalIntegrable_const fun τ hτ ↦
              (le_abs_self _).trans ((hpφm ⟨hτ.1, hτ.2.trans hp.2⟩).trans (le_max_left _ _))
      _ = C₁ * p := by simp [mul_comm]
  let δμ : ℝ := 2 * m * c₁ ^ 2 / (M ^ 3 * C₁ ^ 2)
  have hδμ_pos : 0 < δμ := by positivity
  refine ⟨δμ, hδμ_pos, fun u hu hu0 horth ↦ ?_⟩
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := hu.continuousOn
  have hu'_cont : ContinuousOn (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hu |>.2
  have hu_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (derivWithin u (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hu).1 p hp
      |>.hasDerivWithinAt
  obtain ⟨pum, _, hpum⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hu'_cont.abs
  let Lu : ℝ := |derivWithin u (Icc (0 : ℝ) 1) pum|
  have hLu_nn : 0 ≤ Lu := abs_nonneg _
  have hu_lip : ∀ p ∈ Icc (0 : ℝ) 1, |u p| ≤ Lu * p := by
    intro p hp
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp.1
      (fun τ hτ ↦ (hu_deriv τ ⟨hτ.1, hτ.2.trans hp.2⟩).mono (Icc_subset_Icc_right hp.2))
      (hu'_cont.mono (Icc_subset_Icc_right hp.2))
    rw [hu0, sub_zero] at hint
    rw [← hint]
    calc |∫ τ in (0 : ℝ)..p, derivWithin u (Icc (0 : ℝ) 1) τ|
        ≤ ∫ τ in (0 : ℝ)..p, |derivWithin u (Icc (0 : ℝ) 1) τ| :=
          intervalIntegral.abs_integral_le_integral_abs hp.1
      _ ≤ ∫ _ in (0 : ℝ)..p, Lu :=
          intervalIntegral.integral_mono_on hp.1
            ((hu'_cont.abs.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
            intervalIntegrable_const fun τ hτ ↦ hpum ⟨hτ.1, hτ.2.trans hp.2⟩
      _ = Lu * p := by simp [mul_comm]
  let fE : ℝ → ℝ := fun p ↦ derivWithin u (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3
  let fA : ℝ → ℝ := fun p ↦ u p ^ 2 / laminarDerivProfile Ω s p
  let fB : ℝ → ℝ := fun p ↦ u p * φ p / laminarDerivProfile Ω s p
  let fN : ℝ → ℝ := fun p ↦ φ p ^ 2 / laminarDerivProfile Ω s p
  have hfE_cont : ContinuousOn fE (Icc (0 : ℝ) 1) :=
    (hu'_cont.pow 2).div (hHp_cont.pow 3) fun p hp ↦
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne'
  have hfA_cont : ContinuousOn fA (Icc (0 : ℝ) 1) :=
    (hu_cont.pow 2).div hHp_cont fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hfB_cont : ContinuousOn fB (Icc (0 : ℝ) 1) :=
    (hu_cont.mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hfN_cont : ContinuousOn fN (Icc (0 : ℝ) 1) :=
    (hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have htrunc : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      2 * (∫ p in ε..1, fN p) * (∫ p in ε..1, fA p) - 2 * (∫ p in ε..1, fB p) ^ 2 ≤
        (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in ε..1, fN p) *
          ((∫ p in ε..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in ε..1, fA p) +
            u ε ^ 2 / φ ε * (derivWithin φ (Icc (0 : ℝ) 1) ε / laminarDerivProfile Ω s ε ^ 3)) := by
    intro ε hε
    have hε_le1 : ε ≤ 1 := by linarith [hε.2]
    have hsub : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hε.1.le
    have hφ_pos_eps : ∀ p ∈ Icc ε 1, 0 < φ p := fun p hp ↦
      hpe.phi_pos ⟨hε.1.trans_le hp.1, hp.2⟩
    let η : ℝ → ℝ := fun p ↦ u p / φ p
    let η' : ℝ → ℝ := fun p ↦
      (derivWithin u (Icc (0 : ℝ) 1) p * φ p - u p * derivWithin φ (Icc (0 : ℝ) 1) p) / φ p ^ 2
    have hη_deriv : ∀ p ∈ Icc ε 1, HasDerivWithinAt η (η' p) (Icc ε 1) p := fun p hp ↦
      ((hu_deriv p (hsub hp)).mono hsub).div
        ((hpe.robin.hasDerivWithinAt_phi (hsub hp)).mono hsub) (hφ_pos_eps p hp).ne'
    have hη'_cont : ContinuousOn η' (Icc ε 1) :=
      (((hu'_cont.mono hsub).mul (hpe.robin.continuousOn_phi.mono hsub)).sub
        ((hu_cont.mono hsub).mul (hpe.robin.continuousOn_derivWithin.mono hsub))).div
        ((hpe.robin.continuousOn_phi.mono hsub).pow 2) fun p hp ↦
          (pow_pos (hφ_pos_eps p hp) 2).ne'
    let fI : ℝ → ℝ := fun p ↦ φ p ^ 2 * η' p ^ 2 / laminarDerivProfile Ω s p ^ 3
    have hfI_cont : ContinuousOn fI (Icc ε 1) :=
      (((hpe.robin.continuousOn_phi.mono hsub).pow 2).mul (hη'_cont.pow 2)).div
        ((hHp_cont.mono hsub).pow 3) fun p hp ↦
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))) 3).ne'
    let Iε : ℝ := ∫ p in ε..1, fI p
    have hIε_nonneg : 0 ≤ Iε :=
      intervalIntegral.integral_nonneg hε_le1 fun p hp ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))) 3).le
    have hpicone : Iε = (∫ p in ε..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in ε..1, fA p) +
        u ε ^ 2 / φ ε * (derivWithin φ (Icc (0 : ℝ) 1) ε / laminarDerivProfile Ω s ε ^ 3) := by
      let G : ℝ → ℝ := fun p ↦
        u p ^ 2 / φ p * (derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3)
      have hG_deriv : ∀ p ∈ Icc ε 1,
          HasDerivWithinAt G (fE p - fI p - lam ^ 2 * fA p) (Icc ε 1) p := by
        intro p hp
        have hu_d := (hu_deriv p (hsub hp)).mono hsub
        have hd_sq : HasDerivWithinAt (fun τ ↦ u τ ^ 2)
            (2 * u p * derivWithin u (Icc (0 : ℝ) 1) p) (Icc ε 1) p :=
          ((hu_d.mul hu_d).congr (fun τ _ ↦ sq (u τ)) (sq (u p))).congr_deriv (by ring)
        have h1 := hd_sq.div ((hpe.robin.hasDerivWithinAt_phi (hsub hp)).mono hsub)
          (hφ_pos_eps p hp).ne'
        have h2 := (hpe.robin.2.2.2.2 p (hsub hp)).mono hsub
        refine (h1.mul h2).congr_deriv ?_
        have hφne : φ p ≠ 0 := (hφ_pos_eps p hp).ne'
        have hHpne : laminarDerivProfile Ω s p ≠ 0 :=
          (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))).ne'
        dsimp [fE, fI, fA, η']
        field_simp [hφne, hHpne]; ring
      have hint_G := integral_eq_sub_of_hasDerivWithinAt_Icc hε_le1 hG_deriv
        (((hfE_cont.mono hsub).sub hfI_cont).sub (continuousOn_const.mul (hfA_cont.mono hsub)))
      have hG1 : G 1 = u 1 ^ 2 := by
        change u 1 ^ 2 / φ 1 *
          (derivWithin φ (Icc (0 : ℝ) 1) 1 / laminarDerivProfile Ω s 1 ^ 3) = u 1 ^ 2
        have hφ1_ne : φ 1 ≠ 0 := (hφ_pos_eps 1 (right_mem_Icc.mpr hε_le1)).ne'
        have hHp1_ne : laminarDerivProfile Ω s 1 ^ 3 ≠ 0 :=
          (pow_pos (laminarDerivProfile_pos
            (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3).ne'
        rw [hpe.robin.2.2.2.1, mul_div_cancel_left₀ _ hHp1_ne, div_mul_cancel₀ _ hφ1_ne]
      have hiE : IntervalIntegrable fE volume ε 1 :=
        (hfE_cont.mono hsub).intervalIntegrable_of_Icc hε_le1
      have hiI : IntervalIntegrable fI volume ε 1 := hfI_cont.intervalIntegrable_of_Icc hε_le1
      have hiA' : IntervalIntegrable (fun p ↦ lam ^ 2 * fA p) volume ε 1 :=
        (continuousOn_const.mul (hfA_cont.mono hsub)).intervalIntegrable_of_Icc hε_le1
      rw [intervalIntegral.integral_sub (hiE.sub hiI) hiA',
        intervalIntegral.integral_sub hiE hiI, intervalIntegral.integral_const_mul, hG1] at hint_G
      dsimp [Iε, G] at hint_G ⊢
      linarith
    have hdiff_ord : ∀ p q : ℝ, ε ≤ p → p ≤ q → q ≤ 1 →
        (η q - η p) ^ 2 ≤ (M ^ 3 / c₁ ^ 2) * (1 / p) * Iε := by
      intro p q hεp hpq hq1
      have hp_pos : 0 < p := hε.1.trans_le hεp
      have hsub_pq : Icc p q ⊆ Icc ε 1 := Icc_subset_Icc hεp hq1
      have hint_η := integral_eq_sub_of_hasDerivWithinAt_Icc hpq
        (fun τ hτ ↦ (hη_deriv τ (hsub_pq hτ)).mono hsub_pq) (hη'_cont.mono hsub_pq)
      let g₁ : ℝ → ℝ := fun τ ↦ Real.sqrt (laminarDerivProfile Ω s τ ^ 3 / φ τ ^ 2)
      let g₂ : ℝ → ℝ := fun τ ↦ Real.sqrt (fI τ)
      have hg₁_cont : ContinuousOn g₁ (Icc p q) :=
        (((hHp_cont.mono (hsub_pq.trans hsub)).pow 3).div
          ((hpe.robin.continuousOn_phi.mono (hsub_pq.trans hsub)).pow 2)
          fun τ hτ ↦ (pow_pos (hφ_pos_eps τ (hsub_pq hτ)) 2).ne').sqrt
      have hg₂_cont : ContinuousOn g₂ (Icc p q) := (hfI_cont.mono hsub_pq).sqrt
      have hη'_le : ∀ τ ∈ Icc p q, |η' τ| ≤ g₁ τ * g₂ τ := by
        intro τ hτ
        have hHp_pos : 0 < laminarDerivProfile Ω s τ :=
          laminarDerivProfile_pos (hs.radicand_pos (hsub (hsub_pq hτ)))
        have hφ_pos : 0 < φ τ := hφ_pos_eps τ (hsub_pq hτ)
        dsimp only [g₁, g₂, fI]
        rw [← Real.sqrt_mul (by positivity)]
        have hsimp : laminarDerivProfile Ω s τ ^ 3 / φ τ ^ 2 *
            (φ τ ^ 2 * η' τ ^ 2 / laminarDerivProfile Ω s τ ^ 3) = η' τ ^ 2 := by
          field_simp [hHp_pos.ne', hφ_pos.ne']
        rw [hsimp, Real.sqrt_sq_eq_abs]
      have hInt1 : ∫ τ in p..q, g₁ τ ^ 2 ≤ (M ^ 3 / c₁ ^ 2) * (1 / p) := by
        have hstep1 : ∫ τ in p..q, g₁ τ ^ 2 ≤ ∫ τ in p..q, (M ^ 3 / c₁ ^ 2) * (τ ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on hpq
            ((hg₁_cont.pow 2).intervalIntegrable_of_Icc hpq)
            ((continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
              fun τ (hτ : τ ∈ Icc p q) ↦
                (pow_pos (hp_pos.trans_le hτ.1) 2).ne')).intervalIntegrable_of_Icc hpq)
            fun τ hτ ↦ ?_
          have hτ_pos : 0 < τ := hp_pos.trans_le hτ.1
          have hHp_pos : 0 < laminarDerivProfile Ω s τ :=
            laminarDerivProfile_pos (hs.radicand_pos (hsub (hsub_pq hτ)))
          have hHp_le : laminarDerivProfile Ω s τ ≤ M := hpmax (hsub (hsub_pq hτ))
          have hφ_ge : c₁ * τ ≤ φ τ := hc₁_le τ (hsub (hsub_pq hτ))
          dsimp only [g₁]
          rw [Real.sq_sqrt (by positivity)]
          calc laminarDerivProfile Ω s τ ^ 3 / φ τ ^ 2
              ≤ M ^ 3 / (c₁ * τ) ^ 2 :=
                div_le_div₀ (by positivity) (pow_le_pow_left₀ hHp_pos.le hHp_le 3)
                  (by positivity) (pow_le_pow_left₀ (by positivity) hφ_ge 2)
            _ = (M ^ 3 / c₁ ^ 2) * (τ ^ 2)⁻¹ := by field_simp [hc₁_pos.ne', hτ_pos.ne']
        have hftc : ∫ τ in p..q, (τ ^ 2)⁻¹ = 1 / p - 1 / q := by
          have hd : ∀ τ ∈ Icc p q,
              HasDerivWithinAt (fun x : ℝ ↦ -(x⁻¹)) ((τ ^ 2)⁻¹) (Icc p q) τ := by
            intro τ hτ
            have hτ_ne : τ ≠ 0 := (hp_pos.trans_le hτ.1).ne'
            exact (((hasDerivAt_inv hτ_ne).neg.hasDerivWithinAt).congr
              (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
          have h := integral_eq_sub_of_hasDerivWithinAt_Icc hpq hd
            ((continuousOn_id.pow 2).inv₀ fun τ (hτ : τ ∈ Icc p q) ↦
              (pow_pos (hp_pos.trans_le hτ.1) 2).ne')
          rw [h]; ring
        rw [intervalIntegral.integral_const_mul, hftc] at hstep1
        have hq_pos : 0 < q := hp_pos.trans_le hpq
        have hsub_le : 1 / p - 1 / q ≤ 1 / p := by linarith [show (0 : ℝ) < 1 / q by positivity]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
      have hInt2 : ∫ τ in p..q, g₂ τ ^ 2 ≤ Iε := by
        have heq_sq : ∫ τ in p..q, g₂ τ ^ 2 = ∫ τ in p..q, fI τ := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hpq] at hτ
          dsimp only [g₂]
          exact Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (hsub (hsub_pq hτ)))) 3).le)
        rw [heq_sq]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((hfI_cont.mono (Icc_subset_Icc hεp hq1)).intervalIntegrable_of_Icc (μ := volume) hpq)
          ((hfI_cont.mono (Icc_subset_Icc (hεp.trans hpq) le_rfl)).intervalIntegrable_of_Icc
            (μ := volume) hq1)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          ((hfI_cont.mono (Icc_subset_Icc le_rfl (hpq.trans hq1))).intervalIntegrable_of_Icc
            (μ := volume) hεp)
          ((hfI_cont.mono (Icc_subset_Icc hεp le_rfl)).intervalIntegrable_of_Icc
            (μ := volume) (hpq.trans hq1))
        have hnn1 : 0 ≤ ∫ τ in ε..p, fI τ :=
          intervalIntegral.integral_nonneg hεp fun τ hτ ↦
            div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (pow_pos (laminarDerivProfile_pos
                (hs.radicand_pos (hsub ⟨hτ.1, hτ.2.trans (hpq.trans hq1)⟩))) 3).le
        have hnn2 : 0 ≤ ∫ τ in q..1, fI τ :=
          intervalIntegral.integral_nonneg hq1 fun τ hτ ↦
            div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (pow_pos (laminarDerivProfile_pos
                (hs.radicand_pos (hsub ⟨hεp.trans (hpq.trans hτ.1), hτ.2⟩))) 3).le
        dsimp [Iε]; linarith
      have habs_le : |η q - η p| ≤ ∫ τ in p..q, g₁ τ * g₂ τ := by
        rw [← hint_η]
        calc |∫ τ in p..q, η' τ|
            ≤ ∫ τ in p..q, |η' τ| := intervalIntegral.abs_integral_le_integral_abs hpq
          _ ≤ ∫ τ in p..q, g₁ τ * g₂ τ :=
              intervalIntegral.integral_mono_on hpq
                ((hη'_cont.mono hsub_pq).abs.intervalIntegrable_of_Icc hpq)
                ((hg₁_cont.mul hg₂_cont).intervalIntegrable_of_Icc hpq) hη'_le
      calc (η q - η p) ^ 2 = |η q - η p| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ τ in p..q, g₁ τ * g₂ τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ ≤ (∫ τ in p..q, g₁ τ ^ 2) * (∫ τ in p..q, g₂ τ ^ 2) :=
            intervalIntegral_mul_sq_le hpq hg₁_cont hg₂_cont
        _ ≤ ((M ^ 3 / c₁ ^ 2) * (1 / p)) * Iε :=
            mul_le_mul hInt1 hInt2 (intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _)
              (by positivity)
    have hdiff_symm : ∀ p ∈ Icc ε 1, ∀ q ∈ Icc ε 1,
        (η p - η q) ^ 2 ≤ (M ^ 3 / c₁ ^ 2) * (1 / p + 1 / q) * Iε := by
      intro p hp q hq
      have hp_pos : 0 < p := hε.1.trans_le hp.1
      have hq_pos : 0 < q := hε.1.trans_le hq.1
      rcases le_total p q with hpq | hqp
      · have h := hdiff_ord p q hp.1 hpq hq.2
        rw [show (η p - η q) ^ 2 = (η q - η p) ^ 2 by ring]
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < 1 / q by positivity])
            (by positivity)) hIε_nonneg)
      · exact (hdiff_ord q p hq.1 hqp hp.2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < 1 / p by positivity])
            (by positivity)) hIε_nonneg)
    let fP : ℝ → ℝ := fun p ↦ fN p / p
    have hfP_cont : ContinuousOn fP (Icc ε 1) :=
      (hfN_cont.mono hsub).div continuousOn_id fun p hp ↦ (hε.1.trans_le hp.1).ne'
    have hP_le : ∫ p in ε..1, fP p ≤ C₁ ^ 2 / (2 * m) := by
      have hstep : ∫ p in ε..1, fP p ≤ ∫ p in ε..1, (C₁ ^ 2 / m) * p := by
        refine intervalIntegral.integral_mono_on hε_le1
          (hfP_cont.intervalIntegrable_of_Icc hε_le1)
          ((continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc hε_le1)
          fun p hp ↦ ?_
        have hp_pos : 0 < p := hε.1.trans_le hp.1
        have hHp_ge : m ≤ laminarDerivProfile Ω s p := hpmin (hsub hp)
        have hφ_le : φ p ≤ C₁ * p := hφ_le_C₁ p (hsub hp)
        dsimp only [fP, fN]
        calc φ p ^ 2 / laminarDerivProfile Ω s p / p
            ≤ (C₁ * p) ^ 2 / m / p := by gcongr; exact (hφ_pos_eps p hp).le
          _ = (C₁ ^ 2 / m) * p := by field_simp [hm_pos.ne', hp_pos.ne']
      have hlin : ∫ p in ε..1, (C₁ ^ 2 / m) * p = (C₁ ^ 2 / m) * ((1 - ε ^ 2) / 2) := by
        rw [intervalIntegral.integral_const_mul]
        have hd : ∀ p ∈ Icc ε 1, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2) p (Icc ε 1) p :=
          fun p _ ↦ (((hasDerivAt_id p).pow 2).div_const 2).hasDerivWithinAt.congr_deriv (by simp)
        rw [integral_eq_sub_of_hasDerivWithinAt_Icc hε_le1 hd continuousOn_id]; ring
      rw [hlin] at hstep
      have h1 : (1 - ε ^ 2) / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg ε]
      calc ∫ p in ε..1, fP p ≤ (C₁ ^ 2 / m) * ((1 - ε ^ 2) / 2) := hstep
        _ ≤ (C₁ ^ 2 / m) * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₁ ^ 2 / (2 * m) := by ring
    have hiA : IntervalIntegrable fA volume ε 1 :=
      (hfA_cont.mono hsub).intervalIntegrable_of_Icc hε_le1
    have hiB : IntervalIntegrable fB volume ε 1 :=
      (hfB_cont.mono hsub).intervalIntegrable_of_Icc hε_le1
    have hiN : IntervalIntegrable fN volume ε 1 :=
      (hfN_cont.mono hsub).intervalIntegrable_of_Icc hε_le1
    have hiP : IntervalIntegrable fP volume ε 1 := hfP_cont.intervalIntegrable_of_Icc hε_le1
    have hinner_le : ∀ q ∈ Icc ε 1,
        (∫ p in ε..1, fA p) * fN q - 2 * (∫ p in ε..1, fB p) * fB q +
            (∫ p in ε..1, fN p) * fA q ≤
          (M ^ 3 / c₁ ^ 2) * Iε * ((∫ p in ε..1, fP p) * fN q + (∫ p in ε..1, fN p) * fP q) := by
      intro q hq
      have hpt : ∀ p ∈ Icc ε 1,
          fA p * fN q - 2 * fB p * fB q + fN p * fA q ≤
            (M ^ 3 / c₁ ^ 2) * Iε * (fP p * fN q + fN p * fP q) := by
        intro p hp
        have hφp_ne : φ p ≠ 0 := (hφ_pos_eps p hp).ne'
        have hφq_ne : φ q ≠ 0 := (hφ_pos_eps q hq).ne'
        have hHp_ne : laminarDerivProfile Ω s p ≠ 0 :=
          (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))).ne'
        have hHq_ne : laminarDerivProfile Ω s q ≠ 0 :=
          (laminarDerivProfile_pos (hs.radicand_pos (hsub hq))).ne'
        have hp_ne : p ≠ 0 := (hε.1.trans_le hp.1).ne'
        have hq_ne : q ≠ 0 := (hε.1.trans_le hq.1).ne'
        have hlhs_eq : fA p * fN q - 2 * fB p * fB q + fN p * fA q =
            (η p - η q) ^ 2 * (fN p * fN q) := by
          dsimp only [fA, fB, fN, η]; field_simp [hφp_ne, hφq_ne, hHp_ne, hHq_ne]; ring
        have hrhs_eq : (M ^ 3 / c₁ ^ 2) * Iε * (fP p * fN q + fN p * fP q) =
            ((M ^ 3 / c₁ ^ 2) * (1 / p + 1 / q) * Iε) * (fN p * fN q) := by
          dsimp only [fP, fN]; field_simp [hp_ne, hq_ne, hHp_ne, hHq_ne]
        rw [hlhs_eq, hrhs_eq]
        have hfN_nn : 0 ≤ fN p * fN q :=
          mul_nonneg
            (div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))).le)
            (div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos (hsub hq))).le)
        exact mul_le_mul_of_nonneg_right (hdiff_symm p hp q hq) hfN_nn
      have hmono := intervalIntegral.integral_mono_on hε_le1
        (((hiA.mul_const _).sub ((hiB.const_mul 2).mul_const _)).add (hiN.mul_const _))
        (((hiP.mul_const _).add (hiN.mul_const _)).const_mul _) hpt
      rw [intervalIntegral.integral_add ((hiA.mul_const _).sub ((hiB.const_mul 2).mul_const _))
            (hiN.mul_const _),
        intervalIntegral.integral_sub (hiA.mul_const _) ((hiB.const_mul 2).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hiP.mul_const _) (hiN.mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hmono
      linarith
    have houter := intervalIntegral.integral_mono_on hε_le1
      (((hiN.const_mul _).sub (hiB.const_mul _)).add (hiA.const_mul _))
      (((hiN.const_mul _).add (hiP.const_mul _)).const_mul _) hinner_le
    rw [intervalIntegral.integral_add ((hiN.const_mul _).sub (hiB.const_mul _)) (hiA.const_mul _),
      intervalIntegral.integral_sub (hiN.const_mul _) (hiB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hiN.const_mul _) (hiP.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at houter
    have hN_nn : 0 ≤ ∫ p in ε..1, fN p :=
      intervalIntegral.integral_nonneg hε_le1 fun p hp ↦
        div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos (hsub hp))).le
    rw [← hpicone]
    have hrhs_bound : (M ^ 3 / c₁ ^ 2) * Iε *
        ((∫ p in ε..1, fP p) * (∫ q in ε..1, fN q) + (∫ p in ε..1, fN p) * (∫ q in ε..1, fP q)) ≤
        (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in ε..1, fN p) * Iε := by
      have hfactor : (M ^ 3 / c₁ ^ 2) * Iε *
          ((∫ p in ε..1, fP p) * (∫ q in ε..1, fN q) +
            (∫ p in ε..1, fN p) * (∫ q in ε..1, fP q)) =
          2 * (M ^ 3 / c₁ ^ 2) * (∫ p in ε..1, fN p) * Iε * (∫ p in ε..1, fP p) := by ring
      rw [hfactor]
      calc 2 * (M ^ 3 / c₁ ^ 2) * (∫ p in ε..1, fN p) * Iε * (∫ p in ε..1, fP p)
          ≤ 2 * (M ^ 3 / c₁ ^ 2) * (∫ p in ε..1, fN p) * Iε * (C₁ ^ 2 / (2 * m)) :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in ε..1, fN p) * Iε := by
            field_simp [hm_pos.ne', hc₁_pos.ne']
    linarith
  have htend_int : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (0 : ℝ) 1) →
      Tendsto (fun ε ↦ ∫ p in ε..1, g p) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p in (0 : ℝ)..1, g p)) := by
    intro g hg
    have hcont : ContinuousOn (fun ε ↦ ∫ p in (0 : ℝ)..ε, g p) (Icc (0 : ℝ) 1) := by
      have hi : IntegrableOn g (Set.uIcc (0 : ℝ) 1) volume := by
        rw [Set.uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc
      simpa [Set.uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hi
    have h0' : Tendsto (fun ε ↦ ∫ p in (0 : ℝ)..ε, g p) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (show Tendsto (fun ε ↦ ∫ p in (0 : ℝ)..ε, g p) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) by
        simpa using (hcont 0 (left_mem_Icc.mpr zero_le_one)).tendsto).mono_left <|
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          fun _ hx ↦ Ioo_subset_Icc_self hx)
    have hsub_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ p in ε..1, g p) = (∫ p in (0 : ℝ)..1, g p) - (∫ p in (0 : ℝ)..ε, g p) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hg.mono (Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc (μ := volume) hε.1.le)
        ((hg.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc (μ := volume) hε.2.le)
      linarith
    have hsub_t : Tendsto (fun ε ↦ (∫ p in (0 : ℝ)..1, g p) - ∫ p in (0 : ℝ)..ε, g p)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ p in (0 : ℝ)..1, g p)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ p in (0 : ℝ)..1, g p)).sub h0'
    exact hsub_t.congr' (hsub_ev.mono fun _ h ↦ h.symm)
  have hbdry_tend : Tendsto (fun ε ↦
      u ε ^ 2 / φ ε * (derivWithin φ (Icc (0 : ℝ) 1) ε / laminarDerivProfile Ω s ε ^ 3))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let Bφ : ℝ := C₁ / m ^ 3
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |u ε ^ 2 / φ ε * (derivWithin φ (Icc (0 : ℝ) 1) ε / laminarDerivProfile Ω s ε ^ 3)| ≤
          (Lu ^ 2 / c₁ * Bφ) * ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_Icc : ε ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hε
      have hφ_ge : c₁ * ε ≤ φ ε := hc₁_le ε hε_Icc
      have hφ_pos : 0 < φ ε := (mul_pos hc₁_pos hε_pos).trans_le hφ_ge
      have hHp_ge : m ≤ laminarDerivProfile Ω s ε := hpmin hε_Icc
      have hφ'_le : |derivWithin φ (Icc (0 : ℝ) 1) ε| ≤ C₁ :=
        (hpφm hε_Icc).trans (le_max_left _ _)
      have hu_le : |u ε| ≤ Lu * ε := hu_lip ε hε_Icc
      rw [abs_mul, abs_div, abs_div, abs_pow, abs_of_pos hφ_pos,
        abs_of_pos (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hε_Icc)) 3)]
      have h1 : |u ε| ^ 2 / φ ε ≤ (Lu ^ 2 / c₁) * ε := by
        calc |u ε| ^ 2 / φ ε
            ≤ (Lu * ε) ^ 2 / (c₁ * ε) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hu_le 2)
                (mul_pos hc₁_pos hε_pos) hφ_ge
          _ = (Lu ^ 2 / c₁) * ε := by field_simp [hc₁_pos.ne', hε_pos.ne']
      have h2 : |derivWithin φ (Icc (0 : ℝ) 1) ε| / laminarDerivProfile Ω s ε ^ 3 ≤ Bφ :=
        div_le_div₀ hC₁_pos.le hφ'_le (pow_pos hm_pos 3) (pow_le_pow_left₀ hm_pos.le hHp_ge 3)
      have h2_nn : 0 ≤ |derivWithin φ (Icc (0 : ℝ) 1) ε| / laminarDerivProfile Ω s ε ^ 3 :=
        div_nonneg (abs_nonneg _)
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hε_Icc)) 3).le
      calc |u ε| ^ 2 / φ ε *
              (|derivWithin φ (Icc (0 : ℝ) 1) ε| / laminarDerivProfile Ω s ε ^ 3)
          ≤ ((Lu ^ 2 / c₁) * ε) * Bφ := mul_le_mul h1 h2 h2_nn (by positivity)
        _ = (Lu ^ 2 / c₁ * Bφ) * ε := by ring
    refine squeeze_zero_norm' hbound ?_
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul
      (Lu ^ 2 / c₁ * Bφ)
  have hlim_lhs : Tendsto (fun ε ↦ 2 * (∫ p in ε..1, fN p) * (∫ p in ε..1, fA p) -
      2 * (∫ p in ε..1, fB p) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (∫ p in (0 : ℝ)..1, fN p) * (∫ p in (0 : ℝ)..1, fA p) -
        2 * (∫ p in (0 : ℝ)..1, fB p) ^ 2)) :=
    ((tendsto_const_nhds.mul (htend_int hfN_cont)).mul (htend_int hfA_cont)).sub
      (tendsto_const_nhds.mul ((htend_int hfB_cont).pow 2))
  have hlim_rhs : Tendsto (fun ε ↦ (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in ε..1, fN p) *
      ((∫ p in ε..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in ε..1, fA p) +
        u ε ^ 2 / φ ε * (derivWithin φ (Icc (0 : ℝ) 1) ε / laminarDerivProfile Ω s ε ^ 3)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in (0 : ℝ)..1, fN p) *
        ((∫ p in (0 : ℝ)..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in (0 : ℝ)..1, fA p) + 0))) :=
    (tendsto_const_nhds.mul (htend_int hfN_cont)).mul
      ((((htend_int hfE_cont).sub tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (htend_int hfA_cont))).add hbdry_tend)
  have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) htrunc)
  rw [horth, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero] at hlim_le
  have hN_pos : 0 < ∫ p in (0 : ℝ)..1, fN p := hpe.robin.pos_weighted_sq_integral hΩ hs
  have hcancel : 2 * (∫ p in (0 : ℝ)..1, fA p) ≤
      (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) *
        ((∫ p in (0 : ℝ)..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in (0 : ℝ)..1, fA p)) := by
    have hfactor : 2 * (∫ p in (0 : ℝ)..1, fN p) * (∫ p in (0 : ℝ)..1, fA p) =
        (∫ p in (0 : ℝ)..1, fN p) * (2 * (∫ p in (0 : ℝ)..1, fA p)) := by ring
    have hfactor2 : (M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) * (∫ p in (0 : ℝ)..1, fN p) *
        ((∫ p in (0 : ℝ)..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in (0 : ℝ)..1, fA p)) =
        (∫ p in (0 : ℝ)..1, fN p) * ((M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2)) *
          ((∫ p in (0 : ℝ)..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in (0 : ℝ)..1, fA p))) := by ring
    rw [hfactor, hfactor2] at hlim_le
    exact le_of_mul_le_mul_left hlim_le hN_pos
  have hC_pos : 0 < M ^ 3 * C₁ ^ 2 / (m * c₁ ^ 2) := by positivity
  have hdiv : δμ * (∫ p in (0 : ℝ)..1, fA p) ≤
      (∫ p in (0 : ℝ)..1, fE p) - u 1 ^ 2 - lam ^ 2 * (∫ p in (0 : ℝ)..1, fA p) := by
    have h1 := (div_le_iff₀' hC_pos).mpr hcancel
    refine le_trans ?_ h1
    dsimp [δμ]
    field_simp [hm_pos.ne', hM_pos.ne', hc₁_pos.ne', hC₁_pos.ne']
    exact le_rfl
  linarith

end SpectralGap

/-! ### Explicit $C^2([0, 1])$ subsolution and supersolution vertical profiles -/

section BarrierProfiles

private lemma sl_wronskian_integral {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam μ : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hpe : IsPrincipalDispersionEigenpair Ω s lam φ) :
    (lam ^ 2 - μ) * (∫ p in (0 : ℝ)..1, φ p * slY1 Ω s μ p / laminarDerivProfile Ω s p) =
      φ 1 * (slY2 Ω s μ 1 - slY1 Ω s μ 1) := by
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hW_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦
        φ τ * slY2 Ω s μ τ -
          (derivWithin φ (Icc (0 : ℝ) 1) τ / laminarDerivProfile Ω s τ ^ 3) * slY1 Ω s μ τ)
        ((lam ^ 2 - μ) * (φ p * slY1 Ω s μ p / laminarDerivProfile Ω s p))
        (Icc (0 : ℝ) 1) p := by
    intro p hp
    have h1 := (hpe.robin.hasDerivWithinAt_phi hp).mul (hasDerivWithinAt_slY2_Icc hΩ hs μ hp)
    have h2 := (hpe.robin.2.2.2.2 p hp).mul (hasDerivWithinAt_slY1_Icc hΩ hs μ hp)
    refine (h1.sub h2).congr_deriv ?_
    have hHp_ne : laminarDerivProfile Ω s p ≠ 0 :=
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    field_simp [hHp_ne]; ring
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hW_deriv
    (continuousOn_const.mul ((hpe.robin.continuousOn_phi.mul
      ((continuous_slY1 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn).div
      hHp_cont fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'))
  rw [intervalIntegral.integral_const_mul, hpe.robin.2.2.1, slY1_zero, zero_mul, mul_zero,
    sub_self, sub_zero, hpe.robin.2.2.2.1] at hint
  have hHp1_ne : laminarDerivProfile Ω s 1 ^ 3 ≠ 0 :=
    (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3).ne'
  rw [mul_div_cancel_left₀ _ hHp1_ne] at hint
  linarith

/-- Auxiliary $C^2([0, 1])$ function $g(p) = \int_0^p \tau H_p(\tau; s)^3 \, d\tau$, satisfying
$g(0) = 0$, $g'(p) / H_p(p; s)^3 = p$, and $(g' / H_p^3)' = 1$. -/
private noncomputable def auxQuadProfile (Ω : ℝ → ℝ) (s p : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..p, τ * laminarDerivProfile Ω s τ ^ 3

private lemma hasDerivWithinAt_auxQuadProfile {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s p : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (auxQuadProfile Ω s) (p * laminarDerivProfile Ω s p ^ 3)
      (Icc (0 : ℝ) 1) p := by
  have : Fact (p ∈ Icc (0 : ℝ) 1) := ⟨hp⟩
  have hcont : ContinuousOn (fun τ ↦ τ * laminarDerivProfile Ω s τ ^ 3) (Icc (0 : ℝ) 1) :=
    continuousOn_id.mul ((continuousOn_laminarDerivProfile hΩ hs).pow 3)
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hcont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p) (hcont p hp)

private lemma slY1_add_smul_auxQuadProfile {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (μ c : ℝ) :
    let Ω := vorticityPrimitive ω
    let f : ℝ → ℝ := fun p ↦ slY1 Ω s μ p + c * auxQuadProfile Ω s p
    ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        derivWithin f (Icc (0 : ℝ) 1) p =
          laminarDerivProfile Ω s p ^ 3 * (slY2 Ω s μ p + c * p)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p =
          (3 * ω p * laminarDerivProfile Ω s p ^ 5 * slY2 Ω s μ p -
            μ * laminarDerivProfile Ω s p ^ 2 * slY1 Ω s μ p) +
          c * (laminarDerivProfile Ω s p ^ 3 +
            3 * p * ω p * laminarDerivProfile Ω s p ^ 5)) := by
  intro Ω f
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  let f' : ℝ → ℝ := fun p ↦ laminarDerivProfile Ω s p ^ 3 * (slY2 Ω s μ p + c * p)
  let f'' : ℝ → ℝ := fun p ↦
    (3 * ω p * laminarDerivProfile Ω s p ^ 5 * slY2 Ω s μ p -
      μ * laminarDerivProfile Ω s p ^ 2 * slY1 Ω s μ p) +
    c * (laminarDerivProfile Ω s p ^ 3 + 3 * p * ω p * laminarDerivProfile Ω s p ^ 5)
  have hd1 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' p) (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((hasDerivWithinAt_slY1_Icc hΩ hs μ hp).add
      ((hasDerivWithinAt_auxQuadProfile hΩ hs hp).const_mul c)).congr_deriv (by dsimp [f']; ring)
  have hd2 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' p) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hA : HasDerivWithinAt (fun τ ↦ laminarDerivProfile Ω s τ ^ 3)
        (3 * laminarDerivProfile Ω s p ^ 2 * (ω p * laminarDerivProfile Ω s p ^ 3))
        (Icc (0 : ℝ) 1) p :=
      ((hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp).pow 3).congr_deriv (by norm_num; rfl)
    have hB := (hasDerivWithinAt_slY2_Icc hΩ hs μ hp).add
      ((hasDerivWithinAt_id p (Icc (0 : ℝ) 1)).const_mul c)
    refine (hA.mul hB).congr_deriv ?_
    dsimp [f'']
    exact (fun H (hne : H ≠ 0) ↦ by field_simp [hne]; ring) (laminarDerivProfile Ω s p)
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hcont2 : ContinuousOn f'' (Icc (0 : ℝ) 1) :=
    ((((continuousOn_const.mul hω).mul (hHp_cont.pow 5)).mul
      ((continuous_slY2 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn).sub
      ((continuousOn_const.mul (hHp_cont.pow 2)).mul
        ((continuous_slY1 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn)).add
      (continuousOn_const.mul ((hHp_cont.pow 3).add
        (((continuousOn_const.mul continuousOn_id).mul hω).mul (hHp_cont.pow 5))))
  obtain ⟨hcd2, hd2'⟩ := contDiffOn_two_Icc_of_hasDerivWithinAt hd1 hd2 hcont2
  exact ⟨hcd2, fun p hp ↦ (hd1 p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp),
    fun p hp ↦ (hd2' p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)⟩

private lemma auxQuadProfile_nonneg {Ω : ℝ → ℝ}
    {s p : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ auxQuadProfile Ω s p :=
  intervalIntegral.integral_nonneg hp.1 fun _ hτ ↦
    mul_nonneg hτ.1 (pow_pos (laminarDerivProfile_pos
      (hs.radicand_pos ⟨hτ.1, hτ.2.trans hp.2⟩)) 3).le

/-- **Strict subsolution vertical profile**: given a principal dispersion eigenpair
$(\lambda_1, \varphi_1)$ and any larger target rate $\lambda_1' > \lambda_1$, there exist
$\tilde{\lambda} \in (\lambda_1, \lambda_1')$, $\delta_{\mathrm{sub}} > 0$, and
$\tilde{\varphi} \in C^2([0, 1])$ such that $\tilde{\varphi}(0) = 0$, $\tilde{\varphi} > 0$ on
$(0, 1]$, $\tilde{\varphi}'(0) > 0$, $\tilde{\varphi}'(1) / H_p(1)^3 < \tilde{\varphi}(1)$, and
$H_p^{-2} \tilde{\varphi}'' - 3 \omega \tilde{\varphi}' + \tilde{\lambda}^2 \tilde{\varphi}
\ge \delta_{\mathrm{sub}}$ on $[0, 1]$. -/
theorem exists_subsolution_profile_of_lt {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam lam' : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hlam' : lam < lam') :
    ∃ (lamTilde δsub : ℝ) (φTilde : ℝ → ℝ),
      lam < lamTilde ∧ lamTilde < lam' ∧ 0 < δsub ∧
      ContDiffOn ℝ 2 φTilde (Icc (0 : ℝ) 1) ∧
      φTilde 0 = 0 ∧ (∀ p ∈ Ioc (0 : ℝ) 1, 0 < φTilde p) ∧
      0 < derivWithin φTilde (Icc (0 : ℝ) 1) 0 ∧
      derivWithin φTilde (Icc (0 : ℝ) 1) 1 /
        laminarDerivProfile (vorticityPrimitive ω) s 1 ^ 3 < φTilde 1 ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        δsub ≤ (laminarDerivProfile (vorticityPrimitive ω) s p ^ 2)⁻¹ *
            derivWithin (derivWithin φTilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p -
          3 * ω p * derivWithin φTilde (Icc (0 : ℝ) 1) p + lamTilde ^ 2 * φTilde p := by
  set Ω := vorticityPrimitive ω
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨μD, hμD_pos, hpos_below, hy1D, hy2D⟩ := exists_first_dirichlet_eigenvalue hΩ hs
  have hlam2_lt_μD : lam ^ 2 < μD := by
    by_contra hge
    push Not at hge
    have hW := sl_wronskian_integral hΩ hs hpe (μ := μD)
    rw [hy1D, sub_zero] at hW
    have hnonneg_yD := slY1_nonneg_of_pos_below hΩ hs hμD_pos hpos_below
    have hlhs_nn : 0 ≤ φ 1 * slY2 Ω s μD 1 := by
      rw [← hW]
      refine mul_nonneg (sub_nonneg.mpr hge)
        (intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
          div_nonneg (mul_nonneg (by
            rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
            · rw [hpe.robin.2.2.1]
            · exact (hpe.phi_pos ⟨hp_pos, hp.2⟩).le) (hnonneg_yD p hp))
            (laminarDerivProfile_pos (hs.radicand_pos hp)).le)
    linarith [mul_neg_of_pos_of_neg (hpe.phi_pos (right_mem_Ioc.mpr zero_lt_one)) hy2D]
  let μTop : ℝ := min (lam' ^ 2) μD
  have hlam2_lt_top : lam ^ 2 < μTop :=
    lt_min (pow_lt_pow_left₀ hlam' hpe.lam_pos.le two_ne_zero) hlam2_lt_μD
  let μ : ℝ := (lam ^ 2 + μTop) / 2
  have hlam2_lt_μ : lam ^ 2 < μ := by dsimp [μ]; linarith
  have hμ_lt_top : μ < μTop := by dsimp [μ]; linarith
  have hμ_pos : 0 < μ := lt_trans (sq_pos_of_pos hpe.lam_pos) hlam2_lt_μ
  have hμ_lt_μD : μ < μD := hμ_lt_top.trans_le (min_le_right _ _)
  have hμ_lt_lam'2 : μ < lam' ^ 2 := hμ_lt_top.trans_le (min_le_left _ _)
  let lamTilde : ℝ := Real.sqrt ((μ + lam' ^ 2) / 2)
  have hlamTilde_sq : lamTilde ^ 2 = (μ + lam' ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hμ_lt_lamTilde2 : μ < lamTilde ^ 2 := by rw [hlamTilde_sq]; linarith
  have hlamTilde_gt : lam < lamTilde := by
    have hsq : lam ^ 2 < lamTilde ^ 2 := hlam2_lt_μ.trans hμ_lt_lamTilde2
    nlinarith [hpe.lam_pos, Real.sqrt_nonneg ((μ + lam' ^ 2) / 2)]
  have hlamTilde_lt : lamTilde < lam' := by
    have hsq : lamTilde ^ 2 < lam' ^ 2 := by rw [hlamTilde_sq]; linarith
    nlinarith [hpe.lam_pos.trans hlam', Real.sqrt_nonneg ((μ + lam' ^ 2) / 2)]
  have hy1_pos : ∀ p ∈ Ioc (0 : ℝ) 1, 0 < slY1 Ω s μ p :=
    hpos_below μ ⟨hμ_pos.le, hμ_lt_μD⟩
  have hrobin_neg : slY2 Ω s μ 1 < slY1 Ω s μ 1 := by
    have hW := sl_wronskian_integral hΩ hs hpe (μ := μ)
    have hint_pos : 0 < ∫ p in (0 : ℝ)..1, φ p * slY1 Ω s μ p / laminarDerivProfile Ω s p :=
      intervalIntegral.integral_pos zero_lt_one
        ((hpe.robin.continuousOn_phi.mul
          ((continuous_slY1 hΩ hs).comp (continuous_const.prodMk continuous_id)).continuousOn).div
          hHp_cont fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
        (fun p hp ↦ div_nonneg (mul_nonneg (hpe.phi_pos hp).le (hy1_pos p hp).le)
          (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))).le)
        ⟨1, right_mem_Icc.mpr zero_le_one,
          div_pos (mul_pos (hpe.phi_pos (right_mem_Ioc.mpr zero_lt_one))
            (hy1_pos 1 (right_mem_Ioc.mpr zero_lt_one)))
            (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one)))⟩
    have hprod_neg : φ 1 * (slY2 Ω s μ 1 - slY1 Ω s μ 1) < 0 := by
      rw [← hW]; exact mul_neg_of_neg_of_pos (by linarith) hint_pos
    nlinarith [hpe.phi_pos (right_mem_Ioc.mpr zero_lt_one)]
  let g1 : ℝ := auxQuadProfile Ω s 1
  let δ : ℝ := (slY1 Ω s μ 1 - slY2 Ω s μ 1) / (2 * (|1 - g1| + 1))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let φTilde : ℝ → ℝ := fun p ↦ slY1 Ω s μ p + δ * auxQuadProfile Ω s p
  obtain ⟨hφT_cd2, hφT_d1, hφT_d2⟩ := slY1_add_smul_auxQuadProfile hω hs μ δ
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let m : ℝ := laminarDerivProfile Ω s pmin
  have hm_pos : 0 < m := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  refine ⟨lamTilde, δ * m, φTilde, hlamTilde_gt, hlamTilde_lt, mul_pos hδ_pos hm_pos, hφT_cd2,
    by simp [φTilde, slY1_zero, auxQuadProfile],
    fun p hp ↦ by
      have h1 := hy1_pos p hp
      have h2 := auxQuadProfile_nonneg hs (Ioc_subset_Icc_self hp)
      dsimp [φTilde]; nlinarith,
    by
      rw [hφT_d1 0 (left_mem_Icc.mpr zero_le_one), slY2_zero, mul_zero, add_zero, mul_one]
      exact pow_pos (laminarDerivProfile_pos (hs.radicand_pos (left_mem_Icc.mpr zero_le_one))) 3,
    ?_, ?_⟩
  · rw [hφT_d1 1 (right_mem_Icc.mpr zero_le_one)]
    have hHp1_ne : laminarDerivProfile Ω s 1 ^ 3 ≠ 0 :=
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3).ne'
    rw [mul_div_cancel_left₀ _ hHp1_ne]
    dsimp only [φTilde]
    have hδ_bound : δ * (1 - g1) ≤ (slY1 Ω s μ 1 - slY2 Ω s μ 1) / 2 := by
      have h1 : δ * |1 - g1| ≤ (slY1 Ω s μ 1 - slY2 Ω s μ 1) / 2 := by
        dsimp [δ]
        have hden : 0 < |1 - g1| + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [hrobin_neg]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le).trans h1
    dsimp [g1] at hδ_bound; linarith
  · intro p hp
    rw [hφT_d2 p hp, hφT_d1 p hp]
    have hHp_pos : 0 < laminarDerivProfile Ω s p := laminarDerivProfile_pos (hs.radicand_pos hp)
    have hHp_ge : m ≤ laminarDerivProfile Ω s p := hpmin hp
    have hid : ∀ H : ℝ, H ≠ 0 → (H ^ 2)⁻¹ *
        ((3 * ω p * H ^ 5 * slY2 Ω s μ p - μ * H ^ 2 * slY1 Ω s μ p) +
          δ * (H ^ 3 + 3 * p * ω p * H ^ 5)) -
        3 * ω p * (H ^ 3 * (slY2 Ω s μ p + δ * p)) +
        lamTilde ^ 2 * (slY1 Ω s μ p + δ * auxQuadProfile Ω s p) =
        δ * H + (lamTilde ^ 2 - μ) * slY1 Ω s μ p +
          lamTilde ^ 2 * δ * auxQuadProfile Ω s p := fun H hne ↦ by field_simp [hne]; ring
    rw [show φTilde p = slY1 Ω s μ p + δ * auxQuadProfile Ω s p from rfl,
      hid (laminarDerivProfile Ω s p) hHp_pos.ne']
    have hy1_nn : 0 ≤ slY1 Ω s μ p := by
      rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
      · rw [slY1_zero]
      · exact (hy1_pos p ⟨hp_pos, hp.2⟩).le
    have h2 : 0 ≤ (lamTilde ^ 2 - μ) * slY1 Ω s μ p := mul_nonneg (by linarith) hy1_nn
    have h3 : 0 ≤ lamTilde ^ 2 * δ * auxQuadProfile Ω s p :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hδ_pos.le) (auxQuadProfile_nonneg hs hp)
    nlinarith [mul_le_mul_of_nonneg_left hHp_ge hδ_pos.le]

/-- **Strict growing supersolution vertical profile**: in the supercritical regime $I(s) < 1$,
there exist $\beta > 0$, $\delta_{\mathrm{sup}} > 0$, and $\varphi_{\mathrm{sup}} \in C^2([0, 1])$
such that $\varphi_{\mathrm{sup}}(0) = 0$, $\varphi_{\mathrm{sup}} > 0$ on $(0, 1]$,
$\varphi_{\mathrm{sup}}'(0) > 0$,
$\varphi_{\mathrm{sup}}'(1) / H_p(1)^3 > \varphi_{\mathrm{sup}}(1)$, and
$H_p^{-2} \varphi_{\mathrm{sup}}'' - 3 \omega \varphi_{\mathrm{sup}}' +
\beta^2 \varphi_{\mathrm{sup}} \le -\delta_{\mathrm{sup}}$ on $[0, 1]$. -/
theorem exists_supersolution_profile {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1) :
    ∃ (β δsup : ℝ) (φSup : ℝ → ℝ),
      0 < β ∧ 0 < δsup ∧
      ContDiffOn ℝ 2 φSup (Icc (0 : ℝ) 1) ∧
      φSup 0 = 0 ∧ (∀ p ∈ Ioc (0 : ℝ) 1, 0 < φSup p) ∧
      0 < derivWithin φSup (Icc (0 : ℝ) 1) 0 ∧
      φSup 1 < derivWithin φSup (Icc (0 : ℝ) 1) 1 /
        laminarDerivProfile (vorticityPrimitive ω) s 1 ^ 3 ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        (laminarDerivProfile (vorticityPrimitive ω) s p ^ 2)⁻¹ *
            derivWithin (derivWithin φSup (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p -
          3 * ω p * derivWithin φSup (Icc (0 : ℝ) 1) p + β ^ 2 * φSup p ≤ -δsup := by
  set Ω := vorticityPrimitive ω
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let m : ℝ := laminarDerivProfile Ω s pmin
  have hm_pos : 0 < m := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  let η : ℝ := min (1 / 2) ((1 - laminarDispersionIntegral Ω s) / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_gap : η ≤ (1 - laminarDispersionIntegral Ω s) / 2 := min_le_right _ _
  let φSup : ℝ → ℝ := fun p ↦ slY1 Ω s 0 p + (-η) * auxQuadProfile Ω s p
  obtain ⟨hφS_cd2, hφS_d1, hφS_d2⟩ := slY1_add_smul_auxQuadProfile hω hs 0 (-η)
  have hφS_pos : ∀ p ∈ Ioc (0 : ℝ) 1, 0 < φSup p := by
    intro p hp
    have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
    have hcont_d : ContinuousOn (fun τ ↦ (1 - η * τ) * laminarDerivProfile Ω s τ ^ 3)
        (Icc (0 : ℝ) p) :=
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        (hHp_cont.pow 3)).mono hsub
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc (f := φSup) hp.1.le
      (fun τ hτ ↦ by
        have h1 := hasDerivWithinAt_slY1_Icc hΩ hs 0 (hsub hτ)
        rw [slY2_zero_mu hΩ hs τ, mul_one] at h1
        exact ((h1.add ((hasDerivWithinAt_auxQuadProfile hΩ hs
          (hsub hτ)).const_mul (-η))).mono hsub).congr_deriv (by ring))
      hcont_d
    rw [show φSup 0 = 0 by simp [φSup, slY1_zero, auxQuadProfile], sub_zero] at hint
    rw [← hint]
    refine intervalIntegral.integral_pos hp.1 hcont_d
      (fun τ hτ ↦ mul_nonneg (by nlinarith [hτ.1.le, hτ.2.trans hp.2])
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (hsub (Ioc_subset_Icc_self hτ)))) 3).le)
      ⟨p, right_mem_Icc.mpr hp.1.le,
        mul_pos (by nlinarith [hp.1, hp.2])
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))) 3)⟩
  have hφS_le : ∀ p ∈ Icc (0 : ℝ) 1, φSup p ≤ 1 := by
    intro p hp
    have h1 : slY1 Ω s 0 p ≤ laminarDispersionIntegral Ω s := by
      rw [slY1_zero_mu_eq_integral hΩ hs hp, laminarDispersionIntegral_apply]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (show IntervalIntegrable (fun τ ↦ laminarDerivProfile Ω s τ ^ 3) volume 0 p from
          ((hHp_cont.pow 3).mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
        (show IntervalIntegrable (fun τ ↦ laminarDerivProfile Ω s τ ^ 3) volume p 1 from
          ((hHp_cont.pow 3).mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc hp.2)
      have hnn : 0 ≤ ∫ τ in p..1, laminarDerivProfile Ω s τ ^ 3 :=
        intervalIntegral.integral_nonneg hp.2 fun _ hτ ↦
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos ⟨hp.1.trans hτ.1, hτ.2⟩)) 3).le
      linarith
    have h2 := auxQuadProfile_nonneg hs hp; dsimp [φSup]; nlinarith
  let β : ℝ := Real.sqrt (η * m / 2)
  have hβ_sq : β ^ 2 = η * m / 2 := Real.sq_sqrt (by positivity)
  refine ⟨β, η * m / 2, φSup, Real.sqrt_pos.mpr (by positivity), by positivity, hφS_cd2,
    by simp [φSup, slY1_zero, auxQuadProfile], hφS_pos, ?_, ?_, ?_⟩
  · rw [hφS_d1 0 (left_mem_Icc.mpr zero_le_one), slY2_zero, mul_zero, add_zero, mul_one]
    exact pow_pos (laminarDerivProfile_pos (hs.radicand_pos (left_mem_Icc.mpr zero_le_one))) 3
  · rw [hφS_d1 1 (right_mem_Icc.mpr zero_le_one), slY2_zero_mu hΩ hs 1,
      mul_div_cancel_left₀ _ (pow_pos (laminarDerivProfile_pos
        (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3).ne']
    dsimp only [φSup]
    rw [slY1_zero_mu_eq_integral hΩ hs (right_mem_Icc.mpr zero_le_one),
      ← laminarDispersionIntegral_apply Ω s]
    nlinarith [auxQuadProfile_nonneg hs (right_mem_Icc.mpr zero_le_one)]
  · intro p hp
    rw [hφS_d2 p hp, hφS_d1 p hp, slY2_zero_mu hΩ hs p]
    have hHp_pos : 0 < laminarDerivProfile Ω s p := laminarDerivProfile_pos (hs.radicand_pos hp)
    have hid : ∀ H : ℝ, H ≠ 0 → (H ^ 2)⁻¹ *
        ((3 * ω p * H ^ 5 * 1 - 0 * H ^ 2 * slY1 Ω s 0 p) +
          (-η) * (H ^ 3 + 3 * p * ω p * H ^ 5)) -
        3 * ω p * (H ^ 3 * (1 + (-η) * p)) + β ^ 2 * φSup p = -(η * H) + β ^ 2 * φSup p :=
      fun H hne ↦ by field_simp [hne]; ring
    rw [hid (laminarDerivProfile Ω s p) hHp_pos.ne', hβ_sq]
    nlinarith [hφS_le p hp, mul_le_mul_of_nonneg_left (hpmin hp) hη_pos.le]

end BarrierProfiles
end WaterWave
