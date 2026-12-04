module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakTools

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Boltzmann Entropy and Dissipation Weak Lower Semicontinuity

Weak lower semicontinuity of the Boltzmann $H$-functional on finite and global phase spaces under
Galilean second-moment confinement, and variational weak lower semicontinuity of collisional
entropy dissipation yielding automatic zero-product detailed-balance compatibility.

## Main declarations

- Entropy Legendre duality and weak lower semicontinuity:
  `MeasureTheory.mul_log_ge_legendre`, `MeasureTheory.mul_log_neg_tail_bound`,
  `MeasureTheory.integral_mul_log_le_of_tendstoWeakL1_finite`,
  `MeasureTheory.boltzmann_entropy_weak_lsc_global`.
- Variational entropy dissipation supporting form and weak lower semicontinuity:
  `MeasureTheory.dissipLinearForm`, `MeasureTheory.dissipLinearForm_def`,
  `MeasureTheory.dissipLinearForm_one`, `MeasureTheory.dissipLinearForm_le`,
  `MeasureTheory.dissipRatioClamp`, `MeasureTheory.dissipRatioClamp_def`,
  `MeasureTheory.dissipRatioClamp_bounds`, `MeasureTheory.dissipLinearForm_clamp_props`,
  `MeasureTheory.dissipation_weak_lsc_and_zero_compat`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

private lemma integrable_of_ofReal_lintegral_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_lt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞) :
    Integrable f μ := by
  refine ⟨hf_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) :=
    hf_nn.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hx]
  rwa [lintegral_congr_ae hcongr]

/-! ### Section 2: Weak Lower Semicontinuity of the Boltzmann $H$-Functional -/

section EntropyWeakLSC

/-- Legendre duality lower bound $t s - e^{t - 1} \le s \log s$ for $s \ge 0$ and
$t \in \mathbb{R}$. -/
lemma mul_log_ge_legendre {s t : ℝ} (hs : 0 ≤ s) :
    t * s - Real.exp (t - 1) ≤ s * Real.log s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [mul_zero, zero_sub, zero_mul, neg_nonpos]; exact (Real.exp_pos _).le
  · have h1 := Real.add_one_le_exp (t - 1 - Real.log s)
    have h2 : Real.exp (t - 1 - Real.log s) = Real.exp (t - 1) / s := by
      rw [Real.exp_sub, Real.exp_log hs_pos]
    rw [h2] at h1
    have h3 : (t - Real.log s) * s ≤ Real.exp (t - 1) := by
      have h4 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      rw [div_mul_cancel₀ _ hs_pos.ne'] at h4
      linarith
    linarith

/-- Tail lower bound on $s \log s$ for $r \ge R^2$ and $R \ge 1$, avoiding $\sqrt{r}$ via
$e^{-R/4} e^{-r/(4 R)}$. -/
lemma mul_log_neg_tail_bound {s r R : ℝ} (hs : 0 ≤ s) (hR : 1 ≤ R) (hr : R ^ 2 ≤ r) :
    -(r / R) * s - 2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-r / (4 * R)) ≤
      s * Real.log s := by
  have hR_pos : 0 < R := by linarith
  have htail_nn : 0 ≤ 2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-r / (4 * R)) := by
    positivity
  have hr_nn : 0 ≤ r := le_trans (sq_nonneg R) hr
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [mul_zero, Real.log_zero, zero_sub, neg_nonpos]; exact htail_nn
  · rcases le_or_gt 1 s with hs1 | hs1
    · have hnn : 0 ≤ s * Real.log s := mul_nonneg hs (Real.log_nonneg hs1)
      have hneg : -(r / R) * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hr_nn hR_pos.le)) hs
      linarith
    · by_cases hlog : -Real.log s ≤ r / R
      · have h1 : -(r / R) * s ≤ s * Real.log s := by nlinarith
        linarith
      · push Not at hlog
        have hstep1 : Real.log s / 2 ≤ -R / 4 + -r / (4 * R) := by
          have h1 : Real.log s / 2 < -(r / R) / 2 := by linarith
          have h2 : -(r / R) / 2 = -(r / (4 * R)) - r / (4 * R) := by field_simp; ring
          have h3 : R / 4 ≤ r / (4 * R) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h4 : -R / 4 + -r / (4 * R) = -(R / 4) - r / (4 * R) := by ring
          linarith
        have hexp_le :
            Real.exp (Real.log s / 2) ≤ Real.exp (-R / 4) * Real.exp (-r / (4 * R)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hstep1
        have hlin := Real.add_one_le_exp (-Real.log s / 2 - 1)
        have hprod : s * Real.exp (-Real.log s / 2 - 1) =
            Real.exp (-1) * Real.exp (Real.log s / 2) := by
          calc s * Real.exp (-Real.log s / 2 - 1)
              = Real.exp (Real.log s) * Real.exp (-Real.log s / 2 - 1) := by
                  rw [Real.exp_log hs_pos]
            _ = Real.exp (-1) * Real.exp (Real.log s / 2) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hslog : s * (-Real.log s) ≤
            2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-r / (4 * R)) := by
          have h1 : s * (-Real.log s / 2) ≤ s * Real.exp (-Real.log s / 2 - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hs
          rw [hprod] at h1
          have h2 : Real.exp (-1) * Real.exp (Real.log s / 2) ≤
              Real.exp (-1) * (Real.exp (-R / 4) * Real.exp (-r / (4 * R))) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-1)).le
          nlinarith
        have hneg : -(r / R) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hr_nn hR_pos.le)) hs
        linarith

/-- Clamped Legendre dual variable for $s \log s$, returning $-M$ when $s \le 0$. -/
private noncomputable def entropyDualClamp (M : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then -(M : ℝ) else max (-(M : ℝ)) (min (M : ℝ) (1 + Real.log s))

private lemma abs_entropyDualClamp_le (M : ℕ) (s : ℝ) : |entropyDualClamp M s| ≤ M := by
  dsimp only [entropyDualClamp]
  split_ifs
  · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩

private lemma entropyDualTerm_mono_and_ge {s : ℝ} (hs : 0 ≤ s) :
    (∀ M : ℕ, -Real.exp (-1) ≤
      entropyDualClamp M s * s - Real.exp (entropyDualClamp M s - 1)) ∧
    Monotone (fun M : ℕ ↦
      entropyDualClamp M s * s - Real.exp (entropyDualClamp M s - 1)) ∧
    Tendsto (fun M : ℕ ↦
      entropyDualClamp M s * s - Real.exp (entropyDualClamp M s - 1))
      atTop (𝓝 (s * Real.log s)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hval : ∀ M : ℕ, entropyDualClamp M 0 * 0 - Real.exp (entropyDualClamp M 0 - 1) =
        -Real.exp (-(M : ℝ) - 1) := fun M ↦ by simp [entropyDualClamp]
    simp_rw [hval, zero_mul]
    refine ⟨fun M ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · rw [neg_le_neg_iff]
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
    · rw [neg_le_neg_iff]
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_le (α := ℝ).mpr hab])
    · have h1 : Tendsto (fun M : ℕ ↦ -(M : ℝ) - 1) atTop atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add
            (tendsto_const_nhds (x := (-1 : ℝ)))
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
  · let tStar : ℝ := 1 + Real.log s
    have hval : ∀ M : ℕ, entropyDualClamp M s = max (-(M : ℝ)) (min (M : ℝ) tStar) := fun M ↦ by
      simp [entropyDualClamp, tStar, not_le.mpr hs_pos]
    have hconc_inc : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ tStar →
        t₁ * s - Real.exp (t₁ - 1) ≤ t₂ * s - Real.exp (t₂ - 1) := by
      intro t₁ t₂ h12 h2s
      have hexp : Real.exp (t₂ - 1) ≤ s := by
        have h : t₂ - 1 ≤ Real.log s := by linarith
        simpa [Real.exp_log hs_pos] using Real.exp_le_exp.mpr h
      have hdiff : Real.exp (t₂ - 1) - Real.exp (t₁ - 1) ≤ Real.exp (t₂ - 1) * (t₂ - t₁) := by
        have h1 := Real.add_one_le_exp (t₁ - t₂)
        have h2 : Real.exp (t₂ - 1) * Real.exp (t₁ - t₂) = Real.exp (t₁ - 1) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t₂ - 1)).le
        rw [h2] at h3; nlinarith
      nlinarith
    have hconc_dec : ∀ {t₁ t₂ : ℝ}, tStar ≤ t₁ → t₁ ≤ t₂ →
        t₂ * s - Real.exp (t₂ - 1) ≤ t₁ * s - Real.exp (t₁ - 1) := by
      intro t₁ t₂ hs1 h12
      have hexp : s ≤ Real.exp (t₁ - 1) := by
        have h : Real.log s ≤ t₁ - 1 := by linarith
        simpa [Real.exp_log hs_pos] using Real.exp_le_exp.mpr h
      have hdiff : Real.exp (t₁ - 1) * (t₂ - t₁) ≤ Real.exp (t₂ - 1) - Real.exp (t₁ - 1) := by
        have h1 := Real.add_one_le_exp (t₂ - t₁)
        have h2 : Real.exp (t₁ - 1) * Real.exp (t₂ - t₁) = Real.exp (t₂ - 1) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t₁ - 1)).le
        rw [h2] at h3; nlinarith
      nlinarith
    refine ⟨fun M ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · rw [hval M]
      by_cases ht : 0 ≤ tStar
      · have h0 : (0 : ℝ) ≤ max (-(M : ℝ)) (min (M : ℝ) tStar) :=
          le_max_of_le_right (le_min (Nat.cast_nonneg M) ht)
        have hle : max (-(M : ℝ)) (min (M : ℝ) tStar) ≤ tStar :=
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_right _ _)
        simpa using hconc_inc h0 hle
      · push Not at ht
        have hle : max (-(M : ℝ)) (min (M : ℝ) tStar) ≤ 0 :=
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (le_trans (min_le_right _ _) ht.le)
        have hge : tStar ≤ max (-(M : ℝ)) (min (M : ℝ) tStar) := by
          have : min (M : ℝ) tStar = tStar :=
            min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M])
          rw [this]; exact le_max_right _ _
        simpa using hconc_dec hge hle
    · dsimp only
      rw [hval a, hval b]
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      by_cases ht : 0 ≤ tStar
      · have ha : max (-(a : ℝ)) (min (a : ℝ) tStar) = min (a : ℝ) tStar :=
          max_eq_right (by linarith [le_min (Nat.cast_nonneg (α := ℝ) a) ht])
        have hb : max (-(b : ℝ)) (min (b : ℝ) tStar) = min (b : ℝ) tStar :=
          max_eq_right (by linarith [le_min (Nat.cast_nonneg (α := ℝ) b) ht])
        rw [ha, hb]
        exact hconc_inc (min_le_min_right tStar hab') (min_le_right _ _)
      · push Not at ht
        have ha : max (-(a : ℝ)) (min (a : ℝ) tStar) = max (-(a : ℝ)) tStar := by
          rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) a])]
        have hb : max (-(b : ℝ)) (min (b : ℝ) tStar) = max (-(b : ℝ)) tStar := by
          rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) b])]
        rw [ha, hb]
        exact hconc_dec (le_max_right _ _) (max_le_max_right tStar (neg_le_neg hab'))
    · obtain ⟨N, hN⟩ := exists_nat_ge |tStar|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
      rw [hval M]
      have hM' : |tStar| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
      have h1 := abs_le.mp hM'
      rw [min_eq_right h1.2, max_eq_right h1.1]
      dsimp only [tStar]
      rw [add_sub_cancel_left, Real.exp_log hs_pos]
      ring

/-- Weak lower semicontinuity of $\int f \log f \, d\mu$ on a finite measure space. -/
theorem integral_mul_log_le_of_tendstoWeakL1_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hw : TendstoWeakL1 μ u f) (hf_meas : Measurable f)
    (hu_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (hu_int : ∀ n, Integrable (fun x ↦ u n x * Real.log (u n x)) μ)
    (hu_le : ∀ n, ∫ x, u n x * Real.log (u n x) ∂μ ≤ C) :
    Integrable (fun x ↦ f x * |Real.log (f x)|) μ ∧
      ∫ x, f x * Real.log (f x) ∂μ ≤ C := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := hw.ae_nonneg hu_nn
  let h : ℕ → α → ℝ := fun M x ↦
    entropyDualClamp M (f x) * f x - Real.exp (entropyDualClamp M (f x) - 1)
  have ht_meas : ∀ M : ℕ, Measurable (fun x ↦ entropyDualClamp M (f x)) := fun M ↦
    Measurable.ite (measurableSet_le hf_meas measurable_const) measurable_const
      (measurable_const.max (measurable_const.min
        (measurable_const.add (Real.measurable_log.comp hf_meas))))
  have hh_int : ∀ M : ℕ, Integrable (h M) μ := fun M ↦ by
    have h1 : Integrable (fun x ↦ entropyDualClamp M (f x) * f x) μ :=
      (hw.2.1.abs.const_mul (M : ℝ)).mono'
        ((ht_meas M).aestronglyMeasurable.mul hf_meas.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_entropyDualClamp_le M (f x)) (abs_nonneg _))
    have h2 : Integrable (fun x ↦ Real.exp (entropyDualClamp M (f x) - 1)) μ :=
      (integrable_const (Real.exp ((M : ℝ) - 1))).mono'
        ((Real.continuous_exp.measurable.comp ((ht_meas M).sub measurable_const)
          ).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_entropyDualClamp_le M (f x))).2]))
    exact h1.sub h2
  have hh_le_C : ∀ M : ℕ, ∫ x, h M x ∂μ ≤ C := by
    intro M
    have hlim := hw.2.2 (fun x ↦ entropyDualClamp M (f x)) (ht_meas M).aestronglyMeasurable
      ⟨(M : ℝ), Eventually.of_forall fun x ↦ abs_entropyDualClamp_le M (f x)⟩
    have hconst : Integrable (fun x ↦ Real.exp (entropyDualClamp M (f x) - 1)) μ :=
      (integrable_const (Real.exp ((M : ℝ) - 1))).mono'
        ((Real.continuous_exp.measurable.comp ((ht_meas M).sub measurable_const)
          ).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_entropyDualClamp_le M (f x))).2]))
    have hsub_lim : Tendsto (fun n ↦
        (∫ x, u n x * entropyDualClamp M (f x) ∂μ) -
          ∫ x, Real.exp (entropyDualClamp M (f x) - 1) ∂μ) atTop
        (𝓝 (∫ x, h M x ∂μ)) := by
      have heq : (∫ x, h M x ∂μ) = (∫ x, f x * entropyDualClamp M (f x) ∂μ) -
          ∫ x, Real.exp (entropyDualClamp M (f x) - 1) ∂μ := by
        have h1 : Integrable (fun x ↦ f x * entropyDualClamp M (f x)) μ :=
          (hw.2.1.abs.const_mul (M : ℝ)).mono'
            (hf_meas.aestronglyMeasurable.mul (ht_meas M).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (abs_entropyDualClamp_le M (f x)) (abs_nonneg _))
        rw [← integral_sub h1 hconst]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [h]; ring)
      rw [heq]
      exact hlim.sub tendsto_const_nhds
    refine le_of_tendsto hsub_lim (Eventually.of_forall fun n ↦ ?_)
    have hun_mul_int : Integrable (fun x ↦ u n x * entropyDualClamp M (f x)) μ :=
      ((hw.1 n).abs.const_mul (M : ℝ)).mono'
        ((hw.1 n).aestronglyMeasurable.mul (ht_meas M).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_entropyDualClamp_le M (f x)) (abs_nonneg _))
    rw [← integral_sub hun_mul_int hconst]
    refine (integral_mono_ae (hun_mul_int.sub hconst) (hu_int n) ?_).trans (hu_le n)
    filter_upwards [hu_nn n] with x hx
    dsimp only [Pi.sub_apply]
    simpa only [mul_comm (u n x)] using mul_log_ge_legendre (t := entropyDualClamp M (f x)) hx
  -- Pass to the limit M → ∞ via Monotone Convergence on `h M + exp(-1) ≥ 0`
  let e1 : ℝ := Real.exp (-1)
  have hshift_lint : ∫⁻ x, ENNReal.ofReal (f x * Real.log (f x) + e1) ∂μ ≤
      ENNReal.ofReal (C + e1 * μ.real univ) := by
    have hsup : ∀ᵐ x ∂μ,
        ENNReal.ofReal (f x * Real.log (f x) + e1) =
          ⨆ M : ℕ, ENNReal.ofReal (h M x + e1) := by
      filter_upwards [hf_nn] with x hx
      obtain ⟨_, hmono, htend⟩ := entropyDualTerm_mono_and_ge hx
      have htend' : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (h M x + e1)) atTop
          (𝓝 (ENNReal.ofReal (f x * Real.log (f x) + e1))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.add tendsto_const_nhds)
      have hmono' : Monotone (fun M : ℕ ↦ ENNReal.ofReal (h M x + e1)) := fun a b hab ↦
        ENNReal.ofReal_le_ofReal (by linarith [hmono hab])
      exact (tendsto_nhds_unique htend' (tendsto_atTop_iSup hmono'))
    rw [lintegral_congr_ae hsup]
    have hM_meas : ∀ M : ℕ, Measurable (fun x ↦ ENNReal.ofReal (h M x + e1)) := fun M ↦
      (((ht_meas M).mul hf_meas).sub
        (Real.continuous_exp.measurable.comp ((ht_meas M).sub measurable_const))
        |>.add measurable_const).ennreal_ofReal
    have hmono_ae : ∀ M : ℕ, ∀ᵐ x ∂μ,
        ENNReal.ofReal (h M x + e1) ≤ ENNReal.ofReal (h (M + 1) x + e1) := fun M ↦ by
      filter_upwards [hf_nn] with x hx
      exact ENNReal.ofReal_le_ofReal
        (by linarith [(entropyDualTerm_mono_and_ge hx).2.1 (Nat.le_succ M)])
    rw [lintegral_iSup_ae hM_meas hmono_ae]
    refine iSup_le fun M ↦ ?_
    have hnnM : ∀ᵐ x ∂μ, 0 ≤ h M x + e1 := by
      filter_upwards [hf_nn] with x hx
      dsimp only [h, e1]
      linarith [(entropyDualTerm_mono_and_ge hx).1 M]
    have hh_add : Integrable (fun x ↦ h M x + e1) μ := (hh_int M).add (integrable_const e1)
    rw [← ofReal_integral_eq_lintegral_ofReal hh_add hnnM]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (hh_int M) (integrable_const e1), integral_const, smul_eq_mul, mul_comm]
    linarith [hh_le_C M]
  have hflog_shift_nn : ∀ᵐ x ∂μ, 0 ≤ f x * Real.log (f x) + e1 := by
    filter_upwards [hf_nn] with x hx
    have h0 := mul_log_ge_legendre (t := 0) hx
    simp only [zero_mul, zero_sub] at h0
    dsimp only [e1]
    linarith
  have hflog_shift_int : Integrable (fun x ↦ f x * Real.log (f x) + e1) μ :=
    integrable_of_ofReal_lintegral_lt_top
      ((hf_meas.mul (Real.measurable_log.comp hf_meas)).add measurable_const).aestronglyMeasurable
      hflog_shift_nn (lt_of_le_of_lt hshift_lint ENNReal.ofReal_lt_top)
  have hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) μ :=
    (hflog_shift_int.sub (integrable_const e1)).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hflog_le : ∫ x, f x * Real.log (f x) ∂μ ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hshift_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hflog_shift_int hflog_shift_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hflog_shift_nn)] at h1
    have hC_nn : 0 ≤ C + e1 * μ.real univ := by
      have h0 := integral_nonneg_of_ae (f := fun x ↦ h 0 x + e1) (by
        filter_upwards [hf_nn] with x hx
        dsimp only [Pi.zero_apply, h, e1]
        linarith [(entropyDualTerm_mono_and_ge hx).1 0])
      rw [integral_add (hh_int 0) (integrable_const e1),
        integral_const, smul_eq_mul, mul_comm] at h0
      linarith [hh_le_C 0]
    rw [ENNReal.toReal_ofReal hC_nn, integral_add hflog_int (integrable_const e1),
      integral_const, smul_eq_mul, mul_comm] at h1
    linarith
  have hfabs_int : Integrable (fun x ↦ f x * |Real.log (f x)|) μ := by
    refine (hflog_int.add (integrable_const (2 * e1))).mono'
      (hf_meas.mul (continuous_abs.measurable.comp
        (Real.measurable_log.comp hf_meas))).aestronglyMeasurable ?_
    filter_upwards [hf_nn] with x hx
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg hx (abs_nonneg _))]
    have hge := mul_log_ge_legendre (t := 0) hx
    simp only [zero_mul, zero_sub] at hge
    dsimp only [e1]
    rcases le_total 0 (Real.log (f x)) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith [Real.exp_pos (-1)]
    · rw [abs_of_nonpos hneg]; nlinarith
  exact ⟨hfabs_int, hflog_le⟩

/-- Global weak lower semicontinuity of the Boltzmann $H$-functional on
$\mathbb{R}^d \times \mathbb{R}^d$ under uniform Galilean second-moment confinement. -/
theorem boltzmann_entropy_weak_lsc_global {d : ℕ} {t K C : ℝ} (hK : 0 ≤ K)
    {u : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f)
    (hu_nn : ∀ n p, 0 ≤ u n p)
    (hw : TendstoWeakL1 volume u f)
    (hgal_int : ∀ n, Integrable (fun p ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) volume)
    (hgal_le : ∀ n, (∫ p, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) ≤ K)
    (hent_int : ∀ n, Integrable (fun p ↦ u n p * |Real.log (u n p)|) volume)
    (hent_le : ∀ n, (∫ p, u n p * Real.log (u n p)) ≤ C) :
    Integrable (fun p ↦ f p * |Real.log (f p)|) volume ∧
      (∫ p, f p * Real.log (f p)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin d)
  let r : E × E → ℝ := fun p ↦ ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2
  have hr_cont : Continuous r := by dsimp only [r]; fun_prop
  have hr_nn : ∀ p, 0 ≤ r p := fun p ↦ by dsimp only [r]; positivity
  -- Galilean shear preserves Lebesgue measure on `E × E`
  let shear : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun p ↦ (p.1 + t • p.2, p.2)
      invFun := fun p ↦ (p.1 - t • p.2, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hshear_mp : MeasurePreserving shear volume volume := by
    have hsk : MeasurePreserving (fun p : E × E ↦ (p.1, p.2 + t • p.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun v x ↦ x + t • v) (by fun_prop)
        (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (t • v)).map_eq)
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)
  have hgauss : ∀ c : ℝ, 0 < c →
      Integrable (fun p : E × E ↦ Real.exp (-c * r p)) volume ∧
        (∫ p : E × E, Real.exp (-c * r p)) = (Real.pi / c) ^ d := by
    intro c hc
    have h1d : Integrable (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)) volume :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := E) (b := (c : ℂ)) (by simpa using hc) 0 0).norm.congr
        (Eventually.of_forall fun v ↦ by
          dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
          have hre : (-(c : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hre, Complex.ofReal_re])
    have hprod_int : Integrable (fun p : E × E ↦ Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
        volume := by
      rw [Measure.volume_eq_prod]
      exact (h1d.mul_prod h1d).congr (Eventually.of_forall fun p ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hcomp_eq : (fun p : E × E ↦ Real.exp (-c * r (shear p))) =
        fun p : E × E ↦ Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
      ext p; simp [r, shear]
    have hint : Integrable (fun p : E × E ↦ Real.exp (-c * r p)) volume := by
      rw [← hshear_mp.integrable_comp_emb shear.measurableEmbedding]
      simpa only [Function.comp_def, hcomp_eq] using hprod_int
    have hval : (∫ p : E × E, Real.exp (-c * r p)) = (Real.pi / c) ^ d := by
      rw [← hshear_mp.integral_comp' (fun p : E × E ↦ Real.exp (-c * r p))]
      have hrewrite : (fun p : E × E ↦ Real.exp (-c * r (shear p))) =
          fun p ↦ Real.exp (-c * ‖p.1‖ ^ 2) * Real.exp (-c * ‖p.2‖ ^ 2) := by
        ext p; simp [r, shear, ← Real.exp_add]; ring_nf
      rw [hrewrite, Measure.volume_eq_prod,
        integral_prod_mul (f := fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2))
          (g := fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)),
        GaussianFourier.integral_rexp_neg_mul_sq_norm hc, finrank_euclideanSpace,
        Fintype.card_fin, ← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]
    exact ⟨hint, hval⟩
  -- For every R ≥ 1, define `ER = {p | r p ≤ R ^ 2}` of finite measure
  let ER : ℝ → Set (E × E) := fun R ↦ {p | r p ≤ R ^ 2}
  have hER_meas : ∀ R, MeasurableSet (ER R) := fun R ↦
    measurableSet_le hr_cont.measurable measurable_const
  have hER_fin : ∀ R : ℝ, 0 ≤ R → volume (ER R) < ∞ := by
    intro R hR
    have hpre : shear ⁻¹' ER R ⊆ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R := by
      intro p hp
      change ‖(p.1 + t • p.2) - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 at hp
      rw [add_sub_cancel_right] at hp
      refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
      · rw [dist_zero_right]; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.1]
      · rw [dist_zero_right]; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.2]
    calc volume (ER R) = volume (shear ⁻¹' ER R) := (hshear_mp.measure_preimage
          (hER_meas R).nullMeasurableSet).symm
      _ ≤ volume (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R) := measure_mono hpre
      _ < ∞ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  -- Local upper bound on `∫_{ER R} f log f` for every R ≥ 1
  have hlocal : ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (fun p ↦ f p * |Real.log (f p)|) (ER R) volume ∧
        (∫ p in ER R, f p * Real.log (f p)) ≤
          C + K / R + 2 * Real.exp (-1) * Real.exp (-R / 4) * (4 * Real.pi * R) ^ d := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have : IsFiniteMeasure (volume.restrict (ER R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hER_fin R hR_pos.le⟩
    have hu_log_int : ∀ n, Integrable (fun p ↦ u n p * Real.log (u n p)) volume := fun n ↦
      (hent_int n).mono' ((hw.1 n).aestronglyMeasurable.mul
        (Real.measurable_log.comp_aemeasurable
          (hw.1 n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn n p)])
    have hu_ER_le : ∀ n, (∫ p in ER R, u n p * Real.log (u n p)) ≤
        C + K / R + 2 * Real.exp (-1) * Real.exp (-R / 4) * (4 * Real.pi * R) ^ d := by
      intro n
      have hsplit := integral_add_compl (hER_meas R) (hu_log_int n)
      obtain ⟨hgc_int, hgc_val⟩ := hgauss (1 / (4 * R)) (by positivity)
      have htail_lb : -(K / R) -
          2 * Real.exp (-1) * Real.exp (-R / 4) * (4 * Real.pi * R) ^ d ≤
          ∫ p in (ER R)ᶜ, u n p * Real.log (u n p) := by
        have hlower_int : Integrable (fun p : E × E ↦
            -(r p / R) * u n p -
              2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-(1 / (4 * R)) * r p)) volume := by
          have h1 : Integrable (fun p : E × E ↦ -(r p / R) * u n p) volume :=
            ((hgal_int n).const_mul (-(1 / R))).congr
              (Eventually.of_forall fun p ↦ by dsimp only [r]; ring)
          exact h1.sub (hgc_int.const_mul (2 * Real.exp (-1) * Real.exp (-R / 4)))
        have hstep1 : (∫ p in (ER R)ᶜ, (-(r p / R) * u n p -
              2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-(1 / (4 * R)) * r p))) ≤
            ∫ p in (ER R)ᶜ, u n p * Real.log (u n p) := by
          refine integral_mono_ae hlower_int.integrableOn (hu_log_int n).integrableOn ?_
          change ∀ᵐ p ∂volume.restrict (ER R)ᶜ,
            -(r p / R) * u n p -
              2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-(1 / (4 * R)) * r p) ≤
            u n p * Real.log (u n p)
          rw [ae_restrict_iff' (hER_meas R).compl]
          refine Eventually.of_forall fun p hp ↦ ?_
          have hr_ge : R ^ 2 ≤ r p := le_of_not_ge hp
          have h := mul_log_neg_tail_bound (hu_nn n p) hR hr_ge
          have hexp_eq : -r p / (4 * R) = -(1 / (4 * R)) * r p := by ring
          rwa [hexp_eq] at h
        have hstep2 : -(K / R) -
            2 * Real.exp (-1) * Real.exp (-R / 4) * (4 * Real.pi * R) ^ d ≤
            ∫ p in (ER R)ᶜ, (-(r p / R) * u n p -
              2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-(1 / (4 * R)) * r p)) := by
          have h1 : Integrable (fun p : E × E ↦ -(r p / R) * u n p) volume :=
            ((hgal_int n).const_mul (-(1 / R))).congr
              (Eventually.of_forall fun p ↦ by dsimp only [r]; ring)
          have h2 : Integrable (fun p : E × E ↦
              2 * Real.exp (-1) * Real.exp (-R / 4) * Real.exp (-(1 / (4 * R)) * r p)) volume :=
            hgc_int.const_mul _
          rw [integral_sub h1.integrableOn h2.integrableOn]
          have hpart1 : -(K / R) ≤ ∫ p in (ER R)ᶜ, -(r p / R) * u n p := by
            have heq : (∫ p in (ER R)ᶜ, -(r p / R) * u n p) =
                -(1 / R) * ∫ p in (ER R)ᶜ, r p * u n p := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
            rw [heq]
            have hle : (∫ p in (ER R)ᶜ, r p * u n p) ≤ K :=
              (setIntegral_le_integral (hgal_int n)
                (Eventually.of_forall fun p ↦ mul_nonneg (hr_nn p) (hu_nn n p))).trans (hgal_le n)
            have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / R by positivity)
            linarith [show (1 / R) * K = K / R by ring]
          have hpart2 : (∫ p in (ER R)ᶜ, 2 * Real.exp (-1) * Real.exp (-R / 4) *
                Real.exp (-(1 / (4 * R)) * r p)) ≤
              2 * Real.exp (-1) * Real.exp (-R / 4) * (4 * Real.pi * R) ^ d := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle := setIntegral_le_integral (s := (ER R)ᶜ) hgc_int
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            rw [hgc_val, show Real.pi / (1 / (4 * R)) = 4 * Real.pi * R by field_simp] at hle
            exact hle
          linarith
        exact hstep2.trans hstep1
      linarith [hent_le n]
    exact integral_mul_log_le_of_tendstoWeakL1_finite (hw.restrict (hER_meas R)) hf_meas
      (fun n ↦ Eventually.of_forall fun p ↦ hu_nn n p)
      (fun n ↦ (hu_log_int n).integrableOn) hu_ER_le
  -- Weak Fatou gives `r * f` integrable with integral ≤ K
  have hrf : Integrable (fun p ↦ r p * f p) volume ∧ (∫ p, r p * f p) ≤ K :=
    hw.integrable_mul_and_integral_le (fun n ↦ Eventually.of_forall fun p ↦ hu_nn n p)
      hr_cont.measurable hr_nn hK fun n ↦ ⟨hgal_int n, hgal_le n⟩
  have hf_nn : ∀ᵐ p ∂volume, 0 ≤ f p := hw.ae_nonneg (fun n ↦ Eventually.of_forall (hu_nn n))
  -- Global integrability of `f * |log f|` via MCT on `ER (k + 1)`
  obtain ⟨hg4_int, hg4_val⟩ := hgauss (1 / 4) (by positivity)
  have hf_abs_log_int : Integrable (fun p ↦ f p * |Real.log (f p)|) volume := by
    refine ⟨(hf_meas.mul (continuous_abs.measurable.comp
      (Real.measurable_log.comp hf_meas))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    let B : ℕ → Set (E × E) := fun k ↦ ER ((k : ℝ) + 1)
    have hsup : (fun p ↦ ‖f p * |Real.log (f p)|‖ₑ) =
        fun p ↦ ⨆ k : ℕ, (B k).indicator (fun q ↦ ‖f q * |Real.log (f q)|‖ₑ) p := by
      ext p
      apply le_antisymm
      · obtain ⟨k, hk⟩ := exists_nat_ge (r p)
        refine le_iSup_of_le k ?_
        have hmem : p ∈ B k := by
          change r p ≤ ((k : ℝ) + 1) ^ 2
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [indicator_of_mem hmem]
      · exact iSup_le fun k ↦ by by_cases hp : p ∈ B k <;> simp [hp]
    rw [hsup, lintegral_iSup]
    · have hdecay : Tendsto (fun R : ℝ ↦ (4 * Real.pi * R) ^ d * Real.exp (-R / 4))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-x)) atTop (𝓝 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d)
        have h2 := h1.comp (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4))
        have h3 := h2.const_mul ((16 * Real.pi) ^ d)
        simpa only [mul_zero] using h3.congr fun R ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [← mul_assoc, ← mul_pow, show (16 * Real.pi) * (R / 4) = 4 * Real.pi * R by ring,
            show -(R / 4) = -R / 4 by ring]
      obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, ∀ k : ℕ,
          (4 * Real.pi * ((k : ℝ) + 1)) ^ d * Real.exp (-((k : ℝ) + 1) / 4) ≤ D0 := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hdecay.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) 1 zero_lt_one
        let D0 := max 1 (Finset.sup' (Finset.range (N + 1))
          ⟨0, Finset.mem_range.mpr (by omega)⟩
          fun k ↦ (4 * Real.pi * ((k : ℝ) + 1)) ^ d * Real.exp (-((k : ℝ) + 1) / 4))
        refine ⟨D0, fun k ↦ ?_⟩
        by_cases hk : N ≤ k
        · have h1 := hN k hk
          dsimp only [Function.comp_apply] at h1
          have hnn_k : 0 ≤ (4 * Real.pi * ((k : ℝ) + 1)) ^ d *
              Real.exp (-((k : ℝ) + 1) / 4) := by positivity
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_k] at h1
          exact h1.le.trans (le_max_left _ _)
        · dsimp only [D0]
          exact (Finset.le_sup' (f := fun j : ℕ ↦ (4 * Real.pi * ((j : ℝ) + 1)) ^ d *
            Real.exp (-((j : ℝ) + 1) / 4))
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hk)))).trans
            (le_max_right _ _)
      refine lt_of_le_of_lt
        (b := ENNReal.ofReal (max (C + K + 2 * Real.exp (-1) * D0 + K +
          4 * Real.exp (-1) * (4 * Real.pi) ^ d) 0))
        (iSup_le fun k ↦ ?_) ENNReal.ofReal_lt_top
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      obtain ⟨hint_k, hle_k⟩ := hlocal ((k : ℝ) + 1) hk1
      rw [lintegral_indicator (hER_meas _), ← ofReal_integral_norm_eq_lintegral_eNorm hint_k]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpoint : ∀ᵐ p ∂volume.restrict (B k),
          ‖f p * |Real.log (f p)|‖ ≤
            f p * Real.log (f p) + r p * f p + 4 * Real.exp (-1) * Real.exp (-(1 / 4) * r p) := by
        filter_upwards [ae_restrict_of_ae hf_nn] with p hp
        rw [Real.norm_of_nonneg (mul_nonneg hp (abs_nonneg _))]
        rcases hp.eq_or_lt with h0 | hpos
        · simp only [← h0, Real.log_zero, abs_zero, mul_zero, add_zero, zero_add]; positivity
        · rcases le_or_gt 1 (f p) with h1 | h1
          · rw [abs_of_nonneg (Real.log_nonneg h1)]
            nlinarith [mul_nonneg (hr_nn p) hp, Real.exp_pos (-1), Real.exp_pos (-(1 / 4) * r p)]
          · rw [abs_of_neg (Real.log_neg hpos h1)]
            by_cases hl : -Real.log (f p) ≤ r p / 2
            · nlinarith [Real.exp_pos (-1), Real.exp_pos (-(1 / 4) * r p)]
            · push Not at hl
              have hexp :=
                Real.exp_le_exp.mpr (show Real.log (f p) / 2 ≤ -(1 / 4) * r p by linarith)
              have hlin := Real.add_one_le_exp (-Real.log (f p) / 2 - 1)
              have hprod : f p * Real.exp (-Real.log (f p) / 2 - 1) =
                  Real.exp (-1) * Real.exp (Real.log (f p) / 2) := by
                calc f p * Real.exp (-Real.log (f p) / 2 - 1)
                    = Real.exp (Real.log (f p)) * Real.exp (-Real.log (f p) / 2 - 1) := by
                        rw [Real.exp_log hpos]
                  _ = Real.exp (-1) * Real.exp (Real.log (f p) / 2) := by
                        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              nlinarith [mul_nonneg (hr_nn p) hp, Real.exp_pos (-1)]
      have hlog_int_k : IntegrableOn (fun p ↦ f p * Real.log (f p)) (B k) volume :=
        hint_k.mono' (hf_meas.mul (Real.measurable_log.comp hf_meas)).aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_of_ae hf_nn] with p hp
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp])
      have h12_k : IntegrableOn (fun p ↦ f p * Real.log (f p) + r p * f p) (B k) volume :=
        hlog_int_k.add hrf.1.integrableOn
      have hsum_int : IntegrableOn (fun p ↦
          f p * Real.log (f p) + r p * f p + 4 * Real.exp (-1) * Real.exp (-(1 / 4) * r p))
          (B k) volume :=
        h12_k.add (hg4_int.const_mul _).integrableOn
      calc (∫ p in B k, ‖f p * |Real.log (f p)|‖)
          ≤ ∫ p in B k, (f p * Real.log (f p) + r p * f p +
              4 * Real.exp (-1) * Real.exp (-(1 / 4) * r p)) :=
            integral_mono_ae hint_k.norm hsum_int hpoint
        _ = (∫ p in B k, f p * Real.log (f p)) + (∫ p in B k, r p * f p) +
              (∫ p in B k, 4 * Real.exp (-1) * Real.exp (-(1 / 4) * r p)) := by
            rw [integral_add h12_k (hg4_int.const_mul _).integrableOn,
              integral_add hlog_int_k hrf.1.integrableOn]
        _ ≤ (C + K / ((k : ℝ) + 1) + 2 * Real.exp (-1) * Real.exp (-((k : ℝ) + 1) / 4) *
              (4 * Real.pi * ((k : ℝ) + 1)) ^ d) + K +
              4 * Real.exp (-1) * (4 * Real.pi) ^ d := by
            have h2 : (∫ p in B k, r p * f p) ≤ K :=
              (setIntegral_le_integral hrf.1 (hf_nn.mono fun p hp ↦ mul_nonneg (hr_nn p) hp)).trans
                hrf.2
            have h3 : (∫ p in B k, 4 * Real.exp (-1) * Real.exp (-(1 / 4) * r p)) ≤
                4 * Real.exp (-1) * (4 * Real.pi) ^ d := by
              rw [integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have := setIntegral_le_integral (s := B k) hg4_int
                (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              rw [hg4_val, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring] at this
              exact this
            linarith
        _ ≤ C + K + 2 * Real.exp (-1) * D0 + K + 4 * Real.exp (-1) * (4 * Real.pi) ^ d := by
            have hKR : K / ((k : ℝ) + 1) ≤ K := div_le_self hK hk1
            have hD : Real.exp (-((k : ℝ) + 1) / 4) * (4 * Real.pi * ((k : ℝ) + 1)) ^ d ≤ D0 := by
              rw [mul_comm]; exact hD0 k
            nlinarith [Real.exp_pos (-1)]
        _ ≤ max _ 0 := le_max_left _ _
    · exact fun k ↦ (hf_meas.mul (continuous_abs.measurable.comp
        (Real.measurable_log.comp hf_meas))).eNorm.indicator (hER_meas _)
    · intro a b hab p
      dsimp only
      by_cases hp : p ∈ B a
      · have hsub : B a ⊆ B b := fun q hq ↦ by
          change r q ≤ ((a : ℝ) + 1) ^ 2 at hq
          change r q ≤ ((b : ℝ) + 1) ^ 2
          have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hab]
          nlinarith [Nat.cast_nonneg (α := ℝ) a]
        rw [indicator_of_mem hp, indicator_of_mem (hsub hp)]
      · rw [indicator_of_notMem hp]; exact zero_le
  -- Pass `R = k + 1 → ∞` by DCT to get `∫ f log f ≤ C`
  have hf_log_int : Integrable (fun p ↦ f p * Real.log (f p)) volume :=
    hf_abs_log_int.mono' (hf_meas.mul (Real.measurable_log.comp hf_meas)).aestronglyMeasurable
      (hf_nn.mono fun p hp ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp])
  have hlhs_lim : Tendsto (fun k : ℕ ↦ ∫ p in ER ((k : ℝ) + 1), f p * Real.log (f p)) atTop
      (𝓝 (∫ p, f p * Real.log (f p))) := by
    have h2 := tendsto_integral_of_dominated_convergence (fun p ↦ |f p * Real.log (f p)|)
      (fun k ↦ hf_log_int.aestronglyMeasurable.indicator (hER_meas ((k : ℝ) + 1)))
      hf_log_int.abs
      (fun k ↦ Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ ER ((k : ℝ) + 1)
        · rw [indicator_of_mem hp, Real.norm_eq_abs]
        · rw [indicator_of_notMem hp, norm_zero]; positivity)
      (Eventually.of_forall fun p ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_ge (r p)
        exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ by
          refine indicator_of_mem ?_ _
          change r p ≤ ((k : ℝ) + 1) ^ 2
          have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          nlinarith [Nat.cast_nonneg (α := ℝ) k])
    exact h2.congr fun k ↦ integral_indicator (hER_meas ((k : ℝ) + 1))
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      C + K / ((k : ℝ) + 1) + 2 * Real.exp (-1) * Real.exp (-((k : ℝ) + 1) / 4) *
        (4 * Real.pi * ((k : ℝ) + 1)) ^ d) atTop (𝓝 C) := by
    have hK_lim : Tendsto (fun k : ℕ ↦ K / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hE_lim : Tendsto (fun k : ℕ ↦
        2 * Real.exp (-1) * Real.exp (-((k : ℝ) + 1) / 4) *
          (4 * Real.pi * ((k : ℝ) + 1)) ^ d) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
      have h2 := h1.comp ((tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const (by positivity : (0 : ℝ) < 4))
      have h3 := h2.const_mul (2 * Real.exp (-1) * (16 * Real.pi) ^ d)
      simpa only [mul_zero] using h3.congr fun k ↦ by
        dsimp only [Function.comp_apply]
        have hmul : (16 * Real.pi) ^ d * (((k : ℝ) + 1) / 4) ^ d =
            (4 * Real.pi * ((k : ℝ) + 1)) ^ d := by
          rw [← mul_pow]; congr 1; ring
        have hexp : -(((k : ℝ) + 1) / 4) = -((k : ℝ) + 1) / 4 := by ring
        rw [hexp]; linear_combination 2 * Real.exp (-1) * Real.exp (-((k : ℝ) + 1) / 4) * hmul
    simpa using (tendsto_const_nhds.add hK_lim).add hE_lim
  exact ⟨hf_abs_log_int, le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Eventually.of_forall fun k ↦
      (hlocal ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])).2)⟩

end EntropyWeakLSC

/-! ### Section 3: Variational Weak Lower Semicontinuity of Entropy Dissipation -/

section DissipationWeakLSC

/-- Linearized entropy dissipation supporting form
$g(r; a, b) = (\log r + 1 - r^{-1}) a + (-\log r + 1 - r) b$. -/
noncomputable def dissipLinearForm (r a b : ℝ) : ℝ :=
  (Real.log r + 1 - r⁻¹) * a + (-Real.log r + 1 - r) * b

/-- Unfolding formula for `dissipLinearForm`. -/
lemma dissipLinearForm_def (r a b : ℝ) :
    dissipLinearForm r a b =
      (Real.log r + 1 - r⁻¹) * a + (-Real.log r + 1 - r) * b := rfl

/-- At unit ratio $r = 1$, the linearized dissipation supporting form vanishes identically. -/
@[simp]
lemma dissipLinearForm_one (a b : ℝ) : dissipLinearForm 1 a b = 0 := by
  simp [dissipLinearForm]

/-- Clamped ratio $r_M(a, b) \in [M^{-1}, M]$ realizing the variational supremum for
$(a - b) \log(a / b)$. -/
noncomputable def dissipRatioClamp (M a b : ℝ) : ℝ :=
  if a ≤ 0 then (if b ≤ 0 then 1 else M⁻¹)
  else if b ≤ 0 then M
  else max M⁻¹ (min M (a / b))

/-- Unfolding formula for `dissipRatioClamp`. -/
lemma dissipRatioClamp_def (M a b : ℝ) :
    dissipRatioClamp M a b =
      if a ≤ 0 then (if b ≤ 0 then 1 else M⁻¹)
      else if b ≤ 0 then M
      else max M⁻¹ (min M (a / b)) := rfl

/-- Universal tangent-plane lower bound $g(r; a, b) \le (a - b) \log(a / b)$ for all
$r > 0, a > 0, b > 0$. -/
lemma dissipLinearForm_le {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    dissipLinearForm r a b ≤ (a - b) * Real.log (a / b) := by
  let x : ℝ := a / (b * r)
  have hx : 0 < x := by positivity
  have h1 : 0 ≤ x * Real.log x - x + 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hm
    linarith
  have h2 : 0 ≤ x - 1 - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hid : (a - b) * Real.log (a / b) - dissipLinearForm r a b =
      b * r * (x * Real.log x - x + 1) + b * (x - 1 - Real.log x) := by
    have hlogx : Real.log x = Real.log (a / b) - Real.log r := by
      dsimp only [x]
      rw [show a / (b * r) = (a / b) / r by ring, Real.log_div (div_pos ha hb).ne' hr.ne']
    dsimp only [dissipLinearForm]
    rw [hlogx]
    dsimp only [x]
    field_simp [ha.ne', hb.ne', hr.ne']
    ring
  nlinarith [mul_nonneg (mul_nonneg hb.le hr.le) h1, mul_nonneg hb.le h2]

/-- Derivative sign / unimodality of $r \mapsto g(r; a, b)$: increasing on $(0, a/b]$ and
decreasing on $[a/b, \infty)$. -/
private lemma dissipLinearForm_mono_on_Ioc {a b r₁ r₂ : ℝ} (hb : 0 ≤ b)
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ * b ≤ a) :
    dissipLinearForm r₁ a b ≤ dissipLinearForm r₂ a b := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hlog : Real.log r₂ - Real.log r₁ = Real.log (r₂ / r₁) :=
    (Real.log_div hr₂.ne' hr₁.ne').symm
  have hdiff : dissipLinearForm r₂ a b - dissipLinearForm r₁ a b =
      (a - b) * Real.log (r₂ / r₁) + (r₁⁻¹ - r₂⁻¹) * a - (r₂ - r₁) * b := by
    dsimp only [dissipLinearForm]; rw [← hlog]; ring
  have hlow : 1 - r₁ / r₂ ≤ Real.log (r₂ / r₁) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr₁ hr₂)
    conv_lhs at h => rw [show r₁ / r₂ = (r₂ / r₁)⁻¹ by field_simp, Real.log_inv]
    linarith
  have hup : Real.log (r₂ / r₁) ≤ r₂ / r₁ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr₂ hr₁)
  have hkey : 0 ≤ (a - b) * Real.log (r₂ / r₁) + (r₁⁻¹ - r₂⁻¹) * a - (r₂ - r₁) * b := by
    by_cases hab : b ≤ a
    · have hm := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hab)
      have hsimp : (a - b) * (1 - r₁ / r₂) + (r₁⁻¹ - r₂⁻¹) * a - (r₂ - r₁) * b =
          (r₂ - r₁) / (r₁ * r₂) * ((r₁ + 1) * a - r₁ * (r₂ + 1) * b) := by
        field_simp; ring
      have h1 : r₁ * b ≤ a := (mul_le_mul_of_nonneg_right h12 hb).trans h2
      have h2' : r₁ * (r₂ * b) ≤ r₁ * a := mul_le_mul_of_nonneg_left h2 hr₁.le
      have hnn : 0 ≤ (r₂ - r₁) / (r₁ * r₂) * ((r₁ + 1) * a - r₁ * (r₂ + 1) * b) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr h12) (mul_pos hr₁ hr₂).le) (by nlinarith)
      linarith
    · push Not at hab
      have hm := mul_le_mul_of_nonpos_left hup (sub_nonpos.mpr hab.le)
      have hsimp : (a - b) * (r₂ / r₁ - 1) + (r₁⁻¹ - r₂⁻¹) * a - (r₂ - r₁) * b =
          (r₂ - r₁) / (r₁ * r₂) * ((r₂ + 1) * a - (r₁ * r₂ + r₂) * b) := by field_simp; ring
      have h1 : r₂ * b ≤ a := h2
      have h2' : r₁ * (r₂ * b) ≤ r₂ * a :=
        mul_le_mul h12 h2 (mul_nonneg hr₂.le hb) hr₂.le
      have hnn : 0 ≤ (r₂ - r₁) / (r₁ * r₂) * ((r₂ + 1) * a - (r₁ * r₂ + r₂) * b) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr h12) (mul_pos hr₁ hr₂).le) (by nlinarith)
      linarith
  linarith

private lemma dissipLinearForm_anti_on_Ici {a b r₁ r₂ : ℝ} (ha : 0 ≤ a)
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (h1 : a ≤ r₁ * b) :
    dissipLinearForm r₂ a b ≤ dissipLinearForm r₁ a b := by
  have hsym : ∀ r : ℝ, 0 < r → dissipLinearForm r a b = dissipLinearForm r⁻¹ b a := fun r hr ↦ by
    dsimp only [dissipLinearForm]; rw [Real.log_inv, inv_inv]; ring
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  rw [hsym r₁ hr₁, hsym r₂ hr₂]
  refine dissipLinearForm_mono_on_Ioc ha (inv_pos.mpr hr₂)
    (inv_anti₀ hr₁ h12) ?_
  rw [inv_mul_le_iff₀ hr₁]; exact h1

/-- For $M \ge 1$, the clamped ratio `dissipRatioClamp M a b` lies in $[M^{-1}, M]$. -/
lemma dissipRatioClamp_bounds {M a b : ℝ} (hM : 1 ≤ M) :
    M⁻¹ ≤ dissipRatioClamp M a b ∧ dissipRatioClamp M a b ≤ M := by
  have hMpos : 0 < M := by linarith
  have hinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  dsimp only [dissipRatioClamp]
  split_ifs
  · exact ⟨hinv_le, hM⟩
  · exact ⟨le_rfl, hinv_le.trans hM⟩
  · exact ⟨hinv_le.trans hM, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le (hinv_le.trans hM) (min_le_left _ _)⟩

/-- For $a, b \ge 0$, evaluating `dissipLinearForm` at `dissipRatioClamp M a b` is nonnegative for
all $M \ge 1$ and monotone nondecreasing in $M \ge 1$. -/
lemma dissipLinearForm_clamp_props {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ M : ℝ, 1 ≤ M → 0 ≤ dissipLinearForm (dissipRatioClamp M a b) a b) ∧
    (∀ M₁ M₂ : ℝ, 1 ≤ M₁ → M₁ ≤ M₂ →
      dissipLinearForm (dissipRatioClamp M₁ a b) a b ≤
        dissipLinearForm (dissipRatioClamp M₂ a b) a b) := by
  have h1zero : dissipLinearForm 1 a b = 0 := dissipLinearForm_one a b
  rcases ha.eq_or_lt with rfl | ha_pos
  · rcases hb.eq_or_lt with rfl | hb_pos
    · refine ⟨fun M _ ↦ by simp [dissipRatioClamp],
        fun M₁ M₂ _ _ ↦ by simp [dissipRatioClamp]⟩
    · have hval : ∀ M : ℝ, dissipRatioClamp M 0 b = M⁻¹ := fun M ↦ by
        simp [dissipRatioClamp, not_le.mpr hb_pos]
      simp_rw [hval]
      refine ⟨fun M hM ↦ ?_, fun M₁ M₂ hM₁ h12 ↦ ?_⟩
      · have hMpos : 0 < M := by linarith
        conv_lhs => rw [← h1zero]
        exact dissipLinearForm_anti_on_Ici le_rfl (inv_pos.mpr hMpos)
          (inv_le_one_of_one_le₀ hM) (by positivity)
      · have hM₁pos : 0 < M₁ := by linarith
        have hM₂pos : 0 < M₂ := by linarith
        exact dissipLinearForm_anti_on_Ici le_rfl (inv_pos.mpr hM₂pos)
          (inv_anti₀ hM₁pos h12) (by positivity)
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have hval : ∀ M : ℝ, dissipRatioClamp M a 0 = M := fun M ↦ by
        simp [dissipRatioClamp, not_le.mpr ha_pos]
      simp_rw [hval]
      refine ⟨fun M hM ↦ ?_, fun M₁ M₂ hM₁ h12 ↦ ?_⟩
      · conv_lhs => rw [← h1zero]
        exact dissipLinearForm_mono_on_Ioc le_rfl zero_lt_one hM (by linarith)
      · exact dissipLinearForm_mono_on_Ioc le_rfl (by linarith) h12 (by linarith)
    · have hval : ∀ M : ℝ, dissipRatioClamp M a b = max M⁻¹ (min M (a / b)) := fun M ↦ by
        simp [dissipRatioClamp, not_le.mpr ha_pos, not_le.mpr hb_pos]
      simp_rw [hval]
      rcases le_total b a with hba | hab
      · have hratio : 1 ≤ a / b := (one_le_div hb_pos).mpr hba
        have hsimp : ∀ M : ℝ, 1 ≤ M → max M⁻¹ (min M (a / b)) = min M (a / b) := fun M hM ↦
          max_eq_right ((inv_le_one_of_one_le₀ hM).trans (le_min hM hratio))
        refine ⟨fun M hM ↦ ?_, fun M₁ M₂ hM₁ h12 ↦ ?_⟩
        · rw [hsimp M hM, ← h1zero]
          exact dissipLinearForm_mono_on_Ioc hb zero_lt_one (le_min hM hratio)
            ((le_div_iff₀ hb_pos).mp (min_le_right _ _))
        · rw [hsimp M₁ hM₁, hsimp M₂ (hM₁.trans h12)]
          exact dissipLinearForm_mono_on_Ioc hb
            (lt_of_lt_of_le zero_lt_one (le_min hM₁ hratio))
            (min_le_min_right _ h12) ((le_div_iff₀ hb_pos).mp (min_le_right _ _))
      · have hratio : a / b ≤ 1 := (div_le_one hb_pos).mpr hab
        have hsimp : ∀ M : ℝ, 1 ≤ M → max M⁻¹ (min M (a / b)) = max M⁻¹ (a / b) := fun M hM ↦ by
          rw [min_eq_right (hratio.trans hM)]
        refine ⟨fun M hM ↦ ?_, fun M₁ M₂ hM₁ h12 ↦ ?_⟩
        · rw [hsimp M hM, ← h1zero]
          exact dissipLinearForm_anti_on_Ici ha
            (lt_of_lt_of_le (div_pos ha_pos hb_pos) (le_max_right _ _))
            (max_le (inv_le_one_of_one_le₀ hM) hratio)
            ((div_le_iff₀ hb_pos).mp (le_max_right _ _))
        · rw [hsimp M₁ hM₁, hsimp M₂ (hM₁.trans h12)]
          exact dissipLinearForm_anti_on_Ici ha
            (lt_of_lt_of_le (div_pos ha_pos hb_pos) (le_max_right _ _))
            (max_le_max_right _ (inv_anti₀ (by linarith) h12))
            ((div_le_iff₀ hb_pos).mp (le_max_right _ _))

/-- Variational weak lower semicontinuity of entropy dissipation on a measure space, simultaneously
yielding zero-product compatibility $a = 0 \iff b = 0$ almost everywhere on $\{w > 0\}$. -/
theorem dissipation_weak_lsc_and_zero_compat {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    {w : ℕ → α → ℝ} {wLim : α → ℝ} {a b : ℕ → α → ℝ} {aLim bLim : α → ℝ} {C : ℝ}
    (hw_meas : ∀ n, Measurable (w n)) (hwLim_meas : Measurable wLim)
    (hw_nn : ∀ n x, 0 ≤ w n x) (hw_mono : ∀ n m x, n ≤ m → w n x ≤ w m x)
    (hw_lim : ∀ x, Tendsto (fun n ↦ w n x) atTop (𝓝 (wLim x)))
    (ha_pos : ∀ n, ∀ᵐ x ∂μ, 0 < a n x) (hb_pos : ∀ n, ∀ᵐ x ∂μ, 0 < b n x)
    (haLim_meas : Measurable aLim) (hbLim_meas : Measurable bLim)
    (hwa : TendstoWeakL1 μ a aLim) (hwb : TendstoWeakL1 μ b bLim)
    (hdiss_int : ∀ n, Integrable (fun x ↦ w n x * (a n x - b n x) * Real.log (a n x / b n x)) μ)
    (hdiss_le : ∀ n, ∫ x, w n x * (a n x - b n x) * Real.log (a n x / b n x) ∂μ ≤ C) :
    (∀ᵐ x ∂μ, 0 < wLim x → (aLim x = 0 ↔ bLim x = 0)) ∧
      Integrable (fun x ↦ wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x)) μ ∧
      ∫ x, wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x) ∂μ ≤ C := by
  have haLim_nn : ∀ᵐ x ∂μ, 0 ≤ aLim x :=
    hwa.ae_nonneg (fun n ↦ (ha_pos n).mono fun _ h ↦ h.le)
  have hbLim_nn : ∀ᵐ x ∂μ, 0 ≤ bLim x :=
    hwb.ae_nonneg (fun n ↦ (hb_pos n).mono fun _ h ↦ h.le)
  have hwLim_nn : ∀ x, 0 ≤ wLim x := fun x ↦
    ge_of_tendsto (hw_lim x) (Eventually.of_forall fun n ↦ hw_nn n x)
  have hw_le_lim : ∀ n x, w n x ≤ wLim x := fun n x ↦
    ge_of_tendsto (hw_lim x) (eventually_atTop.mpr ⟨n, fun m hm ↦ hw_mono n m x hm⟩)
  -- For every K ≥ 1 (bounding `w_K`) and M ≥ 1 (ratio clamp), pass to the weak limit
  let wCut : ℕ → α → ℝ := fun K x ↦ min (w K x) (K : ℝ)
  have hwCut_meas : ∀ K, Measurable (wCut K) := fun K ↦ (hw_meas K).min measurable_const
  have hwCut_nn : ∀ K x, 0 ≤ wCut K x := fun K x ↦ le_min (hw_nn K x) (Nat.cast_nonneg K)
  have hwCut_le_K : ∀ K x, wCut K x ≤ K := fun K x ↦ min_le_right _ _
  have hwCut_mono : ∀ K₁ K₂ x, K₁ ≤ K₂ → wCut K₁ x ≤ wCut K₂ x := fun K₁ K₂ x h12 ↦
    min_le_min (hw_mono K₁ K₂ x h12) (Nat.cast_le.mpr h12)
  have hwCut_tendsto : ∀ x, Tendsto (fun K : ℕ ↦ wCut K x) atTop (𝓝 (wLim x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge (wLim x)
    refine (hw_lim x).congr' (eventually_atTop.mpr ⟨N, fun K hK ↦ ?_⟩)
    exact (min_eq_left ((hw_le_lim K x).trans (hN.trans (Nat.cast_le.mpr hK)))).symm
  have hr_meas : ∀ M : ℕ,
      Measurable (fun x ↦ dissipRatioClamp ((M : ℝ) + 1) (aLim x) (bLim x)) := by
    intro M
    refine Measurable.ite (measurableSet_le haLim_meas measurable_const)
      (Measurable.ite (measurableSet_le hbLim_meas measurable_const)
        measurable_const measurable_const)
      (Measurable.ite (measurableSet_le hbLim_meas measurable_const)
        measurable_const
        (measurable_const.max (measurable_const.min (haLim_meas.div hbLim_meas))))
  have hKM_le : ∀ K M : ℕ,
      ∫ x, wCut K x * dissipLinearForm (dissipRatioClamp ((M : ℝ) + 1) (aLim x) (bLim x))
        (aLim x) (bLim x) ∂μ ≤ C := by
    intro K M
    let M' : ℝ := (M : ℝ) + 1
    have hM' : 1 ≤ M' := by dsimp only [M']; linarith [Nat.cast_nonneg (α := ℝ) M]
    have hM'_pos : 0 < M' := by linarith
    let r : α → ℝ := fun x ↦ dissipRatioClamp M' (aLim x) (bLim x)
    have hr_b : ∀ x, M'⁻¹ ≤ r x ∧ r x ≤ M' := fun x ↦ dissipRatioClamp_bounds hM'
    let cA : α → ℝ := fun x ↦ wCut K x * (Real.log (r x) + 1 - (r x)⁻¹)
    let cB : α → ℝ := fun x ↦ wCut K x * (-Real.log (r x) + 1 - r x)
    have hcA_meas : Measurable cA :=
      (hwCut_meas K).mul (((Real.measurable_log.comp (hr_meas M)).add measurable_const).sub
        (hr_meas M).inv)
    have hcB_meas : Measurable cB :=
      (hwCut_meas K).mul ((((Real.measurable_log.comp (hr_meas M)).neg).add measurable_const).sub
        (hr_meas M))
    have hc_bdd : ∀ x, |Real.log (r x)| ≤ Real.log M' := fun x ↦ by
      rw [abs_le]
      have h1 := Real.log_le_log (inv_pos.mpr hM'_pos) (hr_b x).1
      rw [Real.log_inv] at h1
      exact ⟨h1, Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hM'_pos) (hr_b x).1) (hr_b x).2⟩
    have hcA_bdd : ∃ B : ℝ, ∀ᵐ x ∂μ, |cA x| ≤ B := by
      refine ⟨(K : ℝ) * (Real.log M' + 1 + M'), Eventually.of_forall fun x ↦ ?_⟩
      rw [abs_mul, abs_of_nonneg (hwCut_nn K x)]
      have h1 : |Real.log (r x) + 1 - (r x)⁻¹| ≤ Real.log M' + 1 + M' := by
        have hinv : (r x)⁻¹ ≤ M' := by
          have := inv_anti₀ (inv_pos.mpr hM'_pos) (hr_b x).1; rwa [inv_inv] at this
        have hinv_nn : 0 ≤ (r x)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le (inv_pos.mpr hM'_pos)
          (hr_b x).1).le
        have h1a := abs_add_le (Real.log (r x)) 1
        rw [abs_one] at h1a
        have htri : |Real.log (r x) + 1 - (r x)⁻¹| ≤ |Real.log (r x)| + 1 + |(r x)⁻¹| :=
          (abs_sub _ _).trans (by linarith)
        rw [abs_of_nonneg hinv_nn] at htri
        linarith [hc_bdd x]
      exact mul_le_mul (hwCut_le_K K x) h1 (abs_nonneg _) (Nat.cast_nonneg K)
    have hcB_bdd : ∃ B : ℝ, ∀ᵐ x ∂μ, |cB x| ≤ B := by
      refine ⟨(K : ℝ) * (Real.log M' + 1 + M'), Eventually.of_forall fun x ↦ ?_⟩
      rw [abs_mul, abs_of_nonneg (hwCut_nn K x)]
      have h1 : |-Real.log (r x) + 1 - r x| ≤ Real.log M' + 1 + M' := by
        have hr_nn : 0 ≤ r x := (lt_of_lt_of_le (inv_pos.mpr hM'_pos) (hr_b x).1).le
        have h1a := abs_add_le (-Real.log (r x)) 1
        rw [abs_neg, abs_one] at h1a
        have htri : |-Real.log (r x) + 1 - r x| ≤ |Real.log (r x)| + 1 + |r x| :=
          (abs_sub _ _).trans (by linarith)
        rw [abs_of_nonneg hr_nn] at htri
        linarith [hc_bdd x, (hr_b x).2]
      exact mul_le_mul (hwCut_le_K K x) h1 (abs_nonneg _) (Nat.cast_nonneg K)
    have hlimA := hwa.2.2 cA hcA_meas.aestronglyMeasurable hcA_bdd
    have hlimB := hwb.2.2 cB hcB_meas.aestronglyMeasurable hcB_bdd
    have hlim := hlimA.add hlimB
    have hlhs_eq : (∫ x, aLim x * cA x ∂μ) + (∫ x, bLim x * cB x ∂μ) =
        ∫ x, wCut K x * dissipLinearForm (r x) (aLim x) (bLim x) ∂μ := by
      obtain ⟨BA, hBA⟩ := hcA_bdd
      obtain ⟨BB, hBB⟩ := hcB_bdd
      have hA_int : Integrable (fun x ↦ aLim x * cA x) μ :=
        (hwa.2.1.abs.const_mul (max BA 0)).mono'
          (haLim_meas.aestronglyMeasurable.mul hcA_meas.aestronglyMeasurable)
          (hBA.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _))
      have hB_int : Integrable (fun x ↦ bLim x * cB x) μ :=
        (hwb.2.1.abs.const_mul (max BB 0)).mono'
          (hbLim_meas.aestronglyMeasurable.mul hcB_meas.aestronglyMeasurable)
          (hBB.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _))
      rw [← integral_add hA_int hB_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply, cA, cB, dissipLinearForm]; ring
    rw [hlhs_eq] at hlim
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩)
    obtain ⟨BA, hBA⟩ := hcA_bdd
    obtain ⟨BB, hBB⟩ := hcB_bdd
    have hnA_int : Integrable (fun x ↦ a n x * cA x) μ :=
      ((hwa.1 n).abs.const_mul (max BA 0)).mono'
        ((hwa.1 n).aestronglyMeasurable.mul hcA_meas.aestronglyMeasurable)
        (hBA.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _))
    have hnB_int : Integrable (fun x ↦ b n x * cB x) μ :=
      ((hwb.1 n).abs.const_mul (max BB 0)).mono'
        ((hwb.1 n).aestronglyMeasurable.mul hcB_meas.aestronglyMeasurable)
        (hBB.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _))
    rw [← integral_add hnA_int hnB_int]
    refine (integral_mono_ae (hnA_int.add hnB_int) (hdiss_int n) ?_).trans (hdiss_le n)
    filter_upwards [ha_pos n, hb_pos n] with x hax hbx
    dsimp only [Pi.add_apply]
    have heq : a n x * cA x + b n x * cB x = wCut K x * dissipLinearForm (r x) (a n x) (b n x) := by
      dsimp only [cA, cB, dissipLinearForm]; ring
    rw [heq]
    have hstep1 := dissipLinearForm_le (lt_of_lt_of_le (inv_pos.mpr hM'_pos) (hr_b x).1) hax hbx
    have hphi_nn : 0 ≤ (a n x - b n x) * Real.log (a n x / b n x) := by
      rcases lt_trichotomy (a n x) (b n x) with hlt | heq' | hgt
      · have := Real.log_neg (div_pos hax hbx) ((div_lt_one hbx).mpr hlt); nlinarith
      · simp [heq']
      · have := Real.log_pos ((one_lt_div hbx).mpr hgt); nlinarith
    have hwle : wCut K x ≤ w n x := (min_le_left _ _).trans (hw_mono K n x hn)
    calc wCut K x * dissipLinearForm (r x) (a n x) (b n x)
        ≤ wCut K x * ((a n x - b n x) * Real.log (a n x / b n x)) :=
          mul_le_mul_of_nonneg_left hstep1 (hwCut_nn K x)
      _ ≤ w n x * ((a n x - b n x) * Real.log (a n x / b n x)) :=
          mul_le_mul_of_nonneg_right hwle hphi_nn
      _ = w n x * (a n x - b n x) * Real.log (a n x / b n x) := by ring
  -- Take diagonal `k = K = M → ∞` by Monotone Convergence!
  let F : ℕ → α → ℝ := fun k x ↦
    wCut k x * dissipLinearForm (dissipRatioClamp ((k : ℝ) + 1) (aLim x) (bLim x)) (aLim x) (bLim x)
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    (hwCut_meas k).mul ((((Real.measurable_log.comp (hr_meas k)).add measurable_const).sub
      (hr_meas k).inv).mul haLim_meas |>.add
      (((((Real.measurable_log.comp (hr_meas k)).neg).add measurable_const).sub
        (hr_meas k)).mul hbLim_meas))
  have hF_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ F k x := fun k ↦ by
    filter_upwards [haLim_nn, hbLim_nn] with x hax hbx
    exact mul_nonneg (hwCut_nn k x)
      ((dissipLinearForm_clamp_props hax hbx).1 ((k : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hF_mono : ∀ᵐ x ∂μ, Monotone (fun k ↦ ENNReal.ofReal (F k x)) := by
    filter_upwards [haLim_nn, hbLim_nn] with x hax hbx k₁ k₂ h12
    refine ENNReal.ofReal_le_ofReal ?_
    have hk₁ : (1 : ℝ) ≤ (k₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₁]
    have h12' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr h12]
    exact mul_le_mul (hwCut_mono k₁ k₂ x h12)
      ((dissipLinearForm_clamp_props hax hbx).2 _ _ hk₁ h12')
      ((dissipLinearForm_clamp_props hax hbx).1 _ hk₁) (hwCut_nn k₂ x)
  have hC_nn : 0 ≤ C := by
    have h0 := integral_nonneg_of_ae (hF_nn 0)
    exact h0.trans (hKM_le 0 0)
  have hsup_le : ∫⁻ x, (⨆ k : ℕ, ENNReal.ofReal (F k x)) ∂μ ≤ ENNReal.ofReal C := by
    rw [lintegral_iSup_ae (fun k ↦ (hF_meas k).ennreal_ofReal)
      (fun k ↦ hF_mono.mono fun x hmx ↦ hmx (Nat.le_succ k))]
    refine iSup_le fun k ↦ ?_
    have hFk_int : Integrable (F k) μ := by
      let M' : ℝ := (k : ℝ) + 1
      have hM' : 1 ≤ M' := by dsimp only [M']; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hM'_pos : 0 < M' := by linarith
      refine ((hwa.2.1.abs.add hwb.2.1.abs).const_mul ((k : ℝ) * (Real.log M' + 1 + M'))).mono'
        (hF_meas k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwCut_nn k x)]
      let rx : ℝ := dissipRatioClamp M' (aLim x) (bLim x)
      have hrb : M'⁻¹ ≤ rx ∧ rx ≤ M' := dissipRatioClamp_bounds hM'
      have hr_pos : 0 < rx := lt_of_lt_of_le (inv_pos.mpr hM'_pos) hrb.1
      have hlog_b : |Real.log rx| ≤ Real.log M' := by
        rw [abs_le]
        have h1 := Real.log_le_log (inv_pos.mpr hM'_pos) hrb.1
        rw [Real.log_inv] at h1
        exact ⟨h1, Real.log_le_log hr_pos hrb.2⟩
      have hinv_b : rx⁻¹ ≤ M' := by
        have := inv_anti₀ (inv_pos.mpr hM'_pos) hrb.1; rwa [inv_inv] at this
      have hc1 : |Real.log rx + 1 - rx⁻¹| ≤ Real.log M' + 1 + M' := by
        have h1a := abs_add_le (Real.log rx) 1
        rw [abs_one] at h1a
        have htri : |Real.log rx + 1 - rx⁻¹| ≤ |Real.log rx| + 1 + |rx⁻¹| :=
          (abs_sub _ _).trans (by linarith)
        rw [abs_of_nonneg (inv_nonneg.mpr hr_pos.le)] at htri
        linarith
      have hc2 : |-Real.log rx + 1 - rx| ≤ Real.log M' + 1 + M' := by
        have h1a := abs_add_le (-Real.log rx) 1
        rw [abs_neg, abs_one] at h1a
        have htri : |-Real.log rx + 1 - rx| ≤ |Real.log rx| + 1 + |rx| :=
          (abs_sub _ _).trans (by linarith)
        rw [abs_of_nonneg hr_pos.le] at htri
        linarith [hrb.2]
      have hd_le : |dissipLinearForm rx (aLim x) (bLim x)| ≤
          (Real.log M' + 1 + M') * (|aLim x| + |bLim x|) := by
        dsimp only [dissipLinearForm]
        calc |(Real.log rx + 1 - rx⁻¹) * aLim x + (-Real.log rx + 1 - rx) * bLim x|
            ≤ |(Real.log rx + 1 - rx⁻¹) * aLim x| + |(-Real.log rx + 1 - rx) * bLim x| :=
              abs_add_le _ _
          _ = |Real.log rx + 1 - rx⁻¹| * |aLim x| + |-Real.log rx + 1 - rx| * |bLim x| := by
              rw [abs_mul, abs_mul]
          _ ≤ (Real.log M' + 1 + M') * |aLim x| + (Real.log M' + 1 + M') * |bLim x| := by
              nlinarith [abs_nonneg (aLim x), abs_nonneg (bLim x)]
          _ = (Real.log M' + 1 + M') * (|aLim x| + |bLim x|) := by ring
      have hB_nn : 0 ≤ Real.log M' + 1 + M' := by linarith [Real.log_nonneg hM']
      calc wCut k x * |dissipLinearForm rx (aLim x) (bLim x)|
          ≤ (k : ℝ) * ((Real.log M' + 1 + M') * (|aLim x| + |bLim x|)) :=
            mul_le_mul (hwCut_le_K k x) hd_le (abs_nonneg _) (Nat.cast_nonneg k)
        _ = (k : ℝ) * (Real.log M' + 1 + M') * (|aLim x| + |bLim x|) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hFk_int (hF_nn k)]
    exact ENNReal.ofReal_le_ofReal (hKM_le k k)
  have hsup_lt_top : ∀ᵐ x ∂μ, (⨆ k : ℕ, ENNReal.ofReal (F k x)) < ∞ :=
    ae_lt_top (Measurable.iSup fun k ↦ (hF_meas k).ennreal_ofReal)
      (lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top).ne
  -- Deduce zero-product compatibility from finiteness of `⨆ k, F k x`
  have hcompat : ∀ᵐ x ∂μ, 0 < wLim x → (aLim x = 0 ↔ bLim x = 0) := by
    filter_upwards [haLim_nn, hbLim_nn, hsup_lt_top] with x hax hbx hfin hwpos
    constructor
    · intro ha0
      by_contra hbne
      have hb_pos' : 0 < bLim x := lt_of_le_of_ne hbx (Ne.symm hbne)
      have hgrow : ∀ M : ℝ, ∃ k : ℕ, M ≤ F k x := by
        intro M
        obtain ⟨N₁, hN₁⟩ :=
          (Metric.tendsto_atTop.mp (hwCut_tendsto x)) (wLim x / 2) (half_pos hwpos)
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          (max M 0 / (wLim x / 2 * bLim x)))
        let k := max N₁ N₂
        refine ⟨k, ?_⟩
        have hwk : wLim x / 2 ≤ wCut k x := by
          have h1 := hN₁ k (le_max_left _ _)
          rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
        have hlk : max M 0 / (wLim x / 2 * bLim x) ≤ Real.log ((k : ℝ) + 1) :=
          hN₂ k (le_max_right _ _)
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hFk : F k x = wCut k x *
            (Real.log ((k : ℝ) + 1) + 1 - ((k : ℝ) + 1)⁻¹) * bLim x := by
          dsimp only [F, dissipRatioClamp, dissipLinearForm]
          simp [ha0, not_le.mpr hb_pos']
          ring
        rw [hFk]
        have hpos_wb : 0 < wLim x / 2 * bLim x := by positivity
        have h1 : max M 0 ≤ (wLim x / 2 * bLim x) * Real.log ((k : ℝ) + 1) := by
          rwa [div_le_iff₀' hpos_wb] at hlk
        have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hstep1 : wLim x / 2 * Real.log ((k : ℝ) + 1) ≤
            wCut k x * (Real.log ((k : ℝ) + 1) + 1 - ((k : ℝ) + 1)⁻¹) :=
          mul_le_mul hwk (by linarith) hlog_nn (hwCut_nn k x)
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 hb_pos'.le
        linarith [le_max_left M 0]
      obtain ⟨k, hk⟩ := hgrow ((⨆ j : ℕ, ENNReal.ofReal (F j x)).toReal + 1)
      have hle := ENNReal.ofReal_le_ofReal hk |>.trans (le_iSup (fun j ↦ ENNReal.ofReal (F j x)) k)
      have hle2 := ENNReal.toReal_mono hfin.ne hle
      rw [ENNReal.toReal_ofReal (by positivity)] at hle2
      linarith
    · intro hb0
      by_contra hane
      have ha_pos' : 0 < aLim x := lt_of_le_of_ne hax (Ne.symm hane)
      have hgrow : ∀ M : ℝ, ∃ k : ℕ, M ≤ F k x := by
        intro M
        obtain ⟨N₁, hN₁⟩ :=
          (Metric.tendsto_atTop.mp (hwCut_tendsto x)) (wLim x / 2) (half_pos hwpos)
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          (max M 0 / (wLim x / 2 * aLim x)))
        let k := max N₁ N₂
        refine ⟨k, ?_⟩
        have hwk : wLim x / 2 ≤ wCut k x := by
          have h1 := hN₁ k (le_max_left _ _)
          rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
        have hlk : max M 0 / (wLim x / 2 * aLim x) ≤ Real.log ((k : ℝ) + 1) :=
          hN₂ k (le_max_right _ _)
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hFk : F k x = wCut k x *
            (Real.log ((k : ℝ) + 1) + 1 - ((k : ℝ) + 1)⁻¹) * aLim x := by
          dsimp only [F, dissipRatioClamp, dissipLinearForm]
          simp [hb0, not_le.mpr ha_pos']
          ring
        rw [hFk]
        have hpos_wa : 0 < wLim x / 2 * aLim x := by positivity
        have h1 : max M 0 ≤ (wLim x / 2 * aLim x) * Real.log ((k : ℝ) + 1) := by
          rwa [div_le_iff₀' hpos_wa] at hlk
        have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hstep1 : wLim x / 2 * Real.log ((k : ℝ) + 1) ≤
            wCut k x * (Real.log ((k : ℝ) + 1) + 1 - ((k : ℝ) + 1)⁻¹) :=
          mul_le_mul hwk (by linarith) hlog_nn (hwCut_nn k x)
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 ha_pos'.le
        linarith [le_max_left M 0]
      obtain ⟨k, hk⟩ := hgrow ((⨆ j : ℕ, ENNReal.ofReal (F j x)).toReal + 1)
      have hle := ENNReal.ofReal_le_ofReal hk |>.trans (le_iSup (fun j ↦ ENNReal.ofReal (F j x)) k)
      have hle2 := ENNReal.toReal_mono hfin.ne hle
      rw [ENNReal.toReal_ofReal (by positivity)] at hle2
      linarith
  -- Identify `⨆ k, ENNReal.ofReal (F k x)` with the limit dissipation integrand
  have hlim_ae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x)) =
        ⨆ k : ℕ, ENNReal.ofReal (F k x) := by
    filter_upwards [haLim_nn, hbLim_nn, hcompat, hF_mono] with x hax hbx hcomp hmx
    have htend : Tendsto (fun k : ℕ ↦ F k x) atTop
        (𝓝 (wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x))) := by
      rcases (hwLim_nn x).eq_or_lt with hw0 | hwpos
      · have hzero : ∀ k, wCut k x = 0 := fun k ↦
          le_antisymm ((min_le_left _ _).trans ((hw_le_lim k x).trans hw0.symm.le)) (hwCut_nn k x)
        simp only [F, hzero, zero_mul, ← hw0]
        exact tendsto_const_nhds
      · rcases hax.eq_or_lt with ha0 | hax_pos
        · have hb0 : bLim x = 0 := (hcomp hwpos).mp ha0.symm
          simp only [F, dissipRatioClamp, dissipLinearForm, ← ha0, hb0, le_rfl, ↓reduceIte,
            Real.log_one, inv_one, sub_self, mul_zero, add_zero, zero_div, Real.log_zero]
          exact tendsto_const_nhds
        · have hbx_pos : 0 < bLim x :=
            lt_of_le_of_ne hbx (fun h ↦ hax_pos.ne' ((hcomp hwpos).mpr h.symm))
          obtain ⟨N, hN⟩ := exists_nat_ge (max (aLim x / bLim x) (bLim x / aLim x))
          have hev : ∀ k ≥ N,
              dissipLinearForm (dissipRatioClamp ((k : ℝ) + 1) (aLim x) (bLim x))
                (aLim x) (bLim x) = (aLim x - bLim x) * Real.log (aLim x / bLim x) := by
            intro k hk
            let M' : ℝ := (k : ℝ) + 1
            have hM'_ge : max (aLim x / bLim x) (bLim x / aLim x) ≤ M' :=
              hN.trans (by linarith [Nat.cast_le (α := ℝ).mpr hk])
            have hr_eq : dissipRatioClamp M' (aLim x) (bLim x) = aLim x / bLim x := by
              have hle1 : aLim x / bLim x ≤ M' := (le_max_left _ _).trans hM'_ge
              have hle2 : M'⁻¹ ≤ aLim x / bLim x := by
                rw [inv_le_comm₀ (by positivity) (div_pos hax_pos hbx_pos), inv_div]
                exact (le_max_right _ _).trans hM'_ge
              simp [dissipRatioClamp, not_le.mpr hax_pos, not_le.mpr hbx_pos,
                min_eq_right hle1, max_eq_right hle2]
            rw [hr_eq]
            dsimp only [dissipLinearForm]
            field_simp [hax_pos.ne', hbx_pos.ne']; ring
          have h1 := (hwCut_tendsto x).mul_const ((aLim x - bLim x) * Real.log (aLim x / bLim x))
          simpa only [← mul_assoc] using h1.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ by
            dsimp only [F]; rw [hev k hk]⟩)
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique h1 (tendsto_atTop_iSup hmx)
  have hPhi_meas : Measurable (fun x ↦ wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x)) :=
    (hwLim_meas.mul (haLim_meas.sub hbLim_meas)).mul
      (Real.measurable_log.comp (haLim_meas.div hbLim_meas))
  have hPhi_nn : ∀ᵐ x ∂μ, 0 ≤ wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x) := by
    filter_upwards [haLim_nn, hbLim_nn, hcompat] with x hax hbx hcomp
    rcases (hwLim_nn x).eq_or_lt with hw0 | hwpos
    · rw [← hw0]; simp
    · rcases hax.eq_or_lt with ha0 | hax_pos
      · simp [← ha0]
      · have hbx_pos : 0 < bLim x :=
          lt_of_le_of_ne hbx (fun h ↦ hax_pos.ne' ((hcomp hwpos).mpr h.symm))
        rw [mul_assoc]
        refine mul_nonneg hwpos.le ?_
        rcases lt_trichotomy (aLim x) (bLim x) with hlt | heq | hgt
        · have := Real.log_neg (div_pos hax_pos hbx_pos) ((div_lt_one hbx_pos).mpr hlt); nlinarith
        · simp [heq]
        · have := Real.log_pos ((one_lt_div hbx_pos).mpr hgt); nlinarith
  have hPhi_lint : ∫⁻ x, ENNReal.ofReal (wLim x * (aLim x - bLim x) *
      Real.log (aLim x / bLim x)) ∂μ ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hlim_ae]; exact hsup_le
  have hPhi_int : Integrable (fun x ↦ wLim x * (aLim x - bLim x) *
      Real.log (aLim x / bLim x)) μ :=
    integrable_of_ofReal_lintegral_lt_top hPhi_meas.aestronglyMeasurable hPhi_nn
      (lt_of_le_of_lt hPhi_lint ENNReal.ofReal_lt_top)
  have hPhi_le : ∫ x, wLim x * (aLim x - bLim x) * Real.log (aLim x / bLim x) ∂μ ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPhi_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hPhi_int hPhi_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hPhi_nn), ENNReal.toReal_ofReal hC_nn] at h1
    exact h1
  exact ⟨hcompat, hPhi_int, hPhi_le⟩

end DissipationWeakLSC

end MeasureTheory
