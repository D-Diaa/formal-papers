module

public import TauCeti.Probability.Distributions.Gaussian.Poincare

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Poincaré Inequality for Linearly Growing Functions and Partition Functions

Extends `TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi` from bounded `C¹` functions
to `C¹` functions on `ι → ℝ` with bounded partial derivatives and at most linear growth
`|f x| ≤ A + C * ∑ i, |x i|`, via a `C¹` quadratic-linear saturation `sat R` and dominated
convergence as `R → ∞`.

Deduces a clean finite-dimensional variance bound for log-sum-exp partition functions of linear
Gaussian Hamiltonians `g ↦ log ∑ σ, exp (b σ + ∑ p, g p * c p σ)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology

namespace ProbabilityTheory

section Saturation

private noncomputable def satDeriv (R t : ℝ) : ℝ := max 0 (min 1 (R + 1 - |t|))

private noncomputable def sat (R y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, satDeriv R t

private lemma continuous_satDeriv (R : ℝ) : Continuous (satDeriv R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma satDeriv_nonneg (R t : ℝ) : 0 ≤ satDeriv R t :=
  le_max_left _ _

private lemma satDeriv_le_one (R t : ℝ) : satDeriv R t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_satDeriv_le_one (R t : ℝ) : |satDeriv R t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [satDeriv_nonneg R t], satDeriv_le_one R t⟩

private lemma satDeriv_eq_one {R t : ℝ} (ht : |t| ≤ R) : satDeriv R t = 1 := by
  simp only [satDeriv]
  have h1 : (1 : ℝ) ≤ R + 1 - |t| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma satDeriv_eq_zero {R t : ℝ} (ht : R + 1 ≤ |t|) : satDeriv R t = 0 := by
  simp only [satDeriv]
  have h1 : R + 1 - |t| ≤ 0 := by linarith
  have h2 : min 1 (R + 1 - |t|) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma hasDerivAt_sat (R y : ℝ) : HasDerivAt (sat R) (satDeriv R y) y :=
  (intervalIntegral.integral_hasDerivAt_right
    ((continuous_satDeriv R).intervalIntegrable 0 y)
    ((continuous_satDeriv R).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuous_satDeriv R).continuousAt)

private lemma contDiff_sat (R : ℝ) : ContDiff ℝ 1 (sat R) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun y ↦ (hasDerivAt_sat R y).differentiableAt,
     by simpa [funext fun y ↦ (hasDerivAt_sat R y).deriv] using continuous_satDeriv R⟩

private lemma sat_eq_self {R y : ℝ} (hy : |y| ≤ R) : sat R y = y := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) y, satDeriv R t = 1 := fun t ht ↦ by
    refine satDeriv_eq_one ?_
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h0, hty⟩ | ⟨hty, h0⟩
    · exact (abs_of_nonneg h0 ▸ hty).trans ((le_abs_self y).trans hy)
    · rw [abs_of_nonpos h0]
      linarith [neg_le_abs y]
  rw [sat, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

private lemma abs_sat_le_abs (R y : ℝ) : |sat R y| ≤ |y| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
    (C := 1) (f := satDeriv R) fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_satDeriv_le_one R t
  simpa [sat, Real.norm_eq_abs] using h

private lemma abs_sat_le_bound {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |sat R y| ≤ R + 1 := by
  by_cases hy_hi : R + 1 ≤ y
  · have hzero : ∫ t in (R + 1)..y, satDeriv R t = 0 := by
      rw [← intervalIntegral.integral_zero (a := R + 1) (b := y)]
      refine intervalIntegral.integral_congr fun t ht ↦ satDeriv_eq_zero ?_
      rw [Set.uIcc_of_le hy_hi] at ht
      exact ht.1.trans (le_abs_self t)
    have hsplit : sat R y = sat R (R + 1) + ∫ t in (R + 1)..y, satDeriv R t := by
      simpa [sat] using (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_satDeriv R).intervalIntegrable 0 (R + 1))
        ((continuous_satDeriv R).intervalIntegrable (R + 1) y)).symm
    rw [hsplit, hzero, add_zero]
    exact (abs_sat_le_abs R (R + 1)).trans (by rw [abs_of_nonneg (by linarith)])
  · by_cases hy_lo : y ≤ -(R + 1)
    · have hzero : ∫ t in -(R + 1)..y, satDeriv R t = 0 := by
        rw [← intervalIntegral.integral_zero (a := -(R + 1)) (b := y)]
        refine intervalIntegral.integral_congr fun t ht ↦ satDeriv_eq_zero ?_
        rw [Set.uIcc_of_ge hy_lo] at ht
        linarith [ht.2, neg_le_abs t]
      have hsplit : sat R y = sat R (-(R + 1)) + ∫ t in -(R + 1)..y, satDeriv R t := by
        simpa [sat] using (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_satDeriv R).intervalIntegrable 0 (-(R + 1)))
          ((continuous_satDeriv R).intervalIntegrable (-(R + 1)) y)).symm
      rw [hsplit, hzero, add_zero]
      exact (abs_sat_le_abs R (-(R + 1))).trans (by rw [abs_neg, abs_of_nonneg (by linarith)])
    · push Not at hy_hi hy_lo
      exact (abs_sat_le_abs R y).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

end Saturation

section GaussianPoincareLinearGrowth

private lemma memLp_two_abs_eval_pi {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun x : ι → ℝ ↦ |x i|) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
  have h2 : MemLp (fun y : ℝ ↦ |y|) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
  simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp

private lemma memLp_two_linear_sum {ι : Type*} [Fintype ι] (A C : ℝ) :
    MemLp (fun x : ι → ℝ ↦ A + C * ∑ i : ι, |x i|) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hconst : MemLp (fun _ : ι → ℝ ↦ A) 2 μ := memLp_const A
  have hsum_s : ∀ s : Finset ι, MemLp (fun x : ι → ℝ ↦ ∑ i ∈ s, |x i|) 2 μ := by
    classical
    intro s
    refine Finset.induction_on s (by simp)
      fun a s ha ih ↦ ?_
    convert (memLp_two_abs_eval_pi a).add ih using 1
    ext x
    simp [Finset.sum_insert ha]
  exact hconst.add ((hsum_s Finset.univ).const_mul C)

/-- **Extended Gaussian Poincaré inequality on `ι → ℝ`**: holds for any `C¹` function `f` with
bounded partial derivatives and linear growth `|f x| ≤ A + C * ∑ i, |x i|`. -/
theorem variance_le_sum_integral_fderiv_sq_pi_of_lip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A C B : ℝ} (hf : ContDiff ℝ 1 f)
    (hfg : ∀ x, |f x| ≤ A + C * ∑ i : ι, |x i|)
    (hdb : ∀ x i, |fderiv ℝ f x (Pi.single i 1)| ≤ B) :
    MemLp f 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      variance f (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
        ∑ i : ι, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hf_mem : MemLp f 2 μ :=
    (memLp_two_linear_sum A C).mono hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (hfg x).trans (le_abs_self _))
  refine ⟨hf_mem, ?_⟩
  let fR : ℕ → (ι → ℝ) → ℝ := fun R x ↦ sat (R : ℝ) (f x)
  have hfR_cd (R : ℕ) : ContDiff ℝ 1 (fR R) := (contDiff_sat (R : ℝ)).comp hf
  have hfR_bdd (R : ℕ) : ∀ x, |fR R x| ≤ (R : ℝ) + 1 :=
    fun x ↦ abs_sat_le_bound (Nat.cast_nonneg R) (f x)
  have hfR_deriv (R : ℕ) (x : ι → ℝ) (i : ι) :
      fderiv ℝ (fR R) x (Pi.single i 1) =
        satDeriv (R : ℝ) (f x) * fderiv ℝ f x (Pi.single i 1) := by
    have hs := (hasDerivAt_sat (R : ℝ) (f x)).hasFDerivAt
    have hf' := (hf.differentiable one_ne_zero x).hasFDerivAt
    have hc := hs.comp x hf'
    rw [show fR R = sat (R : ℝ) ∘ f from rfl, hc.fderiv]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
  have hfR_db (R : ℕ) : ∀ x i, |fderiv ℝ (fR R) x (Pi.single i 1)| ≤ max B 0 := fun x i ↦ by
    rw [hfR_deriv, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_satDeriv_le_one (R : ℝ) (f x))).trans
      ((hdb x i).trans (le_max_left B 0))
  have hpoinc (R : ℕ) :
      variance (fR R) μ ≤
        ∑ i : ι, ∫ x, fderiv ℝ (fR R) x (Pi.single i 1) ^ 2 ∂μ :=
    TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi
      (hfR_cd R) ⟨(R : ℝ) + 1, hfR_bdd R⟩ ⟨max B 0, hfR_db R⟩
  have hrhs (R : ℕ) :
      ∑ i : ι, ∫ x, fderiv ℝ (fR R) x (Pi.single i 1) ^ 2 ∂μ ≤
        ∑ i : ι, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2 ∂μ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hm1 : Continuous (fun x ↦ fderiv ℝ (fR R) x (Pi.single i 1) ^ 2) :=
      (((hfR_cd R).continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hint1 : Integrable (fun x ↦ fderiv ℝ (fR R) x (Pi.single i 1) ^ 2) μ :=
      Integrable.of_bound hm1.aestronglyMeasurable
        (max B 0 ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfR_db R x i) 2)
    have hm2 : Continuous (fun x ↦ fderiv ℝ f x (Pi.single i 1) ^ 2) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hint2 : Integrable (fun x ↦ fderiv ℝ f x (Pi.single i 1) ^ 2) μ :=
      Integrable.of_bound hm2.aestronglyMeasurable
        (max B 0 ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hdb x i).trans (le_max_left B 0)) 2)
    refine integral_mono hint1 hint2 fun x ↦ ?_
    rw [hfR_deriv R x i, mul_pow]
    have hs1 : satDeriv (R : ℝ) (f x) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_one₀ (abs_nonneg _) (abs_satDeriv_le_one (R : ℝ) (f x)))
    exact mul_le_of_le_one_left (sq_nonneg _) hs1
  have hvar_R (R : ℕ) :
      (∫ x, fR R x ^ 2 ∂μ) - (∫ x, fR R x ∂μ) ^ 2 ≤
        ∑ i : ι, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2 ∂μ := by
    have hmemR : MemLp (fR R) 2 μ :=
      MemLp.of_bound (hfR_cd R).continuous.aestronglyMeasurable ((R : ℝ) + 1)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfR_bdd R x)
    have hv := (hpoinc R).trans (hrhs R)
    rwa [variance_eq_sub hmemR] at hv
  have hdom1 : Integrable (fun x : ι → ℝ ↦ ‖A + C * ∑ i : ι, |x i|‖) μ :=
    ((memLp_two_linear_sum A C).integrable one_le_two).norm
  have hdom2 : Integrable (fun x : ι → ℝ ↦ (A + C * ∑ i : ι, |x i|) ^ 2) μ :=
    (memLp_two_linear_sum A C).integrable_sq
  have hlim_pt (x : ι → ℝ) : Tendsto (fun R : ℕ ↦ fR R x) atTop (𝓝 (f x)) := by
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge |f x|
    refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
    exact sat_eq_self (hR₀.trans (Nat.cast_le.mpr hR))
  have hlim1 : Tendsto (fun R : ℕ ↦ ∫ x, fR R x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖A + C * ∑ i : ι, |x i|‖)
      (fun R ↦ (hfR_cd R).continuous.aestronglyMeasurable) hdom1
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (abs_sat_le_abs (R : ℝ) (f x)).trans ((hfg x).trans (le_abs_self _)))
      (ae_of_all _ hlim_pt)
  have hlim2 : Tendsto (fun R : ℕ ↦ ∫ x, fR R x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (A + C * ∑ i : ι, |x i|) ^ 2)
      (fun R ↦ ((hfR_cd R).continuous.pow 2).aestronglyMeasurable) hdom2
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sat_le_abs (R : ℝ) (f x)).trans (hfg x)) 2)
      (ae_of_all _ fun x ↦ (hlim_pt x).pow 2)
  rw [variance_eq_sub hf_mem]
  exact le_of_tendsto_of_tendsto (hlim2.sub (hlim1.pow 2)) tendsto_const_nhds
    (Eventually.of_forall hvar_R)

end GaussianPoincareLinearGrowth

section LinearLogPartitionPoincare

/-- **Poincaré variance bound for linear-Gaussian log-partition functions**: if
`Φ g = Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ))`, then under `γ^{⊗ α}`,
`Var(Φ) ≤ ∑ p : α, ‖c p‖ ^ 2`. -/
theorem variance_logSumExp_linear_le {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] (b : S → ℝ) (c : α → S → ℝ) :
    variance (fun g : α → ℝ ↦ Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ)))
        (Measure.pi fun _ : α ↦ gaussianReal 0 1) ≤
      ∑ p : α, ‖c p‖ ^ 2 := by
  classical
  let μ : Measure (α → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Z : (α → ℝ) → ℝ := fun g ↦ ∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ)
  let Φ : (α → ℝ) → ℝ := fun g ↦ Real.log (Z g)
  have hZ_pos (g : α → ℝ) : 0 < Z g :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_cd : ContDiff ℝ 1 Z :=
    ContDiff.sum fun σ _ ↦ ContDiff.exp (contDiff_const.add
      (ContDiff.sum fun p _ ↦ (contDiff_pi.mp contDiff_id p).mul contDiff_const))
  have hΦ_cd : ContDiff ℝ 1 Φ := hZ_cd.log fun g ↦ (hZ_pos g).ne'
  let C₀ : ℝ := ∑ p : α, ‖c p‖
  have hC₀_ge (p : α) : ‖c p‖ ≤ C₀ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg (c q)) (Finset.mem_univ p)
  have hgrowth (g : α → ℝ) :
      |Φ g| ≤ Real.log (Fintype.card S : ℝ) + ‖b‖ + C₀ * ∑ p : α, |g p| := by
    have hE (σ : S) : |b σ + ∑ p : α, g p * c p σ| ≤ ‖b‖ + C₀ * ∑ p : α, |g p| := by
      have hb : |b σ| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b σ
      have hs : |∑ p : α, g p * c p σ| ≤ C₀ * ∑ p : α, |g p| := by
        calc |∑ p : α, g p * c p σ| ≤ ∑ p : α, |g p * c p σ| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : α, |g p| * |c p σ| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
          _ ≤ ∑ p : α, |g p| * C₀ := Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left
                (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c p) σ).trans (hC₀_ge p))
                (abs_nonneg _)
          _ = C₀ * ∑ p : α, |g p| := by rw [← Finset.sum_mul, mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + C₀ * ∑ p : α, |g p|
    obtain ⟨σ₀⟩ := ‹Nonempty S›
    have hlo : Real.exp (-M) ≤ Z g :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE σ₀))).trans
        (Finset.single_le_sum (f := fun σ : S ↦ Real.exp (b σ + ∑ p : α, g p * c p σ))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀))
    have hhi : Z g ≤ (Fintype.card S : ℝ) * Real.exp M := by
      calc Z g ≤ ∑ _σ : S, Real.exp M :=
            Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hE σ))
        _ = (Fintype.card S : ℝ) * Real.exp M := by simp
    have hlog_lo : -M ≤ Φ g := by
      have h1 := Real.log_le_log (Real.exp_pos (-M)) hlo
      rwa [Real.log_exp] at h1
    have hlog_hi : Φ g ≤ Real.log (Fintype.card S : ℝ) + M := by
      have h1 := Real.log_le_log (hZ_pos g) hhi
      rwa [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
        Real.log_exp] at h1
    have hcard_nn : 0 ≤ Real.log (Fintype.card S : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hderiv_eq (g : α → ℝ) (i : α) :
      fderiv ℝ Φ g (Pi.single i 1) =
        (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * c i σ) / Z g := by
    let v : α → ℝ := Pi.single i (1 : ℝ)
    let γ : ℝ → (α → ℝ) := fun t ↦ g + t • v
    have hγ0 : γ 0 = g := by simp [γ]
    have hγ : HasDerivAt γ v 0 := by
      change HasDerivAt (fun t : ℝ ↦ g + t • v) v 0
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have hL : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ g v) 0 := by
      have hdiff := (hΦ_cd.differentiable one_ne_zero g).hasFDerivAt
      rw [← hγ0] at hdiff
      simpa [hγ0] using hdiff.comp_hasDerivAt 0 hγ
    have hR : HasDerivAt (fun t : ℝ ↦ Real.log (Z (γ t)))
        ((∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * c i σ) / Z g) 0 := by
      have hZ_d : HasDerivAt (fun t : ℝ ↦ Z (γ t))
          (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * c i σ) 0 := by
        refine HasDerivAt.fun_sum fun σ _ ↦ ?_
        have hexp : HasDerivAt (fun t : ℝ ↦ b σ + ∑ p : α, γ t p * c p σ) (c i σ) 0 := by
          have hs : HasDerivAt (fun t : ℝ ↦ ∑ p : α, γ t p * c p σ) (∑ p : α, v p * c p σ) 0 :=
            HasDerivAt.fun_sum fun p _ ↦ by
              have hp : HasDerivAt (fun t : ℝ ↦ γ t p) (v p) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (g p)).congr_deriv
                  (by simp)
              exact hp.mul_const (c p σ)
          have hvsum : ∑ p : α, v p * c p σ = c i σ := by
            simp [v, Pi.single_apply]
          rw [hvsum] at hs
          exact hs.const_add (b σ)
        simpa [γ, hγ0] using hexp.exp
      simpa [hγ0] using hZ_d.log (hγ0.symm ▸ (hZ_pos g).ne')
    exact hL.unique hR
  have hderiv_bound (g : α → ℝ) (i : α) : |fderiv ℝ Φ g (Pi.single i 1)| ≤ ‖c i‖ := by
    rw [hderiv_eq, abs_div, abs_of_pos (hZ_pos g), div_le_iff₀ (hZ_pos g)]
    calc |∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * c i σ|
        ≤ ∑ σ : S, |Real.exp (b σ + ∑ p : α, g p * c p σ) * c i σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * |c i σ| :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∑ σ : S, Real.exp (b σ + ∑ p : α, g p * c p σ) * ‖c i‖ :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c i) σ) (Real.exp_pos _).le
      _ = ‖c i‖ * Z g := by rw [← Finset.sum_mul, mul_comm]
  have hpoinc := (variance_le_sum_integral_fderiv_sq_pi_of_lip (B := C₀)
    hΦ_cd hgrowth fun g i ↦ (hderiv_bound g i).trans (hC₀_ge i)).2
  refine hpoinc.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpt : ∀ g : α → ℝ, fderiv ℝ Φ g (Pi.single i 1) ^ 2 ≤ ‖c i‖ ^ 2 := fun g ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bound g i) 2
  have hm_sq : Continuous (fun g ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) :=
    ((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have hint : Integrable (fun g ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) μ :=
    Integrable.of_bound hm_sq.aestronglyMeasurable
      (‖c i‖ ^ 2) (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt g)
  exact (integral_mono hint (integrable_const _) hpt).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

end LinearLogPartitionPoincare

end ProbabilityTheory
