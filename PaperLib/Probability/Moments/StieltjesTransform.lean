module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Poisson Kernel Approximation and Stieltjes Transform Uniqueness

This module proves uniqueness for Borel probability measures on $\mathbb{R}$ from equality of
their Poisson-kernel integrals and Stieltjes transforms on $\mathbb{C} \setminus \mathbb{R}$:

1. **Poisson kernel uniqueness**: `ProbabilityTheory.eq_of_forall_integral_poissonKernel_eq` shows
   that if two Borel probability measures $\mu$ and $\nu$ on $\mathbb{R}$ agree against all
   Poisson kernels $x \mapsto \varepsilon / ((x - t)^2 + \varepsilon^2)$ ($t \in \mathbb{R}$,
   $\varepsilon > 0$), then $\mu = \nu$, via compactly supported tent cutoffs, Fubini's theorem,
   and dominated convergence.
2. **Stieltjes transform uniqueness**: `ProbabilityTheory.eq_of_forall_integral_div_sub_eq` deduces
   $\mu = \nu$ whenever $\int_{\mathbb{R}} (x - z)^{-1}\,d\mu(x) =
   \int_{\mathbb{R}} (x - z)^{-1}\,d\nu(x)$ for all $z \in \mathbb{C} \setminus \mathbb{R}$.

## Main declarations

- `ProbabilityTheory.eq_of_forall_integral_poissonKernel_eq`.
- `ProbabilityTheory.eq_of_forall_integral_div_sub_eq`.
-/

public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

private noncomputable def realCutoffTent (R t : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |t|))

private lemma continuous_realCutoffTent (R : ℝ) : Continuous (realCutoffTent R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma realCutoffTent_nonneg (R t : ℝ) : 0 ≤ realCutoffTent R t :=
  le_max_left 0 _

private lemma realCutoffTent_le_one (R t : ℝ) : realCutoffTent R t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma realCutoffTent_eq_one_of_abs_le {R t : ℝ} (ht : |t| ≤ R) :
    realCutoffTent R t = 1 := by
  dsimp only [realCutoffTent]
  have h1 : 1 ≤ R + 1 - |t| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma realCutoffTent_eq_zero_of_le_abs {R t : ℝ} (ht : R + 1 ≤ |t|) :
    realCutoffTent R t = 0 := by
  dsimp only [realCutoffTent]
  have h0 : R + 1 - |t| ≤ 0 := by linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma integrable_inv_sub_complex {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) - z)) ρ := by
  have hcont : Continuous fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) - z) := by
    refine continuous_const.div (Complex.continuous_ofReal.sub continuous_const) fun x hxz ↦ ?_
    have him := congrArg Complex.im hxz
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
    exact hz him
  refine (integrable_const |z.im|⁻¹).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [one_div, norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have him : |z.im| = |((x : ℂ) - z).im| := by simp
  rw [him]
  exact Complex.abs_im_le_norm _

private lemma integral_poissonConv_eq_subst {ψ : ℝ → ℝ} (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, ψ t * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂volume =
      ∫ u : ℝ, ψ (x + ε * u) * (1 + u ^ 2)⁻¹ ∂volume := by
  let F : ℝ → ℝ := fun t ↦ ψ t * (ε / ((x - t) ^ 2 + ε ^ 2))
  have hshift : ∫ t : ℝ, F t ∂volume = ∫ v : ℝ, F (x + v) ∂volume :=
    (integral_add_left_eq_self F x).symm
  have hscale : ∫ u : ℝ, F (x + ε * u) ∂volume = |ε⁻¹| • ∫ v : ℝ, F (x + v) ∂volume :=
    Measure.integral_comp_mul_left (fun v ↦ F (x + v)) ε
  rw [abs_inv, abs_of_pos hε, smul_eq_mul] at hscale
  have hmul : ∫ v : ℝ, F (x + v) ∂volume = ε * ∫ u : ℝ, F (x + ε * u) ∂volume := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [hshift, hmul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [F]
  have hsub : x - (x + ε * u) = -(ε * u) := by ring
  rw [hsub, neg_sq]
  have heps : ε ≠ 0 := hε.ne'
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [heps, hu]
  ring

private lemma integral_poissonConv_tendsto {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    {C : ℝ} (hψb : ∀ t : ℝ, |ψ t| ≤ C) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ t : ℝ, ψ t * ((1 / ((n : ℝ) + 1)) /
          ((x - t) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume)
      atTop (𝓝 (Real.pi * ψ x)) := by
  have heps : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have heq : (fun n : ℕ ↦
      ∫ t : ℝ, ψ t * ((1 / ((n : ℝ) + 1)) /
        ((x - t) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume) =
      fun n : ℕ ↦ ∫ u : ℝ, ψ (x + (1 / ((n : ℝ) + 1)) * u) * (1 + u ^ 2)⁻¹ ∂volume := by
    ext n
    exact integral_poissonConv_eq_subst x (heps n)
  rw [heq]
  have hdom : Integrable (fun u : ℝ ↦ C * (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C
  have hlim : ∫ u : ℝ, ψ x * (1 + u ^ 2)⁻¹ ∂volume = Real.pi * ψ x := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ C * (1 + u ^ 2)⁻¹)
    (fun n ↦ ((hψc.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      ((continuous_const.add (continuous_pow 2)).inv₀
        fun u ↦ (by positivity : 0 < 1 + u ^ 2).ne')).aestronglyMeasurable)
    hdom (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 + u ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hψb _) (by positivity)
  · have harg : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) * u) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const u)
    exact ((hψc.tendsto x).comp harg).mul_const (1 + u ^ 2)⁻¹

private lemma integrable_poissonProd (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) {C R : ℝ} (hψb : ∀ t : ℝ, |ψ t| ≤ C)
    (hψsupp : ∀ t : ℝ, R + 1 ≤ |t| → ψ t = 0) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * (ε / ((p.2 - p.1) ^ 2 + ε ^ 2)))
      ((volume : Measure ℝ).prod ρ) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hψb 0)
  let dom1 : ℝ → ℝ := (Icc (-(R + 1)) (R + 1)).indicator fun _ ↦ C * ε⁻¹
  have hdom1 : Integrable dom1 volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := C * ε⁻¹) (μ := volume) (s := Icc (-(R + 1)) (R + 1))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ dom1 p.1 * (1 : ℝ)) ((volume : Measure ℝ).prod ρ) :=
    hdom1.mul_prod (integrable_const (1 : ℝ))
  refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · exact ((hψc.comp continuous_fst).mul (continuous_const.div
      (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
      fun q ↦ (by positivity : 0 < (q.2 - q.1) ^ 2 + ε ^ 2).ne')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε / ((p.2 - p.1) ^ 2 + ε ^ 2)),
      mul_one]
    by_cases hp : p.1 ∈ Icc (-(R + 1)) (R + 1)
    · dsimp only [dom1]
      rw [indicator_of_mem hp]
      have hker : ε / ((p.2 - p.1) ^ 2 + ε ^ 2) ≤ ε⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) hε]
        nlinarith [sq_nonneg (p.2 - p.1)]
      exact mul_le_mul (hψb p.1) hker (by positivity) hC
    · have hlt : R + 1 ≤ |p.1| := by
        by_cases hR : R + 1 ≤ 0
        · exact hR.trans (abs_nonneg _)
        · rw [mem_Icc, not_and_or, not_le, not_le] at hp
          rcases hp with hp | hp
          · rw [abs_of_neg (by linarith)]; linarith
          · exact le_trans hp.le (le_abs_self _)
      rw [hψsupp p.1 hlt, abs_zero, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg hC (inv_nonneg.mpr hε.le)) _

private lemma integral_cutoff_eq_of_poisson {μ ν : ProbabilityMeasure ℝ}
    (h : ∀ (t : ℝ) {ε : ℝ}, 0 < ε →
      ∫ x : ℝ, ε / ((x - t) ^ 2 + ε ^ 2) ∂(μ : Measure ℝ) =
        ∫ x : ℝ, ε / ((x - t) ^ 2 + ε ^ 2) ∂(ν : Measure ℝ))
    (φ : BoundedContinuousFunction ℝ ℝ) (R : ℝ) :
    ∫ x : ℝ, realCutoffTent R x * φ x ∂(μ : Measure ℝ) =
      ∫ x : ℝ, realCutoffTent R x * φ x ∂(ν : Measure ℝ) := by
  let ψ : ℝ → ℝ := fun t ↦ realCutoffTent R t * φ t
  let C : ℝ := ‖φ‖
  have hψc : Continuous ψ := (continuous_realCutoffTent R).mul φ.continuous
  have hψb : ∀ t : ℝ, |ψ t| ≤ C := fun t ↦ by
    dsimp only [ψ, C]
    rw [abs_mul, abs_of_nonneg (realCutoffTent_nonneg R t)]
    calc realCutoffTent R t * |φ t|
      _ ≤ 1 * ‖φ‖ := mul_le_mul (realCutoffTent_le_one R t) (φ.norm_coe_le_norm t)
          (abs_nonneg _) zero_le_one
      _ = ‖φ‖ := one_mul _
  have hψsupp : ∀ t : ℝ, R + 1 ≤ |t| → ψ t = 0 := fun t ht ↦ by
    dsimp only [ψ]
    rw [realCutoffTent_eq_zero_of_le_abs ht, zero_mul]
  have hstep : ∀ n : ℕ,
      ∫ x : ℝ, (∫ t : ℝ, ψ t * ((1 / ((n : ℝ) + 1)) /
          ((x - t) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume) ∂(μ : Measure ℝ) =
        ∫ x : ℝ, (∫ t : ℝ, ψ t * ((1 / ((n : ℝ) + 1)) /
          ((x - t) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume) ∂(ν : Measure ℝ) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hintμ := integrable_poissonProd (μ : Measure ℝ) hψc hψb hψsupp hε
    have hintν := integrable_poissonProd (ν : Measure ℝ) hψc hψb hψsupp hε
    have hswapμ :
        ∫ x : ℝ, (∫ t : ℝ, ψ t * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂volume) ∂(μ : Measure ℝ) =
          ∫ t : ℝ, (∫ x : ℝ, ψ t * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂(μ : Measure ℝ)) ∂volume :=
      (integral_integral_swap (f := fun t x ↦ ψ t * (ε / ((x - t) ^ 2 + ε ^ 2))) hintμ).symm
    have hswapν :
        ∫ x : ℝ, (∫ t : ℝ, ψ t * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂volume) ∂(ν : Measure ℝ) =
          ∫ t : ℝ, (∫ x : ℝ, ψ t * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂(ν : Measure ℝ)) ∂volume :=
      (integral_integral_swap (f := fun t x ↦ ψ t * (ε / ((x - t) ^ 2 + ε ^ 2))) hintν).symm
    dsimp only [ε] at hswapμ hswapν
    rw [hswapμ, hswapν]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp_rw [integral_const_mul]
    rw [h t hε]
  have hlim_fn : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, (∫ t : ℝ, ψ t * ((1 / ((n : ℝ) + 1)) /
          ((x - t) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume) ∂ρ)
        atTop (𝓝 (∫ x : ℝ, Real.pi * ψ x ∂ρ)) := fun ρ _ ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * Real.pi) ?_
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ integral_poissonConv_tendsto hψc hψb x)
    · intro n
      have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hint := integrable_poissonProd ρ hψc hψb hψsupp hε
      exact hint.swap.aestronglyMeasurable.integral_prod_right'
    · have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [integral_poissonConv_eq_subst x hε, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ fun u ↦ ?_)).trans_eq ?_
      · dsimp only
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + u ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (hψb _) (by positivity)
      · rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hpi : ∫ x : ℝ, Real.pi * ψ x ∂(μ : Measure ℝ) =
      ∫ x : ℝ, Real.pi * ψ x ∂(ν : Measure ℝ) :=
    tendsto_nhds_unique (hlim_fn (μ : Measure ℝ))
      (Tendsto.congr (fun n ↦ (hstep n).symm) (hlim_fn (ν : Measure ℝ)))
  rw [integral_const_mul, integral_const_mul] at hpi
  exact mul_left_cancel₀ Real.pi_ne_zero hpi

/-- **Poisson kernel uniqueness on $\mathbb{R}$**: if two Borel probability measures $\mu$ and
$\nu$ on $\mathbb{R}$ agree against every Cauchy–Poisson kernel
$x \mapsto \varepsilon / ((x - t)^2 + \varepsilon^2)$ ($t \in \mathbb{R}$, $\varepsilon > 0$),
then $\mu = \nu$. -/
theorem eq_of_forall_integral_poissonKernel_eq {μ ν : ProbabilityMeasure ℝ}
    (h : ∀ (t : ℝ) {ε : ℝ}, 0 < ε →
      ∫ x : ℝ, ε / ((x - t) ^ 2 + ε ^ 2) ∂(μ : Measure ℝ) =
        ∫ x : ℝ, ε / ((x - t) ^ 2 + ε ^ 2) ∂(ν : Measure ℝ)) :
    μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, realCutoffTent ((n : ℝ) + 1) x * φ x ∂ρ)
        atTop (𝓝 (∫ x : ℝ, φ x ∂ρ)) := fun ρ _ ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun n ↦ ((continuous_realCutoffTent _).mul φ.continuous).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (realCutoffTent_nonneg _ _)]
      calc realCutoffTent ((n : ℝ) + 1) x * |φ x|
        _ ≤ 1 * ‖φ‖ := mul_le_mul (realCutoffTent_le_one _ _) (φ.norm_coe_le_norm x)
            (abs_nonneg _) zero_le_one
        _ = ‖φ‖ := one_mul _
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hx : |x| ≤ (n : ℝ) + 1 := by
        have hN' : |x| < (N : ℝ) := hN
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      dsimp only
      rw [realCutoffTent_eq_one_of_abs_le hx, one_mul]
  exact tendsto_nhds_unique (hlim (μ : Measure ℝ))
    ((hlim (ν : Measure ℝ)).congr fun n ↦ (integral_cutoff_eq_of_poisson h φ ((n : ℝ) + 1)).symm)

/-- **Stieltjes transform uniqueness on $\mathbb{R}$**: if two Borel probability measures $\mu$ and
$\nu$ on $\mathbb{R}$ have identical Stieltjes transforms
$\int (x - z)^{-1}\,d\mu(x) = \int (x - z)^{-1}\,d\nu(x)$ for every $z \in \mathbb{C} \setminus
\mathbb{R}$, then $\mu = \nu$. -/
theorem eq_of_forall_integral_div_sub_eq {μ ν : ProbabilityMeasure ℝ}
    (h : ∀ z : ℂ, z.im ≠ 0 →
      ∫ x : ℝ, (1 : ℂ) / ((x : ℂ) - z) ∂(μ : Measure ℝ) =
        ∫ x : ℝ, (1 : ℂ) / ((x : ℂ) - z) ∂(ν : Measure ℝ)) :
    μ = ν := by
  refine eq_of_forall_integral_poissonKernel_eq fun t ε hε ↦ ?_
  let z : ℂ := (t : ℂ) + (ε : ℂ) * Complex.I
  let zbar : ℂ := (t : ℂ) - (ε : ℂ) * Complex.I
  have hz_im : z.im ≠ 0 := by simp [z, hε.ne']
  have hzb_im : zbar.im ≠ 0 := by simp [zbar, hε.ne']
  have hid : ∀ x : ℝ, ((2 * Complex.I)⁻¹ *
      ((1 : ℂ) / ((x : ℂ) - z) - (1 : ℂ) / ((x : ℂ) - zbar))) =
      ((ε / ((x - t) ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun x ↦ by
    have hnz1 : (x : ℂ) - z ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      dsimp only [z] at him
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        zero_sub, Complex.zero_im, neg_eq_zero] at him
      exact hε.ne' him
    have hnz2 : (x : ℂ) - zbar ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      dsimp only [zbar] at him
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, Complex.zero_im,
        neg_neg] at him
      exact hε.ne' him
    have hden : ((x - t) ^ 2 + ε ^ 2 : ℝ) ≠ 0 := by positivity
    have hmul : ((x : ℂ) - z) * ((x : ℂ) - zbar) = (((x - t) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      dsimp only [z, zbar]
      push_cast
      linear_combination -((ε : ℂ) ^ 2) * Complex.I_sq
    have hdiff : z - zbar = 2 * Complex.I * (ε : ℂ) := by
      dsimp only [z, zbar]
      ring
    rw [one_div, one_div, inv_sub_inv hnz1 hnz2, hmul,
      show (x : ℂ) - zbar - ((x : ℂ) - z) = z - zbar by ring, hdiff]
    push_cast
    field_simp [Complex.I_ne_zero, hden]
  have hcomplex : ∀ ρ : Measure ℝ, [IsFiniteMeasure ρ] →
      ∫ x : ℝ, (2 * Complex.I)⁻¹ *
          ((1 : ℂ) / ((x : ℂ) - z) - (1 : ℂ) / ((x : ℂ) - zbar)) ∂ρ =
        (((∫ x : ℝ, ε / ((x - t) ^ 2 + ε ^ 2) ∂ρ : ℝ) : ℂ)) := fun ρ _ ↦ by
    simp_rw [hid]
    exact integral_ofReal
  have hEq : ∫ x : ℝ, (2 * Complex.I)⁻¹ *
        ((1 : ℂ) / ((x : ℂ) - z) - (1 : ℂ) / ((x : ℂ) - zbar)) ∂(μ : Measure ℝ) =
      ∫ x : ℝ, (2 * Complex.I)⁻¹ *
        ((1 : ℂ) / ((x : ℂ) - z) - (1 : ℂ) / ((x : ℂ) - zbar)) ∂(ν : Measure ℝ) := by
    rw [integral_const_mul, integral_const_mul,
      integral_sub (integrable_inv_sub_complex hz_im) (integrable_inv_sub_complex hzb_im),
      integral_sub (integrable_inv_sub_complex hz_im) (integrable_inv_sub_complex hzb_im),
      h z hz_im, h zbar hzb_im]
  rw [hcomplex (μ : Measure ℝ), hcomplex (ν : Measure ℝ)] at hEq
  exact Complex.ofReal_inj.mp hEq

end ProbabilityTheory
