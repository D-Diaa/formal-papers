module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Csiszár's General $f$-Divergence, Perspective Integrals, and Kernel Decomposition

This module extends `PaperLib.InformationTheory.FDivergence.Basic` to Csiszár's general
measure-theoretic $f$-divergence on arbitrary pairs of measures without assuming absolute
continuity $\mu \ll \nu$. When the shifted generator $t \mapsto f(t) - a(t - 1)$ has a finite
recession slope $f'(\infty) < \infty$ (as for reverse Kullback–Leibler divergence $f(t) = -\log t$,
total variation $f(t) = \lvert t - 1\rvert / 2$, and squared Hellinger distance
$f(t) = (\sqrt{t} - 1)^2$), Csiszár's $f$-divergence weights the singular mass
$\mu_{\mathrm{s}}(\Omega)$ by the recession slope rather than defaulting to $+\infty$.

## Main declarations

* `InformationTheory.fDivSubgrad_eq_of_hasDerivAt`: identifies `fDivSubgrad f` with the derivative
  at $1$ whenever a convex generator $f$ is differentiable at $1$.
* `InformationTheory.fDivRecession`, `InformationTheory.fDivRecession_eq_iSup_rat`: canonical
  shifted recession slope at $+\infty$ and its countable rational right-slope envelope.
* `InformationTheory.csiszarPerspective`, `InformationTheory.measurable_csiszarPerspective`,
  `InformationTheory.csiszarPerspective_smul`,
  `InformationTheory.csiszarPerspective_eq_iSup_affine`: nonnegative homogeneous perspective
  integrand on $\mathbb{R}^2$, measurability, positive homogeneity, and countable affine supremum
  representation.
* `InformationTheory.csiszarFDiv`, `InformationTheory.csiszarFDiv_of_ac`,
  `InformationTheory.csiszarFDiv_eq_lintegral_of_ac`,
  `InformationTheory.csiszarFDiv_eq_lintegral_add`: Csiszár's general $f$-divergence via Lebesgue
  decomposition and its invariance with respect to any dominating $\sigma$-finite measure $\xi$
  (in particular $\xi = \mu + \nu$).
* `InformationTheory.csiszarFDiv_mul_log`, `InformationTheory.csiszarFDiv_neg_log`,
  `InformationTheory.csiszarFDiv_abs_sub_one_div_two`,
  `InformationTheory.csiszarFDiv_sqrt_sub_one_sq`, `InformationTheory.csiszarFDiv_sub_one_sq`:
  unconditional bridges (without $\mu \ll \nu$) to forward and reverse `klDiv`, `etvDist`,
  `hellingerSq`, and `chiSqDiv`.
* `InformationTheory.csiszarFDiv_trim_le`, `InformationTheory.csiszarFDiv_map_le`,
  `InformationTheory.csiszarFDiv_compProd_left`, `InformationTheory.csiszarFDiv_prod_right`,
  `InformationTheory.csiszarFDiv_comp_right_le`,
  `InformationTheory.csiszarFDiv_eq_of_mutual_kernel`:
  unconditional data-processing inequalities, Markov dilation invariance, and Blackwell invariance.
* `InformationTheory.measurable_csiszarFDiv_kernel`,
  `InformationTheory.csiszarFDiv_compProd_right`,
  `InformationTheory.csiszarFDiv_compProd_const_right`: measurability of fiberwise Csiszár
  $f$-divergences and conditional / prior-mixture decomposition for composition-product measures.
* `InformationTheory.csiszarFDiv_neg_log_bernoulli_half_one`,
  `InformationTheory.exists_bool_not_ac_csiszarFDiv_pos_lt_top`: non-absolutely-continuous
  Bernoulli witnesses on `Bool` where `fDiv` is `⊤` while `csiszarFDiv` is finite and positive.

## Source correspondence

* I. Csiszár, *Information-type measures of difference of probability distributions and indirect
  observations*, Studia Sci. Math. Hungar. 2 (1967), 299–318.
* F. Liese and I. Vajda, *On divergences and informations in statistics and information theory*,
  IEEE Trans. Inform. Theory 52 (2006), 4394–4412.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Chapter 7.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Subgradient identification and shifted recession slope -/

section Recession

private lemma convexOn_sub_subgrad_aux {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - a * (t - 1)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv
  simp only [smul_eq_mul] at hfx ⊢
  have hlin : a * (u * x + v * y - 1) = u * (a * (x - 1)) + v * (a * (y - 1)) := by
    linear_combination a * huv
  linarith

private lemma rightSlope_support_aux {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x - a * (x - 1) + fDivRightSlope f a x * (y - x) ≤ f y - a * (y - 1) := by
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad_aux hf a
  have hx_int : x ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hx
  rw [fDivRightSlope_def]
  change g x + derivWithin g (Set.Ioi x) x * (y - x) ≤ g y
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle : (g x - g y) / (x - y) ≤ derivWithin g (Set.Ioi x) x := by
      simpa [slope_def_field] using (hg_cvx.slope_le_leftDeriv_of_mem_interior hy hx_int hlt).trans
        (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hx_int)
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior hx_int hy hgt
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

/-- When `f` is convex on `(0, ∞)` and has derivative `a` at `1`, its canonical left-derivative
subgradient `fDivSubgrad f` equals `a`. -/
theorem fDivSubgrad_eq_of_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {a : ℝ} (hd : HasDerivAt f a 1) : fDivSubgrad f = a := by
  rw [fDivSubgrad_def]
  have hsl_eq : ∀ t : ℝ, (f 1 - f t) / (1 - t) = slope f 1 t := fun t ↦ by
    rw [slope_def_field, show f t - f 1 = -(f 1 - f t) by ring,
      show t - 1 = -(1 - t) by ring, neg_div_neg_eq]
  have htend : Tendsto (fun t ↦ (f 1 - f t) / (1 - t)) (𝓝[<] 1) (𝓝 a) := by
    simp_rw [hsl_eq]
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
    rw [hsl_eq t, hsl_eq u, slope_def_field, slope_def_field]
    exact hf.secant_mono zero_lt_one ht.1 (ht.1.trans hu.1) ht.2.ne hu.2.ne hu.1.le
  · intro b hb
    obtain ⟨u, hu_gt, hu_mem⟩ :=
      ((htend.eventually (Ioi_mem_nhds hb)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact ⟨_, ⟨u, hu_mem, rfl⟩, hu_gt⟩

/-- Canonical shifted recession slope of a generator `f` at `+∞`, defined in `ℝ≥0∞` as the
supremum over `t > 1` of `ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1))`. -/
noncomputable def fDivRecession (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1))

/-- Definitional unfolding of `fDivRecession`. -/
theorem fDivRecession_def (f : ℝ → ℝ) :
    fDivRecession f =
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1)) := by rfl

/-- **Countable rational right-slope formula for the recession slope**: for any `f` convex on
`(0, ∞)` with `f 1 = 0`, `fDivRecession f` equals the supremum over positive rationals `q > 0` of
`ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q))`. -/
theorem fDivRecession_eq_iSup_rat {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    fDivRecession f = ⨆ q : {q : ℚ // (0 : ℝ) < q},
      ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q)) := by
  set a := fDivSubgrad f
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad_aux hf a
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ s > 0, 0 ≤ g s := fun s hs ↦ sub_nonneg.mpr (fDivSubgrad_spec hf hf1 hs)
  apply le_antisymm
  · rw [fDivRecession_def]
    refine iSup_le fun t ↦ ?_
    have ht1 : (1 : ℝ) < t := t.2
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    obtain ⟨q, htq⟩ := exists_rat_gt (t : ℝ)
    have hq0 : (0 : ℝ) < q := ht0.trans htq
    have ht_int : (t : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using ht0
    have hq_int : (q : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hq0
    have hsl : g t / ((t : ℝ) - 1) ≤ fDivRightSlope f a q := by
      have h1 : slope g 1 t ≤ derivWithin g (Set.Iio (t : ℝ)) t :=
        hg_cvx.slope_le_leftDeriv_of_mem_interior zero_lt_one ht_int ht1
      have h2 : derivWithin g (Set.Iio (t : ℝ)) t ≤ derivWithin g (Set.Ioi (t : ℝ)) t :=
        hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior ht_int
      have h3 : derivWithin g (Set.Ioi (t : ℝ)) t ≤ derivWithin g (Set.Ioi (q : ℝ)) q :=
        hg_cvx.monotoneOn_rightDeriv ht_int hq_int htq.le
      rw [slope_def_field, hg1, sub_zero] at h1
      rw [fDivRightSlope_def]
      exact (h1.trans h2).trans h3
    exact le_iSup_of_le ⟨q, hq0⟩
      (ENNReal.ofReal_le_ofReal (hsl.trans (le_max_right 0 _)))
  · refine iSup_le fun q ↦ ?_
    set b := fDivRightSlope f a q
    rcases le_or_gt b 0 with hb0 | hb_pos
    · rw [max_eq_left hb0, ENNReal.ofReal_zero]
      exact bot_le
    · rw [max_eq_right hb_pos.le]
      have htend : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (b * (((n : ℝ) + 2 - q) / ((n : ℝ) + 1))))
          atTop (𝓝 (ENNReal.ofReal b)) := by
        have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2 - q) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ ↦ ((n : ℝ) + 2 - q) / ((n : ℝ) + 1)) =
              fun n : ℕ ↦ 1 + (1 - (q : ℝ)) / ((n : ℝ) + 1) := by
            ext n
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn]; ring
          rw [heq]
          have hdiv0 : Tendsto (fun n : ℕ ↦ (1 - (q : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := 1 - (q : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
        have hmul : Tendsto (fun n : ℕ ↦ b * (((n : ℝ) + 2 - q) / ((n : ℝ) + 1)))
            atTop (𝓝 b) := by
          simpa using (tendsto_const_nhds (x := b)).mul hrat
        exact (ENNReal.continuous_ofReal.tendsto b).comp hmul
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
      let tn : ℝ := (n : ℝ) + 2
      have htn1 : 1 < tn := by dsimp [tn]; linarith
      have htn0 : 0 < tn := zero_lt_one.trans htn1
      have hsup := rightSlope_support_aux hf a q.2 htn0
      have hgq : 0 ≤ g q := hg_nn q q.2
      have hnum : b * (tn - q) ≤ g tn := by dsimp [g, b] at hsup ⊢; linarith
      have hdiv : b * ((tn - q) / (tn - 1)) ≤ g tn / (tn - 1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum (sub_pos.mpr htn1).le
      rw [show (n : ℝ) + 1 = tn - 1 by dsimp [tn]; ring]
      rw [fDivRecession_def]
      exact le_iSup_of_le ⟨tn, htn1⟩ (ENNReal.ofReal_le_ofReal hdiv)

end Recession

/-! ### Perspective integrand and countable affine envelope -/

section Perspective

/-- Homogeneous perspective integrand `csiszarPerspective f u v` in `ℝ≥0∞`: equal to
`ENNReal.ofReal v * fDivIntegrand f (u / v)` when `v > 0`, and to
`ENNReal.ofReal u * fDivRecession f` when `v ≤ 0`. -/
noncomputable def csiszarPerspective (f : ℝ → ℝ) (u v : ℝ) : ℝ≥0∞ :=
  if 0 < v then ENNReal.ofReal v * fDivIntegrand f (u / v)
  else ENNReal.ofReal u * fDivRecession f

/-- Definitional unfolding of `csiszarPerspective`. -/
theorem csiszarPerspective_def (f : ℝ → ℝ) (u v : ℝ) :
    csiszarPerspective f u v =
      if 0 < v then ENNReal.ofReal v * fDivIntegrand f (u / v)
      else ENNReal.ofReal u * fDivRecession f := by rfl

/-- Evaluation of `csiszarPerspective` when `v > 0`. -/
theorem csiszarPerspective_of_pos (f : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    csiszarPerspective f u v = ENNReal.ofReal v * fDivIntegrand f (u / v) := by
  rw [csiszarPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Evaluation of `csiszarPerspective` when `v ≤ 0`. -/
theorem csiszarPerspective_of_nonpos (f : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : v ≤ 0) :
    csiszarPerspective f u v = ENNReal.ofReal u * fDivRecession f := by
  rw [csiszarPerspective_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)]

@[simp, grind =]
theorem csiszarPerspective_zero_zero (f : ℝ → ℝ) : csiszarPerspective f 0 0 = 0 := by
  rw [csiszarPerspective_of_nonpos f 0 le_rfl, ENNReal.ofReal_zero, zero_mul]

/-- Diagonal vanishing of `csiszarPerspective` when `f 1 = 0` and `0 ≤ u`. -/
@[simp, grind =]
theorem csiszarPerspective_same {f : ℝ → ℝ} (hf1 : f 1 = 0) {u : ℝ} (hu : 0 ≤ u) :
    csiszarPerspective f u u = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact csiszarPerspective_zero_zero f
  · rw [csiszarPerspective_of_pos f u hpos, div_self hpos.ne', fDivIntegrand_one hf1, mul_zero]

/-- **Positive 1-homogeneity of the perspective integrand**: for every `r ≥ 0`,
`csiszarPerspective f (r * u) (r * v) = ENNReal.ofReal r * csiszarPerspective f u v`. -/
theorem csiszarPerspective_smul (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
    csiszarPerspective f (r * u) (r * v) = ENNReal.ofReal r * csiszarPerspective f u v := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rcases lt_or_ge 0 v with hv_pos | hv_np
    · rw [csiszarPerspective_of_pos f _ (mul_pos hr_pos hv_pos),
        csiszarPerspective_of_pos f u hv_pos, mul_div_mul_left u v hr_pos.ne',
        ENNReal.ofReal_mul hr, mul_assoc]
    · rw [csiszarPerspective_of_nonpos f _ (mul_nonpos_of_nonneg_of_nonpos hr hv_np),
        csiszarPerspective_of_nonpos f u hv_np, ENNReal.ofReal_mul hr, mul_assoc]

/-- Joint Borel measurability of `csiszarPerspective f` on `ℝ × ℝ` for `f` convex on `(0, ∞)`. -/
@[fun_prop]
theorem measurable_csiszarPerspective {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Measurable (Function.uncurry (csiszarPerspective f)) := by
  have hm_set : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_Ioi.preimage measurable_snd
  have hm_pos : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * fDivIntegrand f (p.1 / p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul
      ((measurable_fDivIntegrand hf).comp (measurable_fst.div measurable_snd))
  have hm_np : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * fDivRecession f) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul_const _
  exact Measurable.ite hm_set hm_pos hm_np

/-- **Countable affine envelope of the perspective integrand**: for `f` convex on `(0, ∞)` with
`f 1 = 0` and all `u ≥ 0`, `v ≥ 0`, `csiszarPerspective f u v` is the supremum over positive
rationals `q > 0` of nonnegative truncated linear forms in `(u, v)`. -/
theorem csiszarPerspective_eq_iSup_affine {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    csiszarPerspective f u v = ⨆ q : {q : ℚ // (0 : ℝ) < q},
      ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q * u +
        (f q - fDivSubgrad f * ((q : ℝ) - 1) -
          fDivRightSlope f (fDivSubgrad f) q * q) * v)) := by
  set a := fDivSubgrad f
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [csiszarPerspective_of_nonpos f u le_rfl, fDivRecession_eq_iSup_rat hf hf1,
      ENNReal.mul_iSup]
    refine iSup_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul hu, mul_max_of_nonneg _ _ hu, mul_zero, mul_comm u _, mul_zero,
      add_zero]
  · rw [csiszarPerspective_of_pos f u hv_pos, fDivIntegrand_def,
      fDivShifted_eq_iSup_affine hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht)
        (div_nonneg hu hv_pos.le),
      ENNReal.mul_iSup]
    refine iSup_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul hv_pos.le, mul_max_of_nonneg _ _ hv_pos.le, mul_zero]
    congr 2
    have hmul : v * (u / v) = u := mul_div_cancel₀ u hv_pos.ne'
    linear_combination fDivRightSlope f a q * hmul

end Perspective

/-! ### Csiszár's general $f$-divergence and dominating-measure invariance -/

section Divergence

variable {α : Type*} [MeasurableSpace α]

/-- Csiszár's general measure-theoretic $f$-divergence `csiszarFDiv f μ ν` valued in `ℝ≥0∞`,
combining the Radon–Nikodym integral against `ν` with the `fDivRecession f`-weighted mass of the
singular part `μ.singularPart ν`. -/
noncomputable def csiszarFDiv (f : ℝ → ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) +
    fDivRecession f * (μ.singularPart ν) Set.univ

/-- Definitional formula for `csiszarFDiv`. -/
theorem csiszarFDiv_def (f : ℝ → ℝ) (μ ν : Measure α) :
    csiszarFDiv f μ ν =
      (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) +
        fDivRecession f * (μ.singularPart ν) Set.univ := by rfl

/-- When `μ ≪ ν`, Csiszár's $f$-divergence coincides with `fDiv f μ ν`. -/
theorem csiszarFDiv_of_ac (f : ℝ → ℝ) {μ ν : Measure α} (h : μ ≪ ν) :
    csiszarFDiv f μ ν = fDiv f μ ν := by
  simp [csiszarFDiv_def, Measure.singularPart_eq_zero_of_ac h, fDiv_of_ac f h]

/-- Self-divergence vanishes for any `σ`-finite measure when `f 1 = 0`. -/
@[simp, grind =]
theorem csiszarFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) [SigmaFinite μ] :
    csiszarFDiv f μ μ = 0 := by
  rw [csiszarFDiv_of_ac f Measure.AbsolutelyContinuous.rfl, fDiv_self hf1 μ]

/-- Against the zero measure, `csiszarFDiv f μ 0` equals `fDivRecession f * μ Set.univ`. -/
@[simp, grind =]
theorem csiszarFDiv_zero_right (f : ℝ → ℝ) (μ : Measure α) :
    csiszarFDiv f μ 0 = fDivRecession f * μ Set.univ := by
  simp [csiszarFDiv_def]

/-- **Dominating-measure representation and invariance**: for `σ`-finite measures `μ, ν, ξ` with
`μ ≪ ξ` and `ν ≪ ξ` and any `f` convex on `(0, ∞)`, `csiszarFDiv f μ ν` equals the `ξ`-integral of
`csiszarPerspective f (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal`. -/
theorem csiszarFDiv_eq_lintegral_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {μ ν ξ : Measure α} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    csiszarFDiv f μ ν =
      ∫⁻ x, csiszarPerspective f (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal ∂ξ := by
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ξ x).toReal
  have hp_meas : Measurable p := (μ.measurable_rnDeriv ξ).ennreal_toReal
  have hq_meas : Measurable q := (ν.measurable_rnDeriv ξ).ennreal_toReal
  set S : Set α := {x | q x ≤ 0}
  have hS : MeasurableSet S := measurableSet_Iic.preimage hq_meas
  have hν_rn_eq : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[ξ] ν.rnDeriv ξ := by
    filter_upwards [ν.rnDeriv_ne_top ξ] with x hx using ENNReal.ofReal_toReal hx
  have hμ_rn_eq : (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[ξ] μ.rnDeriv ξ := by
    filter_upwards [μ.rnDeriv_ne_top ξ] with x hx using ENNReal.ofReal_toReal hx
  have hνS : ν S = 0 := by
    rw [← Measure.setLIntegral_rnDeriv hν S,
      setLIntegral_congr_fun_ae hS (hν_rn_eq.symm.mono fun x hx _ ↦ hx)]
    refine (setLIntegral_congr_fun hS fun x hx ↦ ?_).trans lintegral_zero
    exact ENNReal.ofReal_eq_zero.mpr hx
  have hsing : μ.restrict S ⟂ₘ ν :=
    ⟨Sᶜ, hS.compl, by simp [Measure.restrict_apply hS.compl], by simpa using hνS⟩
  have hac_compl : μ.restrict Sᶜ ≪ ν := Measure.AbsolutelyContinuous.mk fun E hEm hνE ↦ by
    have hξE0 : ν.rnDeriv ξ =ᵐ[ξ.restrict E] 0 :=
      (lintegral_eq_zero_iff (ν.measurable_rnDeriv ξ)).mp
        (by rwa [Measure.setLIntegral_rnDeriv hν E])
    have hξES : ξ (E ∩ Sᶜ) = 0 := by
      have hae_inter : ∀ᵐ x ∂(ξ.restrict (E ∩ Sᶜ)), False := by
        have h1 : ∀ᵐ x ∂(ξ.restrict (E ∩ Sᶜ)), ν.rnDeriv ξ x = 0 :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_left hξE0
        filter_upwards [h1, ae_restrict_mem (hEm.inter hS.compl)] with x hx0 hxmem
        have hqpos : 0 < q x := not_le.mp hxmem.2
        simp [q, hx0] at hqpos
      have h0 := ae_iff.mp hae_inter
      simpa [Measure.restrict_apply_univ] using h0
    rw [Measure.restrict_apply hEm]
    exact hμ hξES
  have hμ_decomp : μ = μ.restrict S + ν.withDensity ((μ.restrict Sᶜ).rnDeriv ν) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hS]
    rw [Measure.withDensity_rnDeriv_eq (μ.restrict Sᶜ) ν hac_compl]
  have hsing_eq : μ.singularPart ν = μ.restrict S :=
    (Measure.eq_singularPart ((μ.restrict Sᶜ).measurable_rnDeriv ν) hsing hμ_decomp).symm
  have hrn_div : (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν] fun x ↦ p x / q x := by
    filter_upwards [Measure.rnDeriv_eq_div hμ hν] with x hx
    rw [hx, ENNReal.toReal_div]
  have hint_ac : ∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν =
      ∫⁻ x in Sᶜ, csiszarPerspective f (p x) (q x) ∂ξ := by
    have hm_int : Measurable (fun x ↦ fDivIntegrand f (p x / q x)) :=
      (measurable_fDivIntegrand hf).comp (hp_meas.div hq_meas)
    rw [lintegral_congr_ae (hrn_div.mono fun x hx ↦ congrArg (fDivIntegrand f) hx)]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν ξ hν]
    rw [lintegral_withDensity_eq_lintegral_mul _ (ν.measurable_rnDeriv ξ) hm_int,
      ← lintegral_add_compl _ hS]
    simp only [Pi.mul_apply]
    have hS0 : ∫⁻ x in S, ν.rnDeriv ξ x * fDivIntegrand f (p x / q x) ∂ξ = 0 := by
      have hae0 : ∀ᵐ x ∂(ξ.restrict S), ν.rnDeriv ξ x * fDivIntegrand f (p x / q x) = 0 := by
        filter_upwards [ae_restrict_of_ae hν_rn_eq.symm, ae_restrict_mem hS] with x hx hxS
        rw [hx, ENNReal.ofReal_eq_zero.mpr hxS, zero_mul]
      exact (lintegral_congr_ae hae0).trans lintegral_zero
    rw [hS0, zero_add]
    refine setLIntegral_congr_fun_ae hS.compl ?_
    filter_upwards [hν_rn_eq] with x hx hxS
    rw [csiszarPerspective_of_pos f (p x) (not_le.mp hxS), hx]
  have hint_sing : fDivRecession f * (μ.singularPart ν) Set.univ =
      ∫⁻ x in S, csiszarPerspective f (p x) (q x) ∂ξ := by
    have hpt : ∫⁻ x in S, csiszarPerspective f (p x) (q x) ∂ξ =
        ∫⁻ x in S, fDivRecession f * ENNReal.ofReal (p x) ∂ξ := by
      refine setLIntegral_congr_fun hS fun x hx ↦ ?_
      rw [csiszarPerspective_of_nonpos f (p x) hx, mul_comm]
    have hm_p : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
      ENNReal.measurable_ofReal.comp hp_meas
    rw [hpt, lintegral_const_mul _ hm_p,
      setLIntegral_congr_fun_ae hS (hμ_rn_eq.mono fun x hx _ ↦ hx),
      Measure.setLIntegral_rnDeriv hμ S, hsing_eq, Measure.restrict_apply_univ]
  rw [csiszarFDiv_def, hint_ac, hint_sing, add_comm, lintegral_add_compl _ hS]

/-- **Canonical `(μ + ν)`-integral representation**: for any `σ`-finite measures `μ` and `ν` and
`f` convex on `(0, ∞)`, `csiszarFDiv f μ ν` equals the `(μ + ν)`-integral of `csiszarPerspective f`
evaluated at the Radon–Nikodym densities of `μ` and `ν` with respect to `μ + ν`. -/
theorem csiszarFDiv_eq_lintegral_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    csiszarFDiv f μ ν = ∫⁻ x,
      csiszarPerspective f (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) :=
  csiszarFDiv_eq_lintegral_of_ac hf
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le))
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le))

end Divergence

/-! ### Unconditional bridges to canonical divergences -/

section Bridges

variable {α : Type*} [MeasurableSpace α]

private lemma fDivSubgrad_mul_log : fDivSubgrad (fun t : ℝ ↦ t * Real.log t) = 1 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).fun_mul (Real.hasDerivAt_log one_ne_zero)
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_mul_log : fDivRecession (fun t : ℝ ↦ t * Real.log t) = ⊤ := by
  rw [fDivRecession_def, fDivSubgrad_mul_log]
  by_contra hne_top
  set M := (⨆ t : Set.Ioi (1 : ℝ),
    ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1))).toReal
  let t₀ : ℝ := Real.exp (max 0 M + 2)
  have ht₀ : 1 < t₀ := Real.one_lt_exp_iff.mpr (by positivity)
  have hle : ENNReal.ofReal ((t₀ * Real.log t₀ - 1 * (t₀ - 1)) / (t₀ - 1)) ≤
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1)) :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1))) ⟨t₀, ht₀⟩
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  have hlog : Real.log t₀ = max 0 M + 2 := Real.log_exp _
  have hgt : max 0 M + 1 ≤ (t₀ * Real.log t₀ - 1 * (t₀ - 1)) / (t₀ - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr ht₀), hlog]
    nlinarith [le_max_left (0 : ℝ) M]
  linarith [le_max_right (0 : ℝ) M]

/-- **Forward Kullback–Leibler bridge**: for any probability measures `μ` and `ν`,
`csiszarFDiv (fun t ↦ t * Real.log t) μ ν = klDiv μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_mul_log (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ t * Real.log t) μ ν = klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  · rw [csiszarFDiv_of_ac _ hμν, fDiv_mul_log μ ν]
  · have hsing_ne : (μ.singularPart ν) Set.univ ≠ 0 := by
      simp only [ne_eq, Measure.measure_univ_eq_zero]
      exact mt (Measure.singularPart_eq_zero μ ν).mp hμν
    rw [csiszarFDiv_def, fDivRecession_mul_log, ENNReal.top_mul hsing_ne, add_top,
      klDiv_of_not_ac hμν]

private lemma fDivSubgrad_neg_log : fDivSubgrad (fun t : ℝ ↦ -Real.log t) = -1 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-1) 1 := by
    simpa using (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).fun_neg
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_neg_log : fDivRecession (fun t : ℝ ↦ -Real.log t) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_neg_log]
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    have ht1 : (1 : ℝ) < t := t.2
    have hle : (-Real.log t - (-1) * ((t : ℝ) - 1)) / ((t : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (sub_pos.mpr ht1)]
      have hlog : 0 < Real.log t := Real.log_pos ht1
      linarith
    simpa using ENNReal.ofReal_le_ofReal hle
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let m : ℝ := max 2 (2 / (ε : ℝ) + 1)
    have hm2 : 2 ≤ m := le_max_left _ _
    have hm_pos : 0 < m := by linarith
    have hm_add_pos : 0 < m + 1 := by linarith
    have ht1 : 1 < m ^ 2 := by nlinarith
    have hlog_le : Real.log (m ^ 2) ≤ 2 * (m - 1) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    have hquot : 1 - 2 / (m + 1) ≤ (-Real.log (m ^ 2) - (-1) * (m ^ 2 - 1)) / (m ^ 2 - 1) := by
      rw [le_div_iff₀ (sub_pos.mpr ht1)]
      have hprod : (1 - 2 / (m + 1)) * (m ^ 2 - 1) = m ^ 2 - 1 - 2 * (m - 1) := by
        field_simp [hm_add_pos.ne']
        ring
      linarith
    have hε_bound : 2 / (m + 1) ≤ (ε : ℝ) := by
      have hge : 2 / (ε : ℝ) + 1 ≤ m := le_max_right _ _
      rw [div_le_iff₀ hm_add_pos]
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have h1 : 2 ≤ (ε : ℝ) * (2 / (ε : ℝ)) := by
        rw [mul_div_cancel₀ _ hε_pos.ne']
      nlinarith
    have hnn : 0 ≤ 1 - 2 / (m + 1) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hm_add_pos.le)
    have hstep : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - 2 / (m + 1)) + ↑ε := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hq_le : ENNReal.ofReal (1 - 2 / (m + 1)) ≤
        ⨆ t : Set.Ioi (1 : ℝ),
          ENNReal.ofReal ((-Real.log t - (-1) * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) :=
      (ENNReal.ofReal_le_ofReal hquot).trans (le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
        ENNReal.ofReal ((-Real.log t - (-1) * ((t : ℝ) - 1)) / ((t : ℝ) - 1))) ⟨m ^ 2, ht1⟩)
    exact hstep.trans (add_le_add_left hq_le ↑ε)

private lemma fDivIntegrand_neg_log_zero :
    fDivIntegrand (fun t : ℝ ↦ -Real.log t) 0 = ⊤ := by
  rw [fDivIntegrand_def, fDivSubgrad_neg_log, fDivShifted_of_nonpos _ (-1) le_rfl]
  by_contra hne_top
  set M := (⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log s - (-1) * (s - 1))).toReal
  let s₀ : ℝ := Real.exp (-(max 0 M + 2))
  have hs₀_pos : 0 < s₀ := Real.exp_pos _
  have hs₀_lt : s₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [le_max_left (0 : ℝ) M])
  have hle : ENNReal.ofReal (-Real.log s₀ - (-1) * (s₀ - 1)) ≤
      ⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log s - (-1) * (s - 1)) :=
    le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (-Real.log s - (-1) * (s - 1)))
      ⟨s₀, hs₀_pos, hs₀_lt⟩
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  rw [Real.log_exp] at hreal
  linarith [le_max_right (0 : ℝ) M]

private lemma fDivIntegrand_mul_log_zero :
    fDivIntegrand (fun t : ℝ ↦ t * Real.log t) 0 = 1 := by
  rw [fDivIntegrand_def, fDivSubgrad_mul_log, fDivShifted_of_nonpos _ 1 le_rfl]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    have hlog : Real.log s < 0 := Real.log_neg s.2.1 s.2.2
    have hmul : (s : ℝ) * Real.log s < 0 := mul_neg_of_pos_of_neg s.2.1 hlog
    have hle : (s : ℝ) * Real.log s - 1 * ((s : ℝ) - 1) ≤ 1 := by linarith [s.2.1]
    simpa using ENNReal.ofReal_le_ofReal hle
  · have htend : Tendsto
        (fun s : ℝ ↦ ENNReal.ofReal (s * Real.log s - 1 * (s - 1))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal (klFun s)) :=
        ENNReal.continuous_ofReal.comp continuous_klFun
      have hkl : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (klFun s)) (𝓝[>] 0) (𝓝 1) := by
        simpa [klFun_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine hkl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [klFun_apply]
      congr 1; ring
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
      ENNReal.ofReal ((u : ℝ) * Real.log u - 1 * ((u : ℝ) - 1))) ⟨s, hs⟩

private lemma csiszarPerspective_neg_log_eq_swap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    csiszarPerspective (fun t : ℝ ↦ -Real.log t) u v =
      csiszarPerspective (fun s : ℝ ↦ s * Real.log s) v u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos <;> rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · rw [csiszarPerspective_of_pos _ 0 hv_pos, zero_div, fDivIntegrand_neg_log_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv_pos).ne',
      csiszarPerspective_of_nonpos _ v le_rfl, fDivRecession_mul_log,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv_pos).ne']
  · rw [csiszarPerspective_of_nonpos _ u le_rfl, fDivRecession_neg_log, mul_one,
      csiszarPerspective_of_pos _ 0 hu_pos, zero_div, fDivIntegrand_mul_log_zero, mul_one]
  · rw [csiszarPerspective_of_pos _ u hv_pos, csiszarPerspective_of_pos _ v hu_pos,
      fDivIntegrand_def, fDivIntegrand_def, fDivSubgrad_neg_log, fDivSubgrad_mul_log,
      fDivShifted_of_pos _ (-1) (div_pos hu_pos hv_pos),
      fDivShifted_of_pos _ 1 (div_pos hv_pos hu_pos),
      ← ENNReal.ofReal_mul hv_pos.le, ← ENNReal.ofReal_mul hu_pos.le]
    congr 1
    rw [Real.log_div hu_pos.ne' hv_pos.ne', Real.log_div hv_pos.ne' hu_pos.ne']
    field_simp [hu_pos.ne', hv_pos.ne']
    ring

/-- **Reverse Kullback–Leibler bridge**: for any probability measures `μ` and `ν`, Csiszár's
$f$-divergence generated by `t ↦ -Real.log t` coincides unconditionally with `klDiv ν μ` (without
requiring `μ ≪ ν`). -/
theorem csiszarFDiv_neg_log (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ -Real.log t) μ ν = klDiv ν μ := by
  have hcvx₁ : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hcvx₂ : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s : ℝ ↦ s * Real.log s) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hμ : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hν : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  rw [csiszarFDiv_eq_lintegral_of_ac hcvx₁ hμ hν, ← csiszarFDiv_mul_log ν μ,
    csiszarFDiv_eq_lintegral_of_ac hcvx₂ hν hμ]
  exact lintegral_congr fun x ↦
    csiszarPerspective_neg_log_eq_swap ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma fDivSubgrad_abs_sub_one_div_two :
    fDivSubgrad (fun t : ℝ ↦ |t - 1| / 2) = -1 / 2 := by
  rw [fDivSubgrad_def]
  have himg : ((fun t : ℝ ↦ (|(1 : ℝ) - 1| / 2 - |t - 1| / 2) / (1 - t)) '' Set.Ioo 0 1) =
      {-1 / 2} := by
    ext y
    simp only [mem_image, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨_, ht1⟩, rfl⟩
      rw [sub_self, abs_zero, zero_div, zero_sub, abs_of_neg (sub_neg.mpr ht1)]
      have hne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
      field_simp [hne]; ring
    · rintro rfl
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num
  rw [himg, csSup_singleton]

private lemma fDivRecession_abs_sub_one_div_two :
    fDivRecession (fun t : ℝ ↦ |t - 1| / 2) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_abs_sub_one_div_two]
  have hconst : ∀ t : Set.Ioi (1 : ℝ),
      ENNReal.ofReal ((|(t : ℝ) - 1| / 2 - (-1 / 2) * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) = 1 := by
    intro t
    have ht1 : 0 < (t : ℝ) - 1 := sub_pos.mpr t.2
    rw [abs_of_pos ht1]
    have hval : (((t : ℝ) - 1) / 2 - (-1 / 2) * ((t : ℝ) - 1)) / ((t : ℝ) - 1) = 1 := by
      field_simp [ht1.ne']; ring
    rw [hval, ENNReal.ofReal_one]
  simp_rw [hconst]
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  exact ciSup_const

private lemma fDivIntegrand_abs_sub_one_div_two {t : ℝ} (ht : 0 ≤ t) :
    fDivIntegrand (fun s : ℝ ↦ |s - 1| / 2) t = ENNReal.ofReal (max 0 (t - 1)) := by
  rw [fDivIntegrand_def, fDivSubgrad_abs_sub_one_div_two]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [fDivShifted_of_nonpos _ (-1 / 2) le_rfl,
      max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0), ENNReal.ofReal_zero]
    refine le_antisymm (iSup_le fun s ↦ ?_) bot_le
    rw [abs_of_neg (sub_neg.mpr s.2.2)]
    have h0 : -((s : ℝ) - 1) / 2 - (-1 / 2) * ((s : ℝ) - 1) = 0 := by ring
    rw [h0, ENNReal.ofReal_zero]
  · rw [fDivShifted_of_pos _ (-1 / 2) ht_pos]
    congr 1
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [abs_of_nonpos (sub_nonpos.mpr ht1), max_eq_left (sub_nonpos.mpr ht1)]
      ring
    · rw [abs_of_pos (sub_pos.mpr ht1), max_eq_right (sub_pos.mpr ht1).le]
      ring

/-- **Total-variation bridge**: for any probability measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ |t - 1| / 2` equals `etvDist μ ν / 2` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_abs_sub_one_div_two (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν = etvDist μ ν / 2 := by
  set r : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_int : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hmax_int : Integrable (fun x ↦ max 0 (r x - 1)) ν :=
    (integrable_const (0 : ℝ)).sup (hr_int.sub (integrable_const 1))
  have habs_int : Integrable (fun x ↦ |1 - r x|) ν :=
    ((integrable_const (1 : ℝ)).sub hr_int).abs
  have hlint : ∫⁻ x, fDivIntegrand (fun s : ℝ ↦ |s - 1| / 2) (r x) ∂ν =
      ENNReal.ofReal (∫ x, max 0 (r x - 1) ∂ν) := by
    rw [lintegral_congr fun x ↦ fDivIntegrand_abs_sub_one_div_two ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal hmax_int (ae_of_all _ fun _ ↦ le_max_left 0 _)]
  have hpt : ∀ x, 2 * max 0 (r x - 1) = (|1 - r x| + r x) - 1 := fun x ↦ by
    rcases le_or_gt (r x) 1 with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right (sub_pos.mpr hgt).le, abs_of_neg (sub_neg.mpr hgt)]; ring
  have hint_eq : 2 * ∫ x, max 0 (r x - 1) ∂ν =
      ∫ x, |1 - r x| ∂ν - (μ.singularPart ν).real Set.univ := by
    have h1 : ∫ x, (2 * max 0 (r x - 1)) ∂ν = ∫ x, ((|1 - r x| + r x) - 1) ∂ν :=
      integral_congr_ae (ae_of_all _ hpt)
    rw [integral_const_mul] at h1
    have hsub := integral_sub (μ := ν) (habs_int.add hr_int) (integrable_const (1 : ℝ))
    have hadd := integral_add habs_int hr_int
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [h1, hsub, hadd, integral_const, smul_eq_mul, mul_one,
      Measure.integral_toReal_rnDeriv', probReal_univ (μ := μ), probReal_univ (μ := ν)]
    ring
  have htv_eq : ∫ x, max 0 (r x - 1) ∂ν + (μ.singularPart ν).real Set.univ = tvDist μ ν / 2 := by
    rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart]
    change ∫ x, max 0 (r x - 1) ∂ν + (μ.singularPart ν).real Set.univ =
      (∫ x, |1 - r x| ∂ν + (μ.singularPart ν).real Set.univ) / 2
    linarith
  rw [csiszarFDiv_def, hlint, fDivRecession_abs_sub_one_div_two, one_mul,
    ← ofReal_measureReal (μ := μ.singularPart ν) (s := Set.univ),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ le_max_left 0 _) measureReal_nonneg,
    htv_eq, ENNReal.ofReal_div_of_pos zero_lt_two, ofReal_tvDist, ENNReal.ofReal_ofNat]

private lemma fDivSubgrad_sqrt_sub_one_sq :
    fDivSubgrad (fun t : ℝ ↦ (√t - 1) ^ 2) = 0 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx0 : 0 ≤ x := hx.le; have hy0 : 0 ≤ y := hy.le
    have hconc := strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 hu hv huv
    simp only [smul_eq_mul] at hconc ⊢
    have hexp {z : ℝ} (hz : 0 ≤ z) : (√z - 1) ^ 2 = z - 2 * √z + 1 := by
      rw [sub_sq, Real.sq_sqrt hz]; ring
    rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith
  have hd : HasDerivAt (fun t : ℝ ↦ (√t - 1) ^ 2) 0 1 := by
    simpa using ((Real.hasDerivAt_sqrt one_ne_zero).sub_const 1).fun_pow 2
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_sqrt_sub_one_sq :
    fDivRecession (fun t : ℝ ↦ (√t - 1) ^ 2) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_sqrt_sub_one_sq]
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    have ht1 : (1 : ℝ) < t := t.2
    have ht0 : 0 ≤ (t : ℝ) := zero_le_one.trans ht1.le
    have hsqrt_gt : 1 < √(t : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hdenom : (t : ℝ) - 1 = (√(t : ℝ) - 1) * (√(t : ℝ) + 1) := by
      nlinarith [Real.sq_sqrt ht0]
    have hle : (((√(t : ℝ) - 1) ^ 2 - 0 * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) ≤ 1 := by
      rw [zero_mul, sub_zero, hdenom, sq, mul_div_mul_left _ _ (sub_pos.mpr hsqrt_gt).ne',
        div_le_one (by linarith)]
      linarith
    simpa using ENNReal.ofReal_le_ofReal hle
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let m : ℝ := max 2 (2 / (ε : ℝ) + 1)
    have hm2 : 2 ≤ m := le_max_left _ _
    have hm_pos : 0 < m := by linarith
    have hm_add_pos : 0 < m + 1 := by linarith
    have ht1 : 1 < m ^ 2 := by nlinarith
    have hval : ((√(m ^ 2) - 1) ^ 2 - 0 * (m ^ 2 - 1)) / (m ^ 2 - 1) = (m - 1) / (m + 1) := by
      rw [Real.sqrt_sq hm_pos.le, zero_mul, sub_zero]
      have hsub : m - 1 ≠ 0 := by linarith
      field_simp [hsub, hm_add_pos.ne']
      ring
    have hε_bound : 2 / (m + 1) ≤ (ε : ℝ) := by
      have hge : 2 / (ε : ℝ) + 1 ≤ m := le_max_right _ _
      rw [div_le_iff₀ hm_add_pos]
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have h1 : 2 ≤ (ε : ℝ) * (2 / (ε : ℝ)) := by rw [mul_div_cancel₀ _ hε_pos.ne']
      nlinarith
    have hstep : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((m - 1) / (m + 1)) + ↑ε := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (div_nonneg (by linarith) hm_add_pos.le) (NNReal.coe_nonneg ε),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : 1 - 2 / (m + 1) = (m - 1) / (m + 1) := by field_simp [hm_add_pos.ne']; ring
      linarith
    exact hstep.trans (add_le_add_left (hval ▸ le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal (((√(t : ℝ) - 1) ^ 2 - 0 * ((t : ℝ) - 1)) / ((t : ℝ) - 1))) ⟨m ^ 2, ht1⟩) ↑ε)

/-- **Squared Hellinger bridge**: for any finite measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ (√t - 1) ^ 2` equals `ENNReal.ofReal (hellingerSq μ ν)` without assuming
`μ ≪ ν`. -/
theorem csiszarFDiv_sqrt_sub_one_sq (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ (√t - 1) ^ 2) μ ν = ENNReal.ofReal (hellingerSq μ ν) := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx0 : 0 ≤ x := hx.le; have hy0 : 0 ≤ y := hy.le
    have hconc := strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 hu hv huv
    simp only [smul_eq_mul] at hconc ⊢
    have hexp {z : ℝ} (hz : 0 ≤ z) : (√z - 1) ^ 2 = z - 2 * √z + 1 := by
      rw [sub_sq, Real.sq_sqrt hz]; ring
    rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith
  have hsh0 : fDivIntegrand (fun t : ℝ ↦ (√t - 1) ^ 2) 0 = 1 := by
    rw [fDivIntegrand_def, fDivSubgrad_sqrt_sub_one_sq, fDivShifted_of_nonpos _ 0 le_rfl]
    apply le_antisymm
    · refine iSup_le fun s ↦ ?_
      have h0 : 0 < √(s : ℝ) := Real.sqrt_pos.mpr s.2.1
      have h1 : √(s : ℝ) < 1 := by simpa using Real.sqrt_lt_sqrt s.2.1.le s.2.2
      have hle : (√(s : ℝ) - 1) ^ 2 - 0 * ((s : ℝ) - 1) ≤ 1 := by nlinarith
      simpa using ENNReal.ofReal_le_ofReal hle
    · have hcont : Continuous (fun s : ℝ ↦ ENNReal.ofReal ((√s - 1) ^ 2 - 0 * (s - 1))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal ((√s - 1) ^ 2 - 0 * (s - 1)))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal ((√(u : ℝ) - 1) ^ 2 - 0 * ((u : ℝ) - 1))) ⟨s, hs⟩
  have hpersp : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v),
      csiszarPerspective (fun t : ℝ ↦ (√t - 1) ^ 2) u v =
        ENNReal.ofReal ((√u - √v) ^ 2) := by
    intro u v hu hv
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · rw [csiszarPerspective_of_nonpos _ u le_rfl, fDivRecession_sqrt_sub_one_sq, mul_one,
        Real.sqrt_zero, sub_zero, Real.sq_sqrt hu]
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [csiszarPerspective_of_pos _ 0 hv_pos, zero_div, hsh0, mul_one, Real.sqrt_zero,
          zero_sub, neg_sq, Real.sq_sqrt hv_pos.le]
      · rw [csiszarPerspective_of_pos _ u hv_pos, fDivIntegrand_def, fDivSubgrad_sqrt_sub_one_sq,
          fDivShifted_of_pos _ 0 (div_pos hu_pos hv_pos), zero_mul, sub_zero,
          ← ENNReal.ofReal_mul hv_pos.le]
        congr 1
        rw [Real.sqrt_div hu, sub_sq, sub_sq, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu,
          div_pow, Real.sq_sqrt hv_pos.le]
        have hsqrt_ne : √v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
        field_simp [hv_pos.ne', hsqrt_ne]
        linear_combination √v * Real.mul_self_sqrt hu + 2 * √u * Real.sq_sqrt hv_pos.le
  set ξ := μ + ν
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ξ x).toReal
  have hint : Integrable (fun x ↦ (√(p x) - √(q x)) ^ 2) ξ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ξ)).add
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ξ))).const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (√(p x) - √(q x)) ^ 2 ≤ 2 * (p x + q x)
    have hsq : 0 ≤ (√(p x) + √(q x)) ^ 2 := sq_nonneg _
    have hsum : (√(p x) - √(q x)) ^ 2 + (√(p x) + √(q x)) ^ 2 = 2 * (p x + q x) := by
      rw [sub_sq, add_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    linarith
  rw [csiszarFDiv_eq_lintegral_add hcvx μ ν, hellingerSq_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ hpersp ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma fDivSubgrad_sub_one_sq : fDivSubgrad (fun t : ℝ ↦ (t - 1) ^ 2) = 0 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) 0 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_pow 2
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_sub_one_sq : fDivRecession (fun t : ℝ ↦ (t - 1) ^ 2) = ⊤ := by
  rw [fDivRecession_def, fDivSubgrad_sub_one_sq]
  by_contra hne_top
  set M := (⨆ t : Set.Ioi (1 : ℝ),
    ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1))).toReal
  let t₀ : ℝ := max 0 M + 2
  have ht₀ : 1 < t₀ := by dsimp [t₀]; linarith [le_max_left (0 : ℝ) M]
  have hle : ENNReal.ofReal (((t₀ - 1) ^ 2 - 0 * (t₀ - 1)) / (t₀ - 1)) ≤
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1)) :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1))) ⟨t₀, ht₀⟩
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  rw [zero_mul, sub_zero, sq, mul_div_cancel_right₀ _ (sub_pos.mpr ht₀).ne'] at hreal
  dsimp [t₀] at hreal
  linarith [le_max_right (0 : ℝ) M]

/-- **Pearson `χ²` bridge**: for any probability measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ (t - 1) ^ 2` coincides unconditionally with `chiSqDiv μ ν`. -/
theorem csiszarFDiv_sub_one_sq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ν = chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν
  · rw [csiszarFDiv_of_ac _ hμν, fDiv_sub_one_sq μ ν]
  · have hsing_ne : (μ.singularPart ν) Set.univ ≠ 0 := by
      simp only [ne_eq, Measure.measure_univ_eq_zero]
      exact mt (Measure.singularPart_eq_zero μ ν).mp hμν
    rw [csiszarFDiv_def, fDivRecession_sub_one_sq, ENNReal.top_mul hsing_ne, add_top,
      chiSqDiv_of_not_ac hμν]

end Bridges

/-! ### Unconditional data-processing inequalities and kernel decomposition -/

section DataProcessing

private lemma lintegral_finset_sup_affine_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {ξ : @Measure α m₀} [IsFiniteMeasure ξ]
    {R : α → ℝ} (hR : Integrable R ξ) {ι : Type*} :
    ∀ (S : Finset ι) (d e : ι → ℝ),
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * (ξ[R | m] x) + e i))) ∂ξ ≤
        ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * R x + e i))) ∂ξ := by
  intro S d e; classical
  have hreal_props : ∀ T : Finset ι,
      ∃ φ : ℝ → ℝ,
        (∀ t, ENNReal.ofReal (φ t) = T.sup fun i ↦ ENNReal.ofReal (max 0 (d i * t + e i))) ∧
        (∀ t, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧ Integrable (φ ∘ R) ξ := by
    intro T; induction T using Finset.induction with
    | empty =>
        exact ⟨fun _ ↦ 0, by simp, fun _ ↦ le_rfl, convexOn_const 0 convex_univ,
          continuous_const, integrable_const 0⟩
    | @insert j U _ ih =>
        obtain ⟨ψ, hψ_eq, hψ_nn, hψ_cvx, hψ_cont, hψ_int⟩ := ih
        let g : ℝ → ℝ := fun t ↦ max 0 (d j * t + e j)
        have hg_cvx : ConvexOn ℝ Set.univ g :=
          (convexOn_const 0 convex_univ).sup ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
            simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -e j * huv)⟩
        have hg_cont : Continuous g := by fun_prop
        have hg_int : Integrable (g ∘ R) ξ := by
          refine ((hR.abs.const_mul |d j|).add (integrable_const |e j|)).mono'
            (hg_cont.comp_aestronglyMeasurable hR.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Function.comp_apply, Real.norm_of_nonneg (le_max_left 0 _)]
          change max 0 (d j * R x + e j) ≤ |d j| * |R x| + |e j|
          refine max_le (by positivity) ?_
          have h1 := le_abs_self (d j * R x); rw [abs_mul] at h1
          linarith [le_abs_self (e j)]
        refine ⟨fun t ↦ max (g t) (ψ t), fun t ↦ by
            rw [Finset.sup_insert, ENNReal.ofReal_max, hψ_eq t],
          fun t ↦ le_max_of_le_right (hψ_nn t), hg_cvx.sup hψ_cvx, hg_cont.max hψ_cont, ?_⟩
        refine (hg_int.add hψ_int).mono'
          ((hg_cont.max hψ_cont).comp_aestronglyMeasurable hR.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Function.comp_apply, Real.norm_of_nonneg (le_max_of_le_right (hψ_nn (R x)))]
        exact max_le (le_add_of_nonneg_right (hψ_nn (R x)))
          (le_add_of_nonneg_left (le_max_left 0 _))
  obtain ⟨φ, hφ_eq, hφ_nn, hφ_cvx, hφ_cont, hφ_int⟩ := hreal_props S
  have : SigmaFinite (ξ.trim hm) := by infer_instance
  have hjensen := ConvexOn.map_condExp_le_univ hm hφ_cvx hφ_cont.lowerSemicontinuous hR hφ_int
  have hce_φ : Integrable (ξ[φ ∘ R | m]) ξ := integrable_condExp
  have hce_R : Integrable (ξ[R | m]) ξ := integrable_condExp
  have hφ_cond_int : Integrable (fun x ↦ φ (ξ[R | m] x)) ξ := by
    refine hce_φ.mono (hφ_cont.comp_aestronglyMeasurable hce_R.aestronglyMeasurable) ?_
    filter_upwards [hjensen] with x hx
    rw [Real.norm_of_nonneg (hφ_nn _), Real.norm_eq_abs]; exact hx.trans (le_abs_self _)
  have hint_le : ∫ x, φ (ξ[R | m] x) ∂ξ ≤ ∫ x, (φ ∘ R) x ∂ξ :=
    (integral_mono_ae hφ_cond_int hce_φ hjensen).trans_eq (integral_condExp hm)
  have hconv {Y : α → ℝ} (hY : Integrable (fun x ↦ φ (Y x)) ξ) :
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * Y x + e i))) ∂ξ =
        ENNReal.ofReal (∫ x, φ (Y x) ∂ξ) := by
    simp_rw [← hφ_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ fun _ ↦ hφ_nn _)).symm
  rw [hconv hφ_cond_int, hconv hφ_int]
  exact ENNReal.ofReal_le_ofReal hint_le

private lemma aemeasurable_finset_sup_ennreal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ S, AEMeasurable (g i) μ) :
    AEMeasurable (fun x ↦ S.sup fun i ↦ g i x) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp [aemeasurable_const]
  | @insert j U _ ih =>
      rw [show (fun x ↦ (insert j U).sup fun i ↦ g i x) =
        fun x ↦ max (g j x) (U.sup fun i ↦ g i x) from funext fun _ ↦ Finset.sup_insert]
      exact (hg j (Finset.mem_insert_self j U)).max
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma lintegral_csiszarPerspective_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ξ : @Measure α m₀} [IsFiniteMeasure ξ] {R : α → ℝ} (hR : Integrable R ξ)
    (hR_nn : ∀ᵐ x ∂ξ, 0 ≤ R x) (hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1) :
    ∫⁻ x, csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x) ∂ξ ≤
      ∫⁻ x, csiszarPerspective f (R x) (1 - R x) ∂ξ := by
  let Qpos := {q : ℚ // (0 : ℝ) < q}
  set a := fDivSubgrad f
  let b : Qpos → ℝ := fun q ↦ fDivRightSlope f a q
  let c : Qpos → ℝ := fun q ↦ f q - a * ((q : ℝ) - 1) - fDivRightSlope f a q * q
  let d : Qpos → ℝ := fun q ↦ b q - c q
  have haff_eq : ∀ (q : Qpos) (t : ℝ),
      fDivRightSlope f (fDivSubgrad f) q * t +
        (f q - fDivSubgrad f * ((q : ℝ) - 1) -
          fDivRightSlope f (fDivSubgrad f) q * q) * (1 - t) = d q * t + c q :=
    fun q t ↦ by dsimp [d, b, c, a]; ring
  have hiSup_eq {Y : α → ℝ} (hY0 : ∀ᵐ x ∂ξ, 0 ≤ Y x) (hY1 : ∀ᵐ x ∂ξ, Y x ≤ 1) :
      (fun x ↦ csiszarPerspective f (Y x) (1 - Y x)) =ᵐ[ξ]
        fun x ↦ ⨆ S : Finset Qpos, S.sup fun q ↦ ENNReal.ofReal (max 0 (d q * Y x + c q)) := by
    filter_upwards [hY0, hY1] with x hx0 hx1
    rw [csiszarPerspective_eq_iSup_affine hf hf1 hx0 (sub_nonneg.mpr hx1)]
    simp_rw [haff_eq]; rw [iSup_eq_iSup_finset]
    exact iSup_congr fun S ↦ (Finset.sup_eq_iSup S _).symm
  have hce_le1 : ∀ᵐ x ∂ξ, ξ[R | m] x ≤ 1 := by
    have : SigmaFinite (ξ.trim hm) := by infer_instance
    filter_upwards [condExp_mono hR (integrable_const (1 : ℝ)) hR_le1] with x hx
    have hc : ξ[fun _ : α ↦ (1 : ℝ) | m] x = 1 := congrFun (condExp_const hm (1 : ℝ)) x
    exact hc ▸ hx
  rw [lintegral_congr_ae (hiSup_eq (condExp_nonneg hR_nn) hce_le1),
    lintegral_congr_ae (hiSup_eq hR_nn hR_le1)]
  have hdir : Directed (· ≤ ·)
      (fun S : Finset Qpos ↦ fun x ↦ S.sup fun q ↦
        ENNReal.ofReal (max 0 (d q * (ξ[R | m] x) + c q))) := by
    classical
    exact fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, fun _ ↦ Finset.sup_mono Finset.subset_union_left,
      fun _ ↦ Finset.sup_mono Finset.subset_union_right⟩
  have hmeas : ∀ S : Finset Qpos, AEMeasurable
      (fun x ↦ S.sup fun q ↦ ENNReal.ofReal (max 0 (d q * (ξ[R | m] x) + c q))) ξ := fun S ↦
    aemeasurable_finset_sup_ennreal S fun q _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.max (((integrable_condExp (μ := ξ) (m := m) (f := R)).aemeasurable
        |>.const_mul (d q)).add_const (c q)))
  rw [lintegral_iSup_directed hmeas hdir]
  refine iSup_le fun S ↦ (lintegral_finset_sup_affine_condExp_le hm hR S d c).trans ?_
  exact lintegral_mono fun x ↦ le_iSup
    (fun T : Finset Qpos ↦ T.sup fun q ↦ ENNReal.ofReal (max 0 (d q * R x + c q))) S

private lemma rnDeriv_add_toReal_sum_eq_one {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂(μ + ν),
      (μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal = 1 := by
  set ξ := μ + ν
  filter_upwards [Measure.rnDeriv_add' μ ν ξ, ξ.rnDeriv_self,
    μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hadd hself hμ_fin hν_fin
  rw [Pi.add_apply] at hadd
  have h1 : μ.rnDeriv ξ x + ν.rnDeriv ξ x = 1 := hadd.symm.trans hself
  rw [← ENNReal.toReal_add hμ_fin hν_fin, h1, ENNReal.toReal_one]

/-- **Unconditional data-processing inequality for sub-`σ`-algebras**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν` on `(α, m₀)`, and `hm : m ≤ m₀`,
`csiszarFDiv f (μ.trim hm) (ν.trim hm) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_trim_le {α : Type*} {m m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ m₀) :
    @csiszarFDiv α m f (μ.trim hm) (ν.trim hm) ≤ csiszarFDiv f μ ν := by
  set ξ : @Measure α m₀ := μ + ν
  have hμξ : μ ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have htrim_add : @HAdd.hAdd (@Measure α m) (@Measure α m) (@Measure α m) _
      (μ.trim hm) (ν.trim hm) = ξ.trim hm := by
    refine @Measure.ext α m _ _ fun s hs ↦ ?_
    rw [FunLike.coe_add, Pi.add_apply, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      trim_measurableSet_eq hm hs, FunLike.coe_add, Pi.add_apply]
  have : @IsFiniteMeasure α m (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top μ _⟩
  have : @IsFiniteMeasure α m (ν.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top ν _⟩
  have : @SigmaFinite α m (ξ.trim hm) := by infer_instance
  set R : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  have hsum : ∀ᵐ x ∂ξ, R x + (ν.rnDeriv ξ x).toReal = 1 := rnDeriv_add_toReal_sum_eq_one μ ν
  have hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1 :=
    hsum.mono fun x hx ↦ by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv ξ x)]
  have hsum_trim : ∀ᵐ x ∂(ξ.trim hm),
      (@Measure.rnDeriv α m (μ.trim hm) (ξ.trim hm) x).toReal +
        (@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal = 1 := by
    simpa [htrim_add] using @rnDeriv_add_toReal_sum_eq_one α m (μ.trim hm) (ν.trim hm) _ _
  have hcongr_trim :
      (fun x ↦ csiszarPerspective f
        ((@Measure.rnDeriv α m (μ.trim hm) (ξ.trim hm) x).toReal)
        ((@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal)) =ᵐ[ξ.trim hm]
      fun x ↦ csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x) := by
    filter_upwards [toReal_rnDeriv_trim hm hμξ, hsum_trim] with x hx hxs
    have hq : (@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal = 1 - ξ[R | m] x := by
      linarith
    rw [hx, hq]
  have hmeas_m : Measurable[m] (fun x ↦ csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x)) :=
    (measurable_csiszarPerspective hf).comp
      (stronglyMeasurable_condExp.measurable.prodMk
        (measurable_const.sub stronglyMeasurable_condExp.measurable))
  have hcongr_full :
      (fun x ↦ csiszarPerspective f (R x) ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ]
      fun x ↦ csiszarPerspective f (R x) (1 - R x) := by
    filter_upwards [hsum] with x hx
    rw [show (ν.rnDeriv ξ x).toReal = 1 - R x by linarith]
  rw [@csiszarFDiv_eq_lintegral_add α m f hf (μ.trim hm) (ν.trim hm), htrim_add,
    lintegral_congr_ae hcongr_trim, lintegral_trim hm hmeas_m,
    csiszarFDiv_eq_lintegral_add hf μ ν, lintegral_congr_ae hcongr_full]
  exact lintegral_csiszarPerspective_condExp_le hm hf hf1 Measure.integrable_toReal_rnDeriv
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hR_le1

/-- **Unconditional data-processing inequality for measurable maps**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν`, and measurable `g : α → β`,
`csiszarFDiv f (μ.map g) (ν.map g) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    csiszarFDiv f (μ.map g) (ν.map g) ≤ csiszarFDiv f μ ν := by
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hmap_add : μ.map g + ν.map g = ξ.map g := (Measure.map_add μ ν hg).symm
  set R : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  have hsum : ∀ᵐ x ∂ξ, R x + (ν.rnDeriv ξ x).toReal = 1 := rnDeriv_add_toReal_sum_eq_one μ ν
  have hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1 :=
    hsum.mono fun x hx ↦ by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv ξ x)]
  have hmeas_map : Measurable (fun y ↦ csiszarPerspective f
      (((μ.map g).rnDeriv (ξ.map g) y).toReal)
      (((ν.map g).rnDeriv (ξ.map g) y).toReal)) :=
    (measurable_csiszarPerspective hf).comp
      ((((μ.map g).measurable_rnDeriv (ξ.map g)).ennreal_toReal).prodMk
        (((ν.map g).measurable_rnDeriv (ξ.map g)).ennreal_toReal))
  have hsum_map : ∀ᵐ x ∂ξ,
      ((μ.map g).rnDeriv (ξ.map g) (g x)).toReal +
        ((ν.map g).rnDeriv (ξ.map g) (g x)).toReal = 1 := by
    have hae_y : ∀ᵐ y ∂(ξ.map g),
        ((μ.map g).rnDeriv (ξ.map g) y).toReal +
          ((ν.map g).rnDeriv (ξ.map g) y).toReal = 1 := by
      simpa [hmap_add] using rnDeriv_add_toReal_sum_eq_one (μ.map g) (ν.map g)
    exact ae_of_ae_map hg.aemeasurable hae_y
  have hcongr_map :
      (fun x ↦ csiszarPerspective f
        (((μ.map g).rnDeriv (ξ.map g) (g x)).toReal)
        (((ν.map g).rnDeriv (ξ.map g) (g x)).toReal)) =ᵐ[ξ]
      fun x ↦ csiszarPerspective f
        (ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x)
        (1 - ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x) := by
    filter_upwards [toReal_rnDeriv_map hμξ hg, hsum_map] with x hx hxs
    have hq : ((ν.map g).rnDeriv (ξ.map g) (g x)).toReal =
        1 - ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x := by
      dsimp only [R]; linarith
    dsimp only [R] at hx ⊢
    rw [hx, hq]
  have hcongr_full :
      (fun x ↦ csiszarPerspective f (R x) ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ]
      fun x ↦ csiszarPerspective f (R x) (1 - R x) := by
    filter_upwards [hsum] with x hx
    rw [show (ν.rnDeriv ξ x).toReal = 1 - R x by linarith]
  rw [csiszarFDiv_eq_lintegral_add hf (μ.map g) (ν.map g), hmap_add,
    lintegral_map hmeas_map hg, lintegral_congr_ae hcongr_map,
    csiszarFDiv_eq_lintegral_add hf μ ν, lintegral_congr_ae hcongr_full]
  exact lintegral_csiszarPerspective_condExp_le hg.comap_le hf hf1
    Measure.integrable_toReal_rnDeriv (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hR_le1

/-- **Markov-kernel isometric dilation**: for `f` convex on `(0, ∞)`, finite measures `μ, ν`, and
Markov kernel `κ`, `csiszarFDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_compProd_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    csiszarFDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = csiszarFDiv f μ ν := by
  set ξ := μ + ν
  set Ξ := ξ ⊗ₘ κ
  have hΞ_eq : (μ ⊗ₘ κ) + (ν ⊗ₘ κ) = Ξ := (Measure.compProd_add_left μ ν κ).symm
  have hmeas : Measurable (fun a ↦ csiszarPerspective f
      ((μ.rnDeriv ξ a).toReal) ((ν.rnDeriv ξ a).toReal)) :=
    (measurable_csiszarPerspective hf).comp
      (((μ.measurable_rnDeriv ξ).ennreal_toReal).prodMk
        ((ν.measurable_rnDeriv ξ).ennreal_toReal))
  have hcongr : (fun z : α × β ↦ csiszarPerspective f
      (((μ ⊗ₘ κ).rnDeriv Ξ z).toReal) (((ν ⊗ₘ κ).rnDeriv Ξ z).toReal)) =ᵐ[Ξ]
      fun z : α × β ↦ csiszarPerspective f
        ((μ.rnDeriv ξ z.1).toReal) ((ν.rnDeriv ξ z.1).toReal) := by
    filter_upwards [rnDeriv_measure_compProd_left μ ξ κ,
      rnDeriv_measure_compProd_left ν ξ κ] with z hzμ hzν
    rw [hzμ, hzν]
  rw [csiszarFDiv_eq_lintegral_add hf (μ ⊗ₘ κ) (ν ⊗ₘ κ), hΞ_eq, lintegral_congr_ae hcongr,
    ← lintegral_map hmeas measurable_fst, show Ξ.map Prod.fst = ξ from Measure.fst_compProd ξ κ,
    ← csiszarFDiv_eq_lintegral_add hf μ ν]

/-- **Product-measure right invariance**: for `f` convex on `(0, ∞)`, finite measures `μ, ν`, and
any probability measure `ρ`, `csiszarFDiv f (μ.prod ρ) (ν.prod ρ) = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ρ : Measure β) [IsProbabilityMeasure ρ] :
    csiszarFDiv f (μ.prod ρ) (ν.prod ρ) = csiszarFDiv f μ ν := by
  rw [← Measure.compProd_const, ← Measure.compProd_const,
    csiszarFDiv_compProd_left hf μ ν (Kernel.const α ρ)]

/-- **Unconditional data-processing inequality for Markov kernels**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν`, and Markov kernel `κ`,
`csiszarFDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_comp_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    csiszarFDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ csiszarFDiv f μ ν := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν κ, Measure.snd, Measure.snd]
  exact (csiszarFDiv_map_le hf hf1 (μ ⊗ₘ κ) (ν ⊗ₘ κ) measurable_snd).trans_eq
    (csiszarFDiv_compProd_left hf μ ν κ)

/-- **Blackwell mutual-kernel invariance**: if Markov kernels `κ₁` and `κ₂` map `(μ, ν)` to
`(μ', ν')` and `(μ', ν')` back to `(μ, ν)`, then `csiszarFDiv f μ' ν' = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_eq_of_mutual_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {μ' ν' : Measure β} [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    {κ₁ : Kernel α β} [IsMarkovKernel κ₁] {κ₂ : Kernel β α} [IsMarkovKernel κ₂]
    (hμ₁ : κ₁ ∘ₘ μ = μ') (hν₁ : κ₁ ∘ₘ ν = ν')
    (hμ₂ : κ₂ ∘ₘ μ' = μ) (hν₂ : κ₂ ∘ₘ ν' = ν) :
    csiszarFDiv f μ' ν' = csiszarFDiv f μ ν :=
  le_antisymm (hμ₁ ▸ hν₁ ▸ csiszarFDiv_comp_right_le hf hf1 μ ν κ₁)
    (hμ₂ ▸ hν₂ ▸ csiszarFDiv_comp_right_le hf hf1 μ' ν' κ₂)

/-- **Measurability of fiberwise Csiszár $f$-divergences**: when `(α, β)` satisfies
`CountableOrCountablyGenerated α β` and `f` is convex on `(0, ∞)`, `a ↦ csiszarFDiv f (κ a) (η a)`
is measurable for any finite kernels `κ, η : Kernel α β`. -/
@[fun_prop]
theorem measurable_csiszarFDiv_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable (fun a ↦ csiszarFDiv f (κ a) (η a)) := by
  have h1 : Measurable (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) := by
    have heq : (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) =
        fun a ↦ ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂(η a) := by
      ext a
      refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]
    rw [heq]
    exact (((measurable_fDivIntegrand hf).comp
      (Kernel.measurable_rnDeriv κ η).ennreal_toReal).lintegral_kernel_prod_right')
  have h2 : Measurable (fun a ↦ fDivRecession f * ((κ a).singularPart (η a)) Set.univ) := by
    simp_rw [← Kernel.singularPart_eq_singularPart_measure]
    exact ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ).const_mul _
  simp_rw [csiszarFDiv_def]
  exact h1.add h2

/-- **Conditional / prior-mixture decomposition of Csiszár $f$-divergence**: for finite measure
`μ` on `α` and finite kernels `κ, η : Kernel α β` under `CountableOrCountablyGenerated α β`,
`csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, csiszarFDiv f (κ a) (η a) ∂μ`. -/
theorem csiszarFDiv_compProd_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, csiszarFDiv f (κ a) (η a) ∂μ := by
  have hm_int : Measurable (fun p : α × β ↦ fDivIntegrand f (κ.rnDeriv η p.1 p.2).toReal) :=
    (measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal
  have hint_ac : ∫⁻ p, fDivIntegrand f (((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) =
      ∫⁻ a, (∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) ∂μ := by
    rw [lintegral_congr_ae ((rnDeriv_measure_compProd_right μ κ η).mono fun p hp ↦ by rw [hp]),
      Measure.lintegral_compProd hm_int]
    refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
    rw [hb]
  have hsing_decomp : μ ⊗ₘ κ =
      μ ⊗ₘ κ.singularPart η + (μ ⊗ₘ η).withDensity (fun p ↦ κ.rnDeriv η p.1 p.2) := by
    conv_lhs => rw [← Kernel.rnDeriv_add_singularPart κ η]
    rw [Measure.compProd_add_right, add_comm,
      Measure.compProd_withDensity (Kernel.measurable_rnDeriv κ η)]
  have hsing_perp : μ ⊗ₘ κ.singularPart η ⟂ₘ μ ⊗ₘ η :=
    Measure.MutuallySingular.compProd_of_right μ μ
      (.of_forall <| Kernel.mutuallySingular_singularPart κ η)
  have hsing_eq : (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) = μ ⊗ₘ κ.singularPart η :=
    (Measure.eq_singularPart (Kernel.measurable_rnDeriv κ η) hsing_perp hsing_decomp).symm
  have hint_sing : fDivRecession f * ((μ ⊗ₘ κ).singularPart (μ ⊗ₘ η)) Set.univ =
      ∫⁻ a, fDivRecession f * ((κ a).singularPart (η a)) Set.univ ∂μ := by
    rw [hsing_eq, Measure.compProd_apply MeasurableSet.univ]
    simp only [preimage_univ]
    rw [← lintegral_const_mul _ ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ)]
    refine lintegral_congr fun a ↦ ?_
    simp [Kernel.singularPart_eq_singularPart_measure]
  have hm_a1 :
      Measurable (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) := by
    have heq : (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) =
        fun a ↦ ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂(η a) := by
      ext a; refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]
    rw [heq]; exact hm_int.lintegral_kernel_prod_right'
  rw [csiszarFDiv_def, hint_ac, hint_sing, ← lintegral_add_left hm_a1]
  exact lintegral_congr fun _ ↦ (csiszarFDiv_def _ _ _).symm

/-- **Prior-mixture decomposition against a constant reference measure**: for finite measure `μ` on
`α`, finite kernel `κ : Kernel α β`, and finite measure `Q` on `β` under
`CountableOrCountablyGenerated α β`,
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, csiszarFDiv f (κ a) Q ∂μ`. -/
theorem csiszarFDiv_compProd_const_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsFiniteKernel κ] (Q : Measure β) [IsFiniteMeasure Q] :
    csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, csiszarFDiv f (κ a) Q ∂μ := by
  rw [← Measure.compProd_const, csiszarFDiv_compProd_right hf μ κ (Kernel.const α Q)]
  simp

end DataProcessing

/-! ### Non-absolutely-continuous Bernoulli witnesses on `Bool` -/

section Witnesses

/-- **Finite Csiszár reverse-KL witness without absolute continuity on `Bool`**: for
`P = Ber(true, false, 1 / 2)` and `Q = Ber(true, false, 1) = Measure.dirac true`, one has
`¬ P ≪ Q`, `fDiv (fun t ↦ -Real.log t) P Q = ⊤`, whereas
`csiszarFDiv (fun t ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2)` is strictly positive and
finite. -/
theorem csiszarFDiv_neg_log_bernoulli_half_one :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false 1
    Q = Measure.dirac true ∧
      ¬ P ≪ Q ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) ∧
      0 < csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q < ⊤ := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false 1
  have hQ_dirac : Q = Measure.dirac true := bernoulliMeasure_one true false
  have hQ_false : Q {false} = 0 := by
    rw [hQ_dirac, Measure.dirac_apply' _ (measurableSet_singleton false)]; simp
  have hP_false : P {false} ≠ 0 := by
    have hreal : P.real {false} = 1 / 2 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) rfl]
      norm_num [p]
    rw [← ofReal_measureReal (μ := P) (s := {false}), hreal]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hnot_ac : ¬ P ≪ Q := fun hac ↦ hP_false (hac hQ_false)
  have hkl : csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) := by
    rw [csiszarFDiv_neg_log P Q, ← binaryKL_def 1 p, binaryKL_one_left (by norm_num [p])]
    congr 1
    change -Real.log (1 / 2 : ℝ) = Real.log 2
    rw [one_div, Real.log_inv, neg_neg]
  have hpos : 0 < csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q := by
    rw [hkl]
    exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hlt : csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q < ⊤ := by
    rw [hkl]
    exact ENNReal.ofReal_lt_top
  exact ⟨hQ_dirac, hnot_ac, fDiv_of_not_ac _ hnot_ac, hkl, hpos, hlt⟩

/-- **Existential non-vacuity witness on `Bool`**: there exist Bernoulli probability measures
`P` and `Q` on `Bool` with `¬ P ≪ Q` such that `fDiv (fun t ↦ -Real.log t) P Q = ⊤` while
`0 < csiszarFDiv (fun t ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) < ⊤`. -/
theorem exists_bool_not_ac_csiszarFDiv_pos_lt_top :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ¬ P ≪ Q ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) ∧
      0 < csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q < ⊤ := by
  obtain ⟨_, hnot_ac, hfDiv, hcs, hpos, hlt⟩ := csiszarFDiv_neg_log_bernoulli_half_one
  exact ⟨_, _, inferInstance, inferInstance, hnot_ac, hfDiv, hcs, hpos, hlt⟩

end Witnesses

end InformationTheory
