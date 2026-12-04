module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Planar Thin-Plate Spline Kernel and Biharmonic Fundamental Solution

Develops the planar thin-plate spline kernel `thinPlateKernel x y = ‖x - y‖² log ‖x - y‖`, its
classical second directional derivative kernel `thinPlateSecondDeriv`, local integrability of the
singular Hessian kernel, and the distributional identities:

* `RadialBasis.thinPlateKernel`, `RadialBasis.thinPlateKernel_def`,
  `RadialBasis.thinPlateKernel_eq_norm_sq_mul_log`, `RadialBasis.thinPlateKernel_symm`,
  `RadialBasis.thinPlateKernel_self`, `RadialBasis.continuous_thinPlateKernel`,
  `RadialBasis.continuous_thinPlateKernel_left`, `RadialBasis.contDiffAt_thinPlateKernel`.
* `RadialBasis.thinPlateSecondDeriv`, `RadialBasis.thinPlateSecondDeriv_def`,
  `RadialBasis.abs_thinPlateSecondDeriv_le`, `RadialBasis.measurable_thinPlateSecondDeriv`,
  `RadialBasis.locallyIntegrable_thinPlateSecondDeriv`.
* `RadialBasis.integral_biharmonic_mul_thinPlateKernel`: planar fundamental solution
  `∫ z, Δ (Δ φ) z * thinPlateKernel z a = 8 * Real.pi * φ a`.
* `RadialBasis.integral_lineDerivOp_thinPlateKernel`: weak second directional derivatives
  `∫ z, ∂_v ∂_w φ z * thinPlateKernel z a = ∫ z, φ z * thinPlateSecondDeriv v w (z - a)`.
-/

public section

noncomputable section

namespace RadialBasis

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Laplacian Real

section Basic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The planar thin-plate spline kernel `K(x, y) = ‖x - y‖² log ‖x - y‖`, defined as
`signedPolyharmonicKernel 2 x y`. -/
def thinPlateKernel (x y : E) : ℝ := signedPolyharmonicKernel 2 x y

/-- Definitional formula for `RadialBasis.thinPlateKernel`. -/
theorem thinPlateKernel_def (x y : E) :
    thinPlateKernel x y = signedPolyharmonicKernel 2 x y := by rfl

/-- Explicit logarithmic formula `thinPlateKernel x y = ‖x - y‖² log ‖x - y‖`. -/
theorem thinPlateKernel_eq_norm_sq_mul_log (x y : E) :
    thinPlateKernel x y = ‖x - y‖ ^ 2 * Real.log ‖x - y‖ := by
  simp [thinPlateKernel_def, signedPolyharmonicKernel_def, polyharmonicKernel_def]

/-- Symmetry of `RadialBasis.thinPlateKernel`. -/
theorem thinPlateKernel_symm (x y : E) : thinPlateKernel x y = thinPlateKernel y x :=
  signedPolyharmonicKernel_symm 2 x y

/-- Diagonal vanishing of `RadialBasis.thinPlateKernel`. -/
@[simp, grind =]
theorem thinPlateKernel_self (x : E) : thinPlateKernel x x = 0 :=
  signedPolyharmonicKernel_self (by norm_num) x

/-- Joint continuity of `RadialBasis.thinPlateKernel` on `E × E`. -/
theorem continuous_thinPlateKernel :
    Continuous (Function.uncurry (thinPlateKernel (E := E))) :=
  continuous_signedPolyharmonicKernel (by norm_num)

/-- Continuity of `z ↦ thinPlateKernel z a` for fixed `a : E`. -/
theorem continuous_thinPlateKernel_left (a : E) :
    Continuous (fun z : E ↦ thinPlateKernel z a) :=
  continuous_thinPlateKernel.comp (continuous_id.prodMk continuous_const)

private def regTps (t : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (‖x‖ ^ 2 + t) * Real.log (‖x‖ ^ 2 + t)

private lemma regTps_zero (x : E) : regTps 0 x = thinPlateKernel x 0 := by
  simp only [regTps, add_zero, thinPlateKernel_eq_norm_sq_mul_log, sub_zero, Real.log_pow]; ring

private lemma continuous_uncurry_regTps : Continuous (fun p : ℝ × E ↦ regTps p.1 p.2) := by
  have h : (fun p : ℝ × E ↦ regTps p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * ((‖p.2‖ ^ 2 + p.1) * Real.log (‖p.2‖ ^ 2 + p.1)) :=
    funext fun p ↦ by simp only [regTps]; ring
  exact h ▸ continuous_const.mul (Real.continuous_mul_log.comp
    (((continuous_norm.comp continuous_snd).pow 2).add continuous_fst))

private lemma abs_log_norm_sq_add_le {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.log (r + t)| ≤ |Real.log r| + Real.log (r + 1) := by
  rcases le_total 1 (r + t) with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_log (by linarith) (by linarith : r + t ≤ r + 1), abs_nonneg (Real.log r)]
  · rw [abs_of_nonpos (Real.log_nonpos (by linarith) h)]
    linarith [Real.log_le_log hr (by linarith : r ≤ r + t),
      Real.log_nonneg (by linarith : 1 ≤ r + 1), neg_le_abs (Real.log r)]

private lemma abs_regTps_le_of_compact {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, |regTps t z| ≤ M := by
  rcases ((Icc (0 : ℝ) 1) ×ˢ K).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun t ht z hz ↦ absurd (Set.mk_mem_prod ht hz) (hemp ▸ Set.notMem_empty _)⟩
  obtain ⟨p₀, -, hp₀⟩ := (isCompact_Icc.prod hK).exists_isMaxOn hne
    continuous_uncurry_regTps.abs.continuousOn
  exact ⟨|regTps p₀.1 p₀.2|, abs_nonneg _, fun t ht z hz ↦ hp₀ (Set.mk_mem_prod ht hz)⟩

end Basic

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off-diagonal `C^n` regularity of `z ↦ thinPlateKernel z y` at every `x ≠ y`. -/
theorem contDiffAt_thinPlateKernel (n : WithTop ℕ∞) {x y : E} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z ↦ thinPlateKernel z y) x :=
  contDiffAt_signedPolyharmonicKernel 2 n hxy

/-- The classical second directional derivative kernel of `‖x‖² log ‖x‖` along `v, w : E`
(vanishing at `0` for the rational term). -/
def thinPlateSecondDeriv (v w x : E) : ℝ :=
  ⟪v, w⟫_ℝ * (Real.log (‖x‖ ^ 2) + 1) + 2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / ‖x‖ ^ 2

/-- Definitional formula for `RadialBasis.thinPlateSecondDeriv`. -/
theorem thinPlateSecondDeriv_def (v w x : E) :
    thinPlateSecondDeriv v w x =
      ⟪v, w⟫_ℝ * (Real.log (‖x‖ ^ 2) + 1) + 2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / ‖x‖ ^ 2 := by rfl

/-- Pointwise growth bound `|thinPlateSecondDeriv v w x| ≤ ‖v‖ ‖w‖ (2 |log ‖x‖| + 3)`. -/
theorem abs_thinPlateSecondDeriv_le (v w x : E) :
    |thinPlateSecondDeriv v w x| ≤ ‖v‖ * ‖w‖ * (2 * |Real.log ‖x‖| + 3) := by
  have h1 : |⟪v, w⟫_ℝ * (Real.log (‖x‖ ^ 2) + 1)| ≤ ‖v‖ * ‖w‖ * (2 * |Real.log ‖x‖| + 1) := by
    rw [abs_mul, Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul (abs_real_inner_le_norm v w)
      ((abs_add_le _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_one]))
      (abs_nonneg _) (by positivity)
  have h2 : |2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / ‖x‖ ^ 2| ≤ 2 * (‖v‖ * ‖w‖) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [inner_zero_left, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, abs_zero]
      positivity
    have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos, abs_mul, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * |⟪x, v⟫_ℝ| * |⟪x, w⟫_ℝ|
        ≤ 2 * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
          gcongr; exacts [abs_real_inner_le_norm x v, abs_real_inner_le_norm x w]
      _ = 2 * (‖v‖ * ‖w‖) * ‖x‖ ^ 2 := by ring
  exact (abs_add_le _ _).trans (by linarith)

private lemma contDiff_regTps {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (regTps (E := E) t) :=
  (contDiff_const.mul ((contDiff_norm_sq ℝ).add contDiff_const)).mul
    (((contDiff_norm_sq ℝ).add contDiff_const).log fun _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne')

private lemma fderiv_regTps_apply {t : ℝ} (ht : 0 < t) (x w : E) :
    fderiv ℝ (regTps t) x w = (Real.log (‖x‖ ^ 2 + t) + 1) * ⟪x, w⟫_ℝ := by
  have hpos : 0 < ‖x‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  have hF : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u * Real.log u)
      ((1 / 2 : ℝ) * (Real.log (‖x‖ ^ 2 + t) + 1)) (‖x‖ ^ 2 + t) :=
    (((hasDerivAt_id _).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hpos.ne')).congr_deriv
      (by simp; field_simp [hpos.ne'])
  rw [show regTps (E := E) t =
      (fun u : ℝ ↦ (1 / 2 : ℝ) * u * Real.log u) ∘ (fun y : E ↦ ‖y‖ ^ 2 + t) from rfl,
    (hF.comp_hasFDerivAt x ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const t)).fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]; ring

private lemma fderiv_fderiv_regTps_apply {t : ℝ} (ht : 0 < t) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (regTps t) y w) x v =
      ⟪v, w⟫_ℝ * (Real.log (‖x‖ ^ 2 + t) + 1) + 2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / (‖x‖ ^ 2 + t) := by
  simp_rw [fderiv_regTps_apply ht]
  have hpos : 0 < ‖x‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  have hlog : HasFDerivAt (fun y : E ↦ Real.log (‖y‖ ^ 2 + t) + 1)
      ((‖x‖ ^ 2 + t)⁻¹ • (2 • innerSL ℝ x)) x := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const t)).add_const 1
  rw [show (fun y : E ↦ (Real.log (‖y‖ ^ 2 + t) + 1) * ⟪y, w⟫_ℝ) =
      (fun y : E ↦ Real.log (‖y‖ ^ 2 + t) + 1) * ((innerSL ℝ).flip w) from rfl,
    (hlog.mul ((innerSL ℝ).flip w).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    ContinuousLinearMap.flip_apply, real_inner_comm w v]; ring

/-- Borel measurability of `thinPlateSecondDeriv v w`. -/
theorem measurable_thinPlateSecondDeriv [MeasurableSpace E] [BorelSpace E] (v w : E) :
    Measurable (thinPlateSecondDeriv v w) := by
  unfold thinPlateSecondDeriv; fun_prop

end Smooth

section FundamentalSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cont_fderiv2_apply {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w : E) :
    Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v) :=
  (((hf.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

private lemma integral_fderiv_fderiv_mul_eq {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (v w : E) :
    ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v * g x =
      ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hfcw := hfc.fderiv_apply (𝕜 := ℝ) w
  have hp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (((cont_fderiv2_apply hf v w).mul hg.continuous).integrable_of_hasCompactSupport
      (hfcw.fderiv_apply (𝕜 := ℝ) v).mul_right)
    (((hf1.continuous.clm_apply continuous_const).mul
      (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport hfcw.mul_right)
    (((hf1.continuous.clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hfcw.mul_right) (fun x _ ↦ (hf1.clm_apply contDiff_const).differentiable one_ne_zero x)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
  have hp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := fun y ↦ fderiv ℝ g y v) (v := w)
    (((hf1.continuous.clm_apply continuous_const).mul
      (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport hfcw.mul_right)
    ((hf.continuous.mul (cont_fderiv2_apply hg w v)).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfc.mul_right)
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ (hg1.clm_apply contDiff_const).differentiable one_ne_zero x)
  have hp1' : ∫ x, fderiv ℝ f x w * fderiv ℝ g x v =
      -∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v * g x := by
    simpa only [mul_comm] using hp1
  linarith [hp1', hp2]

private lemma integral_laplacian_mul_eq_integral_mul_laplacian {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ x, Δ f x * g x = ∫ x, f x * Δ g x := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero _),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hg.fderiv_right (by norm_num)).differentiable one_ne_zero _),
    Finset.sum_mul, Finset.mul_sum]
  have hi₁ : ∀ i ∈ Finset.univ, Integrable (fun x : E ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * g x) volume := fun i _ ↦
    ((cont_fderiv2_apply hf (b i) (b i)).mul hg.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i)).mul_right
  have hi₂ : ∀ i ∈ Finset.univ, Integrable (fun x : E ↦
      f x * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) volume := fun i _ ↦
    (hf.continuous.mul (cont_fderiv2_apply hg (b i) (b i))).integrable_of_hasCompactSupport
      hfc.mul_right
  rw [integral_finsetSum Finset.univ hi₁, integral_finsetSum Finset.univ hi₂]
  exact Finset.sum_congr rfl fun i _ ↦ integral_fderiv_fderiv_mul_eq hf hfc hg (b i) (b i)

private lemma tendsto_integral_mul_regTps {g : E → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun t : ℝ ↦ ∫ z, g z * regTps t z) (𝓝[>] 0)
      (𝓝 (∫ z, g z * thinPlateKernel z 0)) := by
  obtain ⟨M, -, hM⟩ := abs_regTps_le_of_compact (E := E) hgc
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * |g z|)
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      (hg.mul (contDiff_regTps ht).continuous).aestronglyMeasurable)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ tsupport g
      · rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩ z hz) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hz])
    ((hg.abs.integrable_of_hasCompactSupport hgc.abs).const_mul M) (ae_of_all _ fun z ↦ ?_)
  have hlim : Tendsto (fun t : ℝ ↦ regTps t z) (𝓝 (0 : ℝ)) (𝓝 (regTps 0 z)) :=
    (continuous_uncurry_regTps.comp
      ((continuous_id : Continuous fun t : ℝ ↦ t).prodMk continuous_const)).continuousAt.tendsto
  simpa [regTps_zero] using (hlim.mono_left nhdsWithin_le_nhds).const_mul (g z)

private lemma locallyIntegrable_abs_log_norm :
    LocallyIntegrable (fun z : E ↦ |Real.log ‖z‖|) volume := fun z ↦ by
  simpa [Real.norm_eq_abs] using (TauCeti.locallyIntegrable_log_norm (E := E) (μ := volume) z).norm

private lemma integrable_abs_mul_log_add {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (C₀ C₁ C₂ : ℝ) :
    Integrable (fun z : E ↦ |g z| * (C₀ * |Real.log ‖z‖| + C₁ * Real.log (‖z‖ ^ 2 + 1) + C₂)) := by
  have h1 : Integrable (fun z : E ↦ |g z| * (C₀ * |Real.log ‖z‖|)) := by
    simpa [smul_eq_mul] using ((locallyIntegrable_abs_log_norm (E := E)).smul C₀
      ).integrable_smul_left_of_hasCompactSupport hg.abs hgc.abs
  have hlogc : Continuous fun z : E ↦ Real.log (‖z‖ ^ 2 + 1) :=
    ((continuous_norm.pow 2).add continuous_const).log fun z ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  have h2 : Integrable (fun z : E ↦ |g z| * (C₁ * Real.log (‖z‖ ^ 2 + 1) + C₂)) :=
    (hg.abs.mul ((continuous_const.mul hlogc).add continuous_const)).integrable_of_hasCompactSupport
      hgc.abs.mul_right
  exact (h1.add h2).congr (.of_forall fun z ↦ by dsimp only [Pi.add_apply]; ring)

private lemma tendsto_integral_mul_fderiv_fderiv_regTps [Nontrivial E] {ψ : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (v w : E) :
    Tendsto (fun t : ℝ ↦ ∫ z, ψ z * fderiv ℝ (fun y ↦ fderiv ℝ (regTps t) y v) z w)
      (𝓝[>] 0) (𝓝 (∫ z, ψ z * thinPlateSecondDeriv v w z)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      (hψ.mul (cont_fderiv2_apply ((contDiff_regTps ht).of_le
        (by norm_num)) w v)).aestronglyMeasurable)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with z (hz : z ≠ 0)
      rw [Real.norm_eq_abs, abs_mul, fderiv_fderiv_regTps_apply ht.1]
      have hlog := abs_log_norm_sq_add_le (pow_pos (norm_pos_iff.2 hz) 2) ht.1.le ht.2
      rw [Real.log_pow, abs_mul, Nat.cast_ofNat, show |(2 : ℝ)| = 2 by norm_num] at hlog
      have h1 : |⟪w, v⟫_ℝ * (Real.log (‖z‖ ^ 2 + t) + 1)| ≤
          ‖v‖ * ‖w‖ * (2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1) + 1) := by
        rw [abs_mul]; exact mul_le_mul ((abs_real_inner_le_norm w v).trans_eq (mul_comm _ _))
          ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) (abs_nonneg _) (by positivity)
      have h2 : |2 * ⟪z, w⟫_ℝ * ⟪z, v⟫_ℝ / (‖z‖ ^ 2 + t)| ≤ 2 * (‖v‖ * ‖w‖) := by
        have hpos : 0 < ‖z‖ ^ 2 + t := by linarith [ht.1, sq_nonneg ‖z‖]
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_mul,
          show |(2 : ℝ)| = 2 by norm_num]
        calc 2 * |⟪z, w⟫_ℝ| * |⟪z, v⟫_ℝ|
            ≤ 2 * (‖z‖ * ‖w‖) * (‖z‖ * ‖v‖) := by
              gcongr; exacts [abs_real_inner_le_norm z w, abs_real_inner_le_norm z v]
          _ = 2 * (‖v‖ * ‖w‖) * ‖z‖ ^ 2 := by ring
          _ ≤ 2 * (‖v‖ * ‖w‖) * (‖z‖ ^ 2 + t) := by gcongr; linarith [ht.1]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
        (abs_nonneg _)).trans_eq (by ring))
    (integrable_abs_mul_log_add hψ hψc (‖v‖ * ‖w‖ * 2) (‖v‖ * ‖w‖) (3 * (‖v‖ * ‖w‖))) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with z (hz : z ≠ 0)
  have hz0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have hadd : Tendsto (fun t : ℝ ↦ ‖z‖ ^ 2 + t) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := ‖z‖ ^ 2)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  rw [show thinPlateSecondDeriv v w z =
      ⟪w, v⟫_ℝ * (Real.log (‖z‖ ^ 2) + 1) + 2 * ⟪z, w⟫_ℝ * ⟪z, v⟫_ℝ / ‖z‖ ^ 2 by
    simp only [thinPlateSecondDeriv_def, real_inner_comm w v]; ring]
  exact ((((((Real.continuousAt_log hz0).tendsto.comp hadd).add
    (tendsto_const_nhds (x := (1 : ℝ)))).const_mul ⟪w, v⟫_ℝ).add
      (tendsto_const_nhds.div hadd hz0)).congr'
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      (fderiv_fderiv_regTps_apply ht z w v).symm)).const_mul (ψ z)

/-- Local integrability of `thinPlateSecondDeriv v w` with respect to Lebesgue measure. -/
theorem locallyIntegrable_thinPlateSecondDeriv (v w : E) :
    LocallyIntegrable (thinPlateSecondDeriv v w) volume := by
  have hbd : LocallyIntegrable (fun x : E ↦ ‖v‖ * ‖w‖ * (2 * |Real.log ‖x‖| + 3)) volume :=
    ((((locallyIntegrable_abs_log_norm (E := E)).smul (2 : ℝ)).add
      (locallyIntegrable_const 3)).smul (‖v‖ * ‖w‖)).congr
        (.of_forall fun x ↦ by simp [Pi.add_apply, smul_eq_mul])
  exact hbd.mono (measurable_thinPlateSecondDeriv v w).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖v‖ * ‖w‖ * (2 * |Real.log ‖x‖| + 3))]
      exact abs_thinPlateSecondDeriv_le v w x)

private lemma integral_biharmonic_mul_thinPlateKernel_complex_zero {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ z : ℂ, Δ (Δ φ) z * thinPlateKernel z 0 = 8 * Real.pi * φ 0 := by
  have hΔφ_cd : ContDiff ℝ 2 (Δ φ) := hφ.laplacian (m := 2) (by norm_num)
  have hΔφ_c : HasCompactSupport (Δ φ) := hc.laplacian
  have hibp (t : ℝ) (ht : 0 < t) : ∫ z : ℂ, Δ (Δ φ) z * regTps t z =
      (∫ z : ℂ, Δ φ z * fderiv ℝ (fun y ↦ fderiv ℝ (regTps t) y 1) z 1) +
      (∫ z : ℂ, Δ φ z * fderiv ℝ (fun y ↦ fderiv ℝ (regTps t) y Complex.I) z Complex.I) := by
    have hK := contDiff_regTps (E := ℂ) ht
    have hint (e : ℂ) : Integrable
        (fun z : ℂ ↦ Δ φ z * fderiv ℝ (fun y ↦ fderiv ℝ (regTps t) y e) z e) :=
      (hΔφ_cd.continuous.mul
        (cont_fderiv2_apply (hK.of_le (by norm_num)) e e)).integrable_of_hasCompactSupport
        hΔφ_c.mul_right
    rw [integral_laplacian_mul_eq_integral_mul_laplacian hΔφ_cd hΔφ_c (hK.of_le (by norm_num))]
    simp_rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hK.fderiv_right (by simp)).differentiable one_ne_zero _), mul_add]
    exact integral_add (hint 1) (hint Complex.I)
  have heq := tendsto_nhds_unique
    ((tendsto_integral_mul_regTps hΔφ_cd.continuous_laplacian hΔφ_c.laplacian).congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hibp t ht))
    ((tendsto_integral_mul_fderiv_fderiv_regTps hΔφ_cd.continuous hΔφ_c (1 : ℂ) 1).add
      (tendsto_integral_mul_fderiv_fderiv_regTps hΔφ_cd.continuous hΔφ_c Complex.I Complex.I))
  have hint_tp (e : ℂ) : Integrable (fun z : ℂ ↦ Δ φ z * thinPlateSecondDeriv e e z) :=
    ((locallyIntegrable_thinPlateSecondDeriv e e).integrable_smul_left_of_hasCompactSupport
      hΔφ_cd.continuous hΔφ_c).congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
  have hae : (fun z : ℂ ↦ Δ φ z * (thinPlateSecondDeriv 1 1 z + thinPlateSecondDeriv Complex.I
      Complex.I z)) =ᵐ[volume]
      fun z : ℂ ↦ (-8 * Real.pi) * (Δ φ z * TauCeti.planarNewtonianKernel z) + 4 * Δ φ z := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z (hz : z ≠ 0)
    have hsq : ⟪z, (1 : ℂ)⟫_ℝ ^ 2 + ⟪z, Complex.I⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
      simpa [Fin.sum_univ_two] using Complex.orthonormalBasisOneI.sum_sq_inner_left z
    have hsum : thinPlateSecondDeriv 1 1 z + thinPlateSecondDeriv Complex.I Complex.I z =
        2 * Real.log (‖z‖ ^ 2) + 2 + 2 * ‖z‖ ^ 2 / ‖z‖ ^ 2 := by
      simp only [thinPlateSecondDeriv_def, real_inner_self_eq_norm_sq, norm_one, Complex.norm_I,
        one_pow]; linear_combination (2 / ‖z‖ ^ 2) * hsq
    rw [hsum, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)), Real.log_pow,
      TauCeti.planarNewtonianKernel_def]
    simp only [Nat.cast_ofNat]; field_simp [Real.pi_ne_zero]; ring
  have hA : Integrable (fun z : ℂ ↦ (-8 * Real.pi) * (Δ φ z * TauCeti.planarNewtonianKernel z))
      volume :=
    (TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub (hφ.of_le (by norm_num)) hc 0
      |>.const_mul (-8 * Real.pi)).congr (.of_forall fun _ ↦ by simp)
  have hB : Integrable (fun z : ℂ ↦ 4 * Δ φ z) volume :=
    (hΔφ_cd.continuous.integrable_of_hasCompactSupport hΔφ_c).const_mul 4
  rw [heq, ← integral_add (hint_tp 1) (hint_tp Complex.I),
    integral_congr_ae (.of_forall fun z ↦ (mul_add _ _ _).symm), integral_congr_ae hae,
    integral_add hA hB, integral_const_mul, integral_const_mul,
    TauCeti.integral_laplacian_mul_planarNewtonianKernel (hφ.of_le (by norm_num)) hc,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hφ.of_le (by norm_num)) hc]; ring

/-- **Planar biharmonic fundamental solution**: on any 2D real inner product space `E`,
`∫ z, Δ (Δ φ) z * thinPlateKernel z a = 8 * Real.pi * φ a` for every compactly supported `C⁴`
function `φ : E → ℝ`, i.e., `Δ² (‖· - a‖² log ‖· - a‖) = 8π δₐ` in the sense of
distributions. -/
theorem integral_biharmonic_mul_thinPlateKernel (hdim : Module.finrank ℝ E = 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (a : E) :
    ∫ z, Δ (Δ φ) z * thinPlateKernel z a = 8 * Real.pi * φ a := by
  let e : E ≃ₗᵢ[ℝ] ℂ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr.trans
    Complex.orthonormalBasisOneI.repr.symm
  let ψ : ℂ → ℝ := fun w ↦ φ (e.symm w + a)
  have hΔ (w : ℂ) : Δ (Δ ψ) w = Δ (Δ φ) (e.symm w + a) := by
    rw [show ψ = (fun y : E ↦ φ (y + a)) ∘ e.symm from rfl,
      TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm, TauCeti.laplacian_comp_add_right,
      TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm, TauCeti.laplacian_comp_add_right]
    rfl
  have hshift : ∫ z : E, Δ (Δ φ) z * thinPlateKernel z a =
      ∫ y : E, Δ (Δ φ) (y + a) * thinPlateKernel y 0 := by
    rw [← integral_add_right_eq_self _ a]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [thinPlateKernel_eq_norm_sq_mul_log])
  have hcomp_int : ∫ w : ℂ, Δ (Δ ψ) w * thinPlateKernel w 0 =
      ∫ y : E, Δ (Δ φ) (y + a) * thinPlateKernel y 0 := by
    simpa [hΔ, thinPlateKernel_eq_norm_sq_mul_log, e.symm.norm_map] using
      e.symm.measurePreserving.integral_comp' (f := e.symm.toMeasurableEquiv)
        (fun y : E ↦ Δ (Δ φ) (y + a) * (‖y‖ ^ 2 * Real.log ‖y‖))
  have hψ4 : ContDiff ℝ 4 ψ := hφ.comp ((e.symm.contDiff.add contDiff_const).of_le le_top)
  have hψc : HasCompactSupport ψ :=
    (hc.comp_homeomorph (Homeomorph.addRight a)).comp_homeomorph e.symm.toHomeomorph
  rw [hshift, ← hcomp_int, integral_biharmonic_mul_thinPlateKernel_complex_zero hψ4 hψc]
  simp [ψ]

/-- **Weak second directional derivatives of `thinPlateKernel`**: for any `C²` compactly
supported function `φ : E → ℝ` and any directions `v, w : E`,
`∫ z, ∂_v ∂_w φ z * thinPlateKernel z a = ∫ z, φ z * thinPlateSecondDeriv v w (z - a)`. -/
theorem integral_lineDerivOp_thinPlateKernel {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (v w a : E) :
    ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ φ y w) z v * thinPlateKernel z a =
      ∫ z, φ z * thinPlateSecondDeriv v w (z - a) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp [thinPlateSecondDeriv]
  suffices h0 : ∀ {ψ : E → ℝ}, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ ψ y w) z v * thinPlateKernel z 0 =
        ∫ z, ψ z * thinPlateSecondDeriv v w z by
    have h := h0 (ψ := fun y ↦ φ (y + a)) (hφ.comp (contDiff_id.add contDiff_const))
      (hc.comp_homeomorph (Homeomorph.addRight a))
    have hfd (z : E) : fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ φ (u + a)) y w) z v =
        fderiv ℝ (fun u ↦ fderiv ℝ φ u w) (z + a) v := by
      have h1 : (fun y : E ↦ fderiv ℝ (fun u ↦ φ (u + a)) y w) = fun y ↦ fderiv ℝ φ (y + a) w :=
        funext fun y ↦ by rw [fderiv_comp_add_right]
      have h2 : fderiv ℝ (fun y ↦ fderiv ℝ φ (y + a) w) z =
          fderiv ℝ (fun u ↦ fderiv ℝ φ u w) (z + a) :=
        fderiv_comp_add_right (f := fun u ↦ fderiv ℝ φ u w) a
      rw [h1, h2]
    simp_rw [hfd] at h
    rw [← integral_add_right_eq_self _ a,
      ← integral_add_right_eq_self (fun z ↦ φ z * thinPlateSecondDeriv v w (z - a)) a]
    simpa only [thinPlateKernel_eq_norm_sq_mul_log, add_sub_cancel_right, sub_zero] using h
  intro ψ hψ hψc
  exact tendsto_nhds_unique ((tendsto_integral_mul_regTps (cont_fderiv2_apply hψ v w)
    ((hψc.fderiv_apply (𝕜 := ℝ) w).fderiv_apply (𝕜 := ℝ) v)).congr'
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      integral_fderiv_fderiv_mul_eq hψ hψc ((contDiff_regTps ht).of_le (by norm_num)) v w))
    (tendsto_integral_mul_fderiv_fderiv_regTps hψ.continuous hψc v w)

end FundamentalSolution

end RadialBasis

end
