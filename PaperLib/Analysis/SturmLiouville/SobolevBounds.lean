module

public import PaperLib.Analysis.SturmLiouville.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted One-Dimensional Sobolev Bounds and Uniformly Local Potential Estimates

This module establishes weighted one-dimensional Sobolev $L^\infty$ interpolation inequalities,
local interval sup-norm estimates, two-sided vanishing sequences for continuous $L^2(\mathbb{R})$
functions, and relative form bounds for uniformly local $L^1$ potentials needed in the regularity
and spectral theory of three-coefficient Sturm–Liouville operators.

## Main declarations

* `MeasureTheory.SturmLiouville.exists_seq_tendsto_zero_of_memLp_two`: two-sided vanishing sequence
  in `[n, n + 1]` for continuous $L^2(\mathbb{R})$ functions.
* `MeasureTheory.SturmLiouville.norm_sq_sub_norm_sq_eq_integral`,
  `MeasureTheory.SturmLiouville.norm_sq_le_of_locallyAC_interval_inv_p`,
  `MeasureTheory.SturmLiouville.norm_sq_le_eps_of_memLp_top_interval`,
  `MeasureTheory.SturmLiouville.sSup_norm_sq_Icc_le_eps`: local interval weighted Sobolev bounds.
* `MeasureTheory.SturmLiouville.rpow_sub_rpow_le_of_locallyAC`,
  `MeasureTheory.SturmLiouville.norm_le_of_memLp_top_inv_p`,
  `MeasureTheory.SturmLiouville.memLp_top_of_memLp_top_inv_p`,
  `MeasureTheory.SturmLiouville.eLpNorm_top_le_of_memLp_top_inv_p`,
  `MeasureTheory.SturmLiouville.tendsto_cocompact_zero_of_memLp_top_inv_p`,
  `MeasureTheory.SturmLiouville.norm_le_of_memLp_eta_inv_p`,
  `MeasureTheory.SturmLiouville.memLp_top_of_memLp_eta_inv_p`,
  `MeasureTheory.SturmLiouville.eLpNorm_top_le_of_memLp_eta_inv_p`,
  `MeasureTheory.SturmLiouville.tendsto_cocompact_zero_of_memLp_eta_inv_p`,
  `MeasureTheory.SturmLiouville.exists_norm_top_sq_le_energy`: global weighted Sobolev $L^\infty$
  interpolation, vanishing at infinity, and unified energy bounds.
* `MeasureTheory.SturmLiouville.exists_ray_negPart_bound_right`,
  `MeasureTheory.SturmLiouville.exists_ray_negPart_bound_left`,
  `MeasureTheory.SturmLiouville.exists_global_negPart_form_bound`: ray and global relative form
  bounds for negative parts of uniformly local $L^1$ potentials.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace MeasureTheory.SturmLiouville

/-! ### Private Helpers -/

private lemma continuous_of_locallyAC {f : ℝ → ℂ}
    (hf : LocallyAbsolutelyContinuousOn f univ) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

private lemma intervalIntegrable_of_loc {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : LocallyIntegrable h volume) (a b : ℝ) : IntervalIntegrable h volume a b :=
  ⟨(hh.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self,
   (hh.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩

private lemma locallyIntegrable_deriv_of_locallyAC {f : ℝ → ℂ}
    (hf : LocallyAbsolutelyContinuousOn f univ) : LocallyIntegrable (deriv f) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hsub : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hxR := hR hx; rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hxR
    have : R ≤ M := (le_max_left R 0).trans (by dsimp [M]; linarith)
    exact ⟨by linarith [hxR.1], by linarith [hxR.2]⟩
  have hM : -M ≤ M := by dsimp [M]; linarith [le_max_right R 0]
  have h1 := hf.absolutelyContinuousOnInterval (-M) M
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hM).mp
    h1.intervalIntegrable_deriv_of_finiteDimensional).mono_set hsub

private lemma ofReal_integral_eq_lintegral_enorm {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (hnn : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ‖g x‖ₑ ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (.of_forall hnn)]
  exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (hnn x)).symm

private lemma eLpNorm_two_eq {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat]

private lemma ae_inv_p_le_eLpNorm_top {p : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume) :
    ∀ᵐ t ∂volume, (p t)⁻¹ ≤ (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal := by
  have hae : ∀ᵐ t ∂volume, ‖(p t)⁻¹‖ₑ ≤ eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume := by
    rw [eLpNorm_exponent_top hinv_top.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  filter_upwards [hp_pos, hae] with t ht hle
  have hpos : 0 ≤ (p t)⁻¹ := inv_nonneg.mpr ht.le
  rw [Real.eNorm_eq_ofReal hpos] at hle
  exact (ENNReal.toReal_ofReal hpos).symm.trans_le (ENNReal.toReal_mono hinv_top.eLpNorm_ne_top hle)

private lemma sqrt_p_deriv_norm_sq_ae {f : ℝ → ℂ} {p : ℝ → ℝ} (hp_pos : ∀ᵐ t ∂volume, 0 < p t) :
    (fun t ↦ ‖((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t‖ ^ 2) =ᵐ[volume]
      fun t ↦ p t * ‖deriv f t‖ ^ 2 :=
  hp_pos.mono fun _ ht ↦ by
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ht.le]

private lemma integrable_p_mul_deriv_sq_of_memLp {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    Integrable (fun t ↦ p t * ‖deriv f t‖ ^ 2) volume :=
  ((memLp_two_iff_integrable_sq_norm hpf'2.aestronglyMeasurable).mp hpf'2).congr
    (sqrt_p_deriv_norm_sq_ae hp_pos)

private lemma integral_p_deriv_sq_nonneg {f : ℝ → ℂ} {p : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) : 0 ≤ ∫ t in u..v, p t * ‖deriv f t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le huv]
  exact integral_nonneg_of_ae
    ((ae_restrict_of_ae hp_pos).mono fun _ ht ↦ mul_nonneg ht.le (sq_nonneg _))

private lemma eLpNorm_two_toReal_sq {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    ((eLpNorm g 2 volume).toReal) ^ 2 = ∫ t, ‖g t‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hnn : 0 ≤ ∫ t, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hlint : ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ t, ‖g t‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [eLpNorm_two_eq hg.aestronglyMeasurable, hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hnn, ← Real.rpow_two, ← Real.rpow_mul hnn]; norm_num

private lemma eLpNorm_sqrt_p_deriv_toReal_sq {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    ((eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal) ^ 2 =
      ∫ t, p t * ‖deriv f t‖ ^ 2 :=
  (eLpNorm_two_toReal_sq hpf'2).trans (integral_congr_ae (sqrt_p_deriv_norm_sq_ae hp_pos))

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma hasFDerivAt_complex_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have h1 : ∀ (L : ℂ →L[ℝ] ℝ), HasFDerivAt (fun w ↦ (L w) ^ 2) ((2 * L z) • L) z := fun L ↦ by
    simpa [Function.comp_def, smul_smul] using
      (hasDerivAt_pow 2 (L z)).comp_hasFDerivAt z L.hasFDerivAt
  exact ((h1 Complex.reCLM).add (h1 Complex.imCLM)).congr_of_eventuallyEq
    (.of_forall complex_norm_sq_eq)

private lemma contDiff_complex_norm_sq : ContDiff ℝ 1 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  rw [show (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ (Complex.reCLM w) ^ 2 + (Complex.imCLM w) ^ 2 from
    funext complex_norm_sq_eq]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private lemma complex_norm_sq_fderiv_apply (z v : ℂ) :
    ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) v =
      2 * (v * starRingEnd ℂ z).re := by
  change (2 * z.re) * v.re + (2 * z.im) * v.im = 2 * (v * starRingEnd ℂ z).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma tendsto_setIntegral_ray_zero {g : ℝ → ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    {s : ℝ → Set ℝ} (hg : Integrable g volume) (hs : ∀ x, MeasurableSet (s x))
    (hev : ∀ t, ∀ᶠ x in l, t ∉ s x) : Tendsto (fun x : ℝ ↦ ∫ t in s x, g t) l (𝓝 0) := by
  rw [show (fun x : ℝ ↦ ∫ t in s x, g t) = fun x : ℝ ↦ ∫ t, (s x).indicator g t from
    funext fun x ↦ (integral_indicator (hs x)).symm, ← integral_zero (μ := volume) ℝ ℝ]
  exact tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (.of_forall fun x ↦ hg.aestronglyMeasurable.indicator (hs x))
    (.of_forall fun _ ↦ .of_forall fun t ↦ norm_indicator_le_norm_self g t) hg.norm
    (.of_forall fun t ↦ tendsto_const_nhds.congr'
      ((hev t).mono fun _ hx ↦ (indicator_of_notMem hx g).symm))

private lemma eLpNorm_top_toReal_le_of_bound {f : ℝ → ℂ} {B : ℝ}
    (hf : LocallyAbsolutelyContinuousOn f univ) (hB : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B) :
    (eLpNorm f ⊤ volume).toReal ≤ B := by
  have hm := (continuous_of_locallyAC hf).aestronglyMeasurable (μ := volume)
  have hle : eLpNorm f ⊤ volume ≤ (volume : Measure ℝ) univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal B := eLpNorm_le_of_ae_bound hm (.of_forall h)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
  exact ENNReal.toReal_le_of_le_ofReal hB hle

private lemma abs_intervalIntegral_le_of_mem_Icc {g : ℝ → ℝ} {a b x y : ℝ}
    (hg_nn : ∀ t, 0 ≤ g t) (hg_int : IntervalIntegrable g volume a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |∫ t in y..x, g t| ≤ ∫ t in a..b, g t := by
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun t _ ↦ hg_nn t)]
    exact intervalIntegral.integral_mono_interval hy.1 hyx hx.2 (.of_forall hg_nn) hg_int
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun t _ ↦ hg_nn t)]
    exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2 (.of_forall hg_nn) hg_int

/-! ### 1. Continuous `L²(ℝ)` Sequences Vanishing at `±∞` -/

section VanishingSequence

/-- Every continuous $L^2(\mathbb{R})$ function $f \colon \mathbb{R} \to \mathbb{C}$ admits a
two-sided sequence $(x_n)_{n \in \mathbb{Z}}$ with $x_n \in [n, n + 1]$ for all $n \in \mathbb{Z}$,
$x_n \to +\infty$ as $n \to +\infty$, $x_n \to -\infty$ as $n \to -\infty$, and $f(x_n) \to 0$
along `Filter.cofinite`. -/
theorem exists_seq_tendsto_zero_of_memLp_two {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf2 : MemLp f 2 volume) :
    ∃ x : ℤ → ℝ,
      (∀ n : ℤ, x n ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) ∧
      Tendsto x atTop atTop ∧
      Tendsto x atBot atBot ∧
      Tendsto (fun n : ℤ ↦ f (x n)) cofinite (𝓝 0) := by
  have hsq_int := (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp hf2
  choose x hx_mem hx_min using fun n : ℤ ↦
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))
      (hf_cont.norm.pow 2).continuousOn
  refine ⟨x, hx_mem, tendsto_atTop_mono (fun n ↦ (hx_mem n).1) tendsto_intCast_atTop_atTop,
    tendsto_atBot_mono (fun n ↦ (hx_mem n).2) (tendsto_atBot_atBot.mpr fun b ↦ ⟨⌊b - 1⌋,
      fun n hn ↦ by linarith [(Int.cast_le.mpr hn).trans (Int.floor_le (b - 1))]⟩), ?_⟩
  have hbound : ∀ n : ℤ, ‖f (x n)‖ ^ 2 ≤ ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f t‖ ^ 2 := fun n ↦ by
    have hc : ∫ _ in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f (x n)‖ ^ 2 = ‖f (x n)‖ ^ 2 := by simp
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hsq_int.integrableOn
      measurableSet_Ioc fun _ ht ↦ hx_min n (Ioc_subset_Icc_self ht)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro t htm htn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · linarith [htm.2, htn.1, show (m : ℝ) + 1 ≤ n by exact_mod_cast Int.add_one_le_iff.mpr hlt]
    · linarith [htm.1, htn.2, show (n : ℝ) + 1 ≤ m by exact_mod_cast Int.add_one_le_iff.mpr hgt]
  have hsumm : Summable (fun n : ℤ ↦ ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f t‖ ^ 2) :=
    summable_of_sum_le (c := ∫ t, ‖f t‖ ^ 2) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun F ↦ (integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ioc)
        (fun _ _ _ _ hmn ↦ hdisj hmn) (fun _ _ ↦ hsq_int.integrableOn)).symm.trans_le
        (setIntegral_le_integral hsq_int (.of_forall fun _ ↦ sq_nonneg _))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (squeeze_zero (fun _ ↦ sq_nonneg _) hbound hsumm.tendsto_cofinite_zero)
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

end VanishingSequence

/-! ### 2. Local Interval Weighted Sobolev Inequalities -/

section LocalSobolev

/-- Fundamental theorem of calculus for the squared modulus of a complex-valued locally absolutely
continuous function on $\mathbb{R}$:
$\lvert f(b) \rvert^2 - \lvert f(a) \rvert^2 =
2\,\mathrm{Re}\int_a^b f'(t)\overline{f(t)}\,\mathrm{d}t$. -/
theorem norm_sq_sub_norm_sq_eq_integral {f : ℝ → ℂ}
    (hf : LocallyAbsolutelyContinuousOn f Set.univ) (a b : ℝ) :
    ‖f b‖ ^ 2 - ‖f a‖ ^ 2 = 2 * (∫ t in a..b, deriv f t * starRingEnd ℂ (f t)).re := by
  have hac := hf.absolutelyContinuousOnInterval a b
  have hV : ∀ᵐ t ∂volume, t ∈ uIoc a b → HasDerivAt f (deriv f t) t :=
    (ae_differentiableAt_of_locallyAbsolutelyContinuousOn hf).mono fun _ ht _ ↦ ht.hasDerivAt
  have hftc := hac.integral_fderiv_apply_eq_sub hV contDiff_complex_norm_sq
  have hcongr : ∫ t in a..b, fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) (f t) (deriv f t) =
      ∫ t in a..b, 2 * (deriv f t * starRingEnd ℂ (f t)).re :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [(hasFDerivAt_complex_norm_sq (f t)).fderiv, complex_norm_sq_fderiv_apply]
  have hint : IntervalIntegrable (fun t ↦ deriv f t * starRingEnd ℂ (f t)) volume a b :=
    hac.intervalIntegrable_deriv_of_finiteDimensional.mul_continuousOn
      (Complex.conjCLE.continuous.comp (continuous_of_locallyAC hf)).continuousOn
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hftc, hcongr, intervalIntegral.integral_const_mul, hre]

private lemma avg_norm_sq_bound {f : ℝ → ℂ} {a b c R : ℝ} (hab : a < b)
    (hf : LocallyAbsolutelyContinuousOn f univ) {x : ℝ}
    (hpt : ∀ y ∈ Icc a b, ‖f x‖ ^ 2 ≤ c * ‖f y‖ ^ 2 + R) :
    ‖f x‖ ^ 2 ≤ (c / (b - a)) * (∫ t in a..b, ‖f t‖ ^ 2) + R := by
  have hint_sq : IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume a b :=
    ((continuous_of_locallyAC hf).norm.pow 2).intervalIntegrable a b
  have havg := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    ((hint_sq.const_mul c).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hint_sq.const_mul c) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at havg
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv := (le_div_iff₀' hba).mpr havg
  have hsimp : (c * (∫ t in a..b, ‖f t‖ ^ 2) + (b - a) * R) / (b - a) =
      (c / (b - a)) * (∫ t in a..b, ‖f t‖ ^ 2) + R := by field_simp
  linarith

/-- General weighted interval Sobolev $L^\infty$ bound when $1/p \in L^1([a, b])$ and
$p \lvert f' \rvert^2 \in L^1([a, b])$. -/
theorem norm_sq_le_of_locallyAC_interval_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : LocallyAbsolutelyContinuousOn f Set.univ)
    (hp_pos : ∀ᵐ t ∂volume.restrict (Set.Icc a b), 0 < p t)
    (hinv : IntegrableOn (fun t ↦ (p t)⁻¹) (Set.Icc a b) volume)
    (hpf' : IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Set.Icc a b) volume)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ^ 2 ≤ (2 / (b - a)) * (∫ t in a..b, ‖f t‖ ^ 2) +
      2 * (∫ t in a..b, (p t)⁻¹) * (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) := by
  have hac := hf.absolutelyContinuousOnInterval a b
  have hderiv_int := hac.intervalIntegrable_deriv_of_finiteDimensional
  have hinv_ioc := hinv.mono_set Ioc_subset_Icc_self
  have hpf'_ioc := hpf'.mono_set Ioc_subset_Icc_self
  have hp_pos_ioc := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp_pos
  set A : ℝ := ∫ t in a..b, (p t)⁻¹
  set B : ℝ := ∫ t in a..b, p t * ‖deriv f t‖ ^ 2
  set I : ℝ := ∫ t in a..b, ‖deriv f t‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
  have hA_nn : 0 ≤ A := by
    rw [show A = ∫ t in Ioc a b, (p t)⁻¹ from intervalIntegral.integral_of_le hab.le]
    exact integral_nonneg_of_ae (hp_pos_ioc.mono fun t ht ↦ inv_nonneg.mpr ht.le)
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * I + B := fun s ↦ by
    have hnn : 0 ≤ ∫ t in Ioc a b,
        (s ^ 2 * (p t)⁻¹ - 2 * s * ‖deriv f t‖ + p t * ‖deriv f t‖ ^ 2) :=
      integral_nonneg_of_ae (hp_pos_ioc.mono fun t ht ↦ by
        change 0 ≤ s ^ 2 * (p t)⁻¹ - 2 * s * ‖deriv f t‖ + p t * ‖deriv f t‖ ^ 2
        have hne : Real.sqrt (p t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hsq := sq_nonneg (s / Real.sqrt (p t) - Real.sqrt (p t) * ‖deriv f t‖)
        have hid : (s / Real.sqrt (p t) - Real.sqrt (p t) * ‖deriv f t‖) ^ 2 =
            s ^ 2 * (p t)⁻¹ - 2 * s * ‖deriv f t‖ + p t * ‖deriv f t‖ ^ 2 := by
          rw [← one_div (p t)]; field_simp; rw [Real.sq_sqrt ht.le]; ring
        linarith)
    have hsub_int : IntegrableOn (fun t ↦ s ^ 2 * (p t)⁻¹ - 2 * s * ‖deriv f t‖) (Ioc a b) volume :=
      (hinv_ioc.const_mul (s ^ 2)).sub (hderiv_int.norm.1.const_mul (2 * s))
    have hev : ∫ t in Ioc a b, (s ^ 2 * (p t)⁻¹ - 2 * s * ‖deriv f t‖ + p t * ‖deriv f t‖ ^ 2) =
        s ^ 2 * A - 2 * s * I + B := by
      rw [integral_add hsub_int hpf'_ioc,
        integral_sub (hinv_ioc.const_mul (s ^ 2)) (hderiv_int.norm.1.const_mul (2 * s)),
        integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
    linarith
  have hCS : I ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hApos
    · have hI0 : I = 0 := by
        by_contra hne
        have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
        have h1 := hquad ((B + 1) / (2 * I))
        have : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp
        rw [← hA0, mul_zero, zero_sub] at h1; linarith
      rw [hI0, ← hA0]; norm_num
    · have h1 := hquad (I / A)
      have : (I / A) ^ 2 * A - 2 * (I / A) * I + B = B - I ^ 2 / A := by field_simp; ring
      exact ((div_le_iff₀ hApos).mp (by linarith)).trans_eq (mul_comm B A)
  refine avg_norm_sq_bound hab hf fun y hy ↦ ?_
  have hsub : f x - f y = ∫ t in y..x, deriv f t :=
    ((hf.absolutelyContinuousOnInterval y x).integral_deriv_eq_sub_of_finiteDimensional).symm
  have hdiff : ‖f x‖ - ‖f y‖ ≤ I := by
    have h1 := (norm_sub_norm_le (f x) (f y)).trans
      (hsub ▸ intervalIntegral.norm_integral_le_abs_integral_norm)
    exact h1.trans
      (abs_intervalIntegral_le_of_mem_Icc (fun _ ↦ norm_nonneg _) hderiv_int.norm hx hy)
  nlinarith [norm_nonneg (f x), norm_nonneg (f y), sq_nonneg (‖f y‖ - I)]

/-- $\varepsilon$-weighted interval Sobolev $L^\infty$ bound when $1/p \in L^\infty(\mathbb{R})$. -/
theorem norm_sq_le_eps_of_memLp_top_interval {f : ℝ → ℂ} {p : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) (hf : LocallyAbsolutelyContinuousOn f Set.univ)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf' : IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Set.Icc a b) volume)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ^ 2 ≤ ε * (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
        (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) +
      ((b - a)⁻¹ + ε⁻¹) * (∫ t in a..b, ‖f t‖ ^ 2) := by
  have hf_cont : Continuous f := continuous_of_locallyAC hf
  set M : ℝ := (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal
  have hac := hf.absolutelyContinuousOnInterval a b
  have hint_df : IntervalIntegrable (fun t ↦ ‖deriv f t‖ * ‖f t‖) volume a b :=
    hac.intervalIntegrable_deriv_of_finiteDimensional.norm.mul_continuousOn
      hf_cont.norm.continuousOn
  have hint_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioc a b) volume :=
    ((hf_cont.norm.pow 2).intervalIntegrable (μ := volume) a b).1
  have hpf'_ioc := hpf'.mono_set Ioc_subset_Icc_self
  have htwo : 2 * ∫ t in a..b, ‖deriv f t‖ * ‖f t‖ ≤
      ε * M * (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) + ε⁻¹ * (∫ t in a..b, ‖f t‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hpf'_ioc.const_mul (ε * M)) (hint_sq.const_mul ε⁻¹)]
    refine integral_mono_ae (hint_df.1.const_mul 2)
      ((hpf'_ioc.const_mul (ε * M)).add (hint_sq.const_mul ε⁻¹)) ?_
    filter_upwards [ae_restrict_of_ae hp_pos,
      ae_restrict_of_ae (ae_inv_p_le_eLpNorm_top hp_pos hinv_top)] with t ht htle
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have h1 : 1 ≤ M * p t := by
      have := mul_le_mul_of_nonneg_right htle ht.le; rwa [inv_mul_cancel₀ ht.ne'] at this
    have hsqrt : 1 ≤ Real.sqrt M * Real.sqrt (p t) := by
      rw [← Real.sqrt_mul hM_nn]; exact Real.one_le_sqrt.mpr h1
    set u : ℝ := Real.sqrt M * Real.sqrt (p t) * ‖deriv f t‖
    have hdu : ‖deriv f t‖ ≤ u := by
      simpa [u] using mul_le_mul_of_nonneg_right hsqrt (norm_nonneg (deriv f t))
    have hu_sq : u ^ 2 = M * p t * ‖deriv f t‖ ^ 2 := by
      simp only [u, mul_pow, Real.sq_sqrt hM_nn, Real.sq_sqrt ht.le]
    have hdiv : 0 ≤ (ε * u - ‖f t‖) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have hid : (ε * u - ‖f t‖) ^ 2 / ε = ε * u ^ 2 - 2 * u * ‖f t‖ + ε⁻¹ * ‖f t‖ ^ 2 := by
      field_simp; ring
    have : 2 * (‖deriv f t‖ * ‖f t‖) ≤ ε * u ^ 2 + ε⁻¹ * ‖f t‖ ^ 2 := by
      nlinarith [norm_nonneg (f t)]
    rw [hu_sq] at this; linarith
  set R : ℝ := ε * M * (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) + ε⁻¹ * (∫ t in a..b, ‖f t‖ ^ 2)
  have hres := avg_norm_sq_bound (c := 1) (R := R) hab hf fun y hy ↦ by
    have hftc := norm_sq_sub_norm_sq_eq_integral hf y x
    have hre : (∫ t in y..x, deriv f t * starRingEnd ℂ (f t)).re ≤
        |∫ t in y..x, ‖deriv f t‖ * ‖f t‖| := by
      have h1 := (Complex.re_le_norm (∫ t in y..x, deriv f t * starRingEnd ℂ (f t))).trans
        intervalIntegral.norm_integral_le_abs_integral_norm
      simpa only [norm_mul, Complex.norm_conj] using h1
    have h2 := abs_intervalIntegral_le_of_mem_Icc (fun _ ↦ by positivity) hint_df hx hy
    linarith
  rw [one_div] at hres; dsimp only [R] at hres; linarith

/-- Unit-interval supremum bound for $1/p \in L^\infty(\mathbb{R})$: for every $\varepsilon > 0$
and every $n \in \mathbb{Z}$,
$\sup_{t \in [n, n + 1]} \lvert f(t) \rvert^2 \le
\varepsilon \lVert 1/p \rVert_\infty \int_n^{n+1} p(t) \lvert f'(t) \rvert^2\,\mathrm{d}t +
(1 + \varepsilon^{-1}) \int_n^{n+1} \lvert f(t) \rvert^2\,\mathrm{d}t$. -/
theorem sSup_norm_sq_Icc_le_eps {f : ℝ → ℂ} {p : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : LocallyAbsolutelyContinuousOn f Set.univ)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (n : ℤ)
    (hpf' : IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2)
      (Set.Icc (n : ℝ) ((n : ℝ) + 1)) volume) :
    sSup ((fun t ↦ ‖f t‖ ^ 2) '' Set.Icc (n : ℝ) ((n : ℝ) + 1)) ≤
      ε * (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
        (∫ t in (n : ℝ)..((n : ℝ) + 1), p t * ‖deriv f t‖ ^ 2) +
      (1 + ε⁻¹) * (∫ t in (n : ℝ)..((n : ℝ) + 1), ‖f t‖ ^ 2) := by
  refine csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [add_sub_cancel_left] using norm_sq_le_eps_of_memLp_top_interval (a := (n : ℝ))
    (b := (n : ℝ) + 1) (by linarith) hε hf hp_pos hinv_top hpf' hx

end LocalSobolev

/-! ### 3. Global Weighted Sobolev `L∞` Interpolation and Decay at Infinity -/

section GlobalSobolev

private lemma abs_rpow_sq_add_sub_le {f : ℝ → ℂ} {γ a b δ : ℝ}
    (hf : LocallyAbsolutelyContinuousOn f univ) (hγ : 1 < γ) (hab : a ≤ b) (hδ : 0 < δ) :
    |(‖f b‖ ^ 2 + δ) ^ (γ / 2) - (‖f a‖ ^ 2 + δ) ^ (γ / 2)| ≤
      γ * ∫ t in a..b, (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) * ‖deriv f t‖ := by
  have hac := hf.absolutelyContinuousOnInterval a b
  have hderiv_int := hac.intervalIntegrable_deriv_of_finiteDimensional
  have hV : ∀ᵐ t ∂volume, t ∈ uIoc a b → HasDerivAt f (deriv f t) t :=
    (ae_differentiableAt_of_locallyAbsolutelyContinuousOn hf).mono fun _ ht _ ↦ ht.hasDerivAt
  let φ : ℂ → ℝ := (fun u : ℝ ↦ u ^ (γ / 2)) ∘ fun z : ℂ ↦ ‖z‖ ^ 2 + δ
  have hpos : ∀ z : ℂ, 0 < ‖z‖ ^ 2 + δ := fun _ ↦ by positivity
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.mpr fun z ↦
    (Real.contDiffAt_rpow_const (p := γ / 2) (Or.inl (hpos z).ne')).comp z
      (contDiff_complex_norm_sq.add contDiff_const).contDiffAt
  have hφ_fderiv : ∀ z v : ℂ,
      fderiv ℝ φ z v = γ * (‖z‖ ^ 2 + δ) ^ (γ / 2 - 1) * (v * starRingEnd ℂ z).re := fun z v ↦ by
    have hcomp := (Real.hasDerivAt_rpow_const (x := ‖z‖ ^ 2 + δ) (p := γ / 2)
      (Or.inl (hpos z).ne')).comp_hasFDerivAt z ((hasFDerivAt_complex_norm_sq z).add_const δ)
    rw [hcomp.fderiv]
    change ((γ / 2) * (‖z‖ ^ 2 + δ) ^ (γ / 2 - 1)) *
      (((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) v) = _
    rw [complex_norm_sq_fderiv_apply]; ring
  have hpt : ∀ t : ℝ, ‖fderiv ℝ φ (f t) (deriv f t)‖ ≤
      γ * (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) * ‖deriv f t‖ := fun t ↦ by
    rw [hφ_fderiv, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos (hpos (f t)) _)]
    have hre : |(deriv f t * starRingEnd ℂ (f t)).re| ≤ ‖deriv f t‖ * ‖f t‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have hnorm_le : ‖f t‖ ≤ (‖f t‖ ^ 2 + δ) ^ (1 / 2 : ℝ) := by
      have hsq : ‖f t‖ = (‖f t‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      exact hsq.trans_le (Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num))
    have hpow : (‖f t‖ ^ 2 + δ) ^ (γ / 2 - 1) * (‖f t‖ ^ 2 + δ) ^ (1 / 2 : ℝ) =
        (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) := by rw [← Real.rpow_add (hpos (f t))]; congr 1; ring
    have h1 : γ * (‖f t‖ ^ 2 + δ) ^ (γ / 2 - 1) * |(deriv f t * starRingEnd ℂ (f t)).re| ≤
        γ * (‖f t‖ ^ 2 + δ) ^ (γ / 2 - 1) * (‖deriv f t‖ * (‖f t‖ ^ 2 + δ) ^ (1 / 2 : ℝ)) := by
      gcongr; exact hre.trans (by gcongr)
    rw [← hpow]; linarith
  have hcont_w : Continuous (fun t ↦ (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2)) :=
    (Real.continuous_rpow_const (by linarith)).comp
      (((continuous_of_locallyAC hf).norm.pow 2).add continuous_const)
  have hint_rhs : IntervalIntegrable
      (fun t ↦ γ * (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) * ‖deriv f t‖) volume a b :=
    ((hderiv_int.norm.continuousOn_mul hcont_w.continuousOn).const_mul γ).congr_ae
      (.of_forall fun _ ↦ by ring)
  have hφ_int : IntervalIntegrable (fun t ↦ fderiv ℝ φ (f t) (deriv f t)) volume a b := by
    refine (hac.comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt).intervalIntegrable_deriv.congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (uIoc a b), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hV.mono fun t ht hmem ↦ (HasFDerivAt.comp_hasDerivAt t
      (hφ_cd.differentiable one_ne_zero (f t)).hasFDerivAt (ht hmem)).deriv
  calc |φ (f b) - φ (f a)|
    _ = ‖∫ t in a..b, fderiv ℝ φ (f t) (deriv f t)‖ := by
        rw [← hac.integral_fderiv_apply_eq_sub hV hφ_cd, Real.norm_eq_abs]
    _ ≤ ∫ t in a..b, γ * (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) * ‖deriv f t‖ :=
        (intervalIntegral.norm_integral_le_integral_norm hab).trans
          (intervalIntegral.integral_mono_on hab hφ_int.norm hint_rhs fun t _ ↦ hpt t)
    _ = γ * ∫ t in a..b, (‖f t‖ ^ 2 + δ) ^ ((γ - 1) / 2) * ‖deriv f t‖ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma abs_rpow_sub_rpow_le_of_locallyAC {f : ℝ → ℂ} {γ a b : ℝ}
    (hf : LocallyAbsolutelyContinuousOn f univ) (hγ : 1 ≤ γ) (hab : a ≤ b) :
    |‖f b‖ ^ γ - ‖f a‖ ^ γ| ≤ γ * ∫ t in a..b, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ := by
  have hf_cont : Continuous f := continuous_of_locallyAC hf
  have hac := hf.absolutelyContinuousOnInterval a b
  have hderiv_int := hac.intervalIntegrable_deriv_of_finiteDimensional
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    exact (abs_norm_sub_norm_le _ _).trans (by
      rw [← hac.integral_deriv_eq_sub_of_finiteDimensional]
      exact intervalIntegral.norm_integral_le_integral_norm hab)
  · let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hδ_zero : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow_sq : ∀ (z : ℂ) (α : ℝ), (‖z‖ ^ 2) ^ (α / 2) = ‖z‖ ^ α := fun z α ↦ by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg z)]; congr 1; ring
    have hlim : ∀ (z : ℂ) (α : ℝ), 0 ≤ α →
        Tendsto (fun n : ℕ ↦ (‖z‖ ^ 2 + δ n) ^ (α / 2)) atTop (𝓝 (‖z‖ ^ α)) := fun z α hα ↦ by
      rw [← hrpow_sq z α]
      exact ((Real.continuous_rpow_const (by linarith)).tendsto _).comp
        (by simpa using tendsto_const_nhds.add hδ_zero)
    have hlhs := (continuous_abs.tendsto _).comp
      ((hlim (f b) γ (by linarith)).sub (hlim (f a) γ (by linarith)))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_pow 2).comp hf_cont.norm).continuousOn (s := Icc a b)
    have hrhs : Tendsto (fun n : ℕ ↦
        γ * ∫ t in a..b, (‖f t‖ ^ 2 + δ n) ^ ((γ - 1) / 2) * ‖deriv f t‖)
        atTop (𝓝 (γ * ∫ t in a..b, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖)) := by
      refine tendsto_const_nhds.mul ?_
      simp only [intervalIntegral.integral_of_le hab]
      refine tendsto_integral_of_dominated_convergence
        (fun t ↦ (max C 0 + 1) ^ ((γ - 1) / 2) * ‖deriv f t‖)
        (fun n ↦ (((Real.continuous_rpow_const (by linarith)).comp
          ((hf_cont.norm.pow 2).add continuous_const)).aestronglyMeasurable.mul
          hderiv_int.norm.1.aestronglyMeasurable))
        (hderiv_int.norm.1.const_mul _) (fun n ↦ ?_)
        (.of_forall fun t ↦ (hlim (f t) (γ - 1) (by linarith)).mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hft : ‖f t‖ ^ 2 ≤ max C 0 := by
        have h1 := hC t (Ioc_subset_Icc_self ht)
        simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)] at h1
        exact h1.trans (le_max_left C 0)
      have hδ1 : δ n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (norm_nonneg _)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (.of_forall fun _ ↦ abs_rpow_sq_add_sub_le hf hγ_gt hab (by positivity))

/-- Power-difference fundamental theorem bound for locally absolutely continuous functions
$f \colon \mathbb{R} \to \mathbb{C}$ and exponents $\gamma \ge 1$ on $[a, b]$. -/
theorem rpow_sub_rpow_le_of_locallyAC {f : ℝ → ℂ} {γ a b : ℝ}
    (hf : LocallyAbsolutelyContinuousOn f Set.univ) (hγ : 1 ≤ γ) (hab : a ≤ b) :
    ‖f b‖ ^ γ - ‖f a‖ ^ γ ≤ γ * ∫ t in a..b, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ ∧
      ‖f a‖ ^ γ - ‖f b‖ ^ γ ≤ γ * ∫ t in a..b, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ := by
  have habs := abs_rpow_sub_rpow_le_of_locallyAC hf hγ hab
  exact ⟨(le_abs_self _).trans habs, by rw [abs_sub_comm] at habs; exact (le_abs_self _).trans habs⟩

private lemma rpow_le_gamma_mul_setIntegral_rays {f : ℝ → ℂ} {γ : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume) (hγ : 1 ≤ γ)
    (hint : Integrable (fun t ↦ ‖f t‖ ^ (γ - 1) * ‖deriv f t‖) volume) (x : ℝ) :
    ‖f x‖ ^ γ ≤ γ * ∫ t in Iic x, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ ∧
      ‖f x‖ ^ γ ≤ γ * ∫ t in Ioi x, ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ := by
  obtain ⟨y, _, hy_top, hy_bot, hy_zero⟩ :=
    exists_seq_tendsto_zero_of_memLp_two (continuous_of_locallyAC hf_ac) hf2
  have hγ_pos : 0 < γ := by linarith
  have hnn : ∀ t : ℝ, 0 ≤ ‖f t‖ ^ (γ - 1) * ‖deriv f t‖ := fun _ ↦ by positivity
  have hpow_zero : ∀ {g : ℕ → ℤ}, Tendsto g atTop cofinite →
      Tendsto (fun n : ℕ ↦ ‖f (y (g n))‖ ^ γ) atTop (𝓝 0) := fun hg ↦ by
    have h1 := ((Real.continuous_rpow_const hγ_pos.le).tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.mp (hy_zero.comp hg))
    rw [Real.zero_rpow hγ_pos.ne'] at h1; exact h1
  constructor
  · have hneg : Tendsto (fun n : ℕ ↦ -(n : ℤ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hfz := hpow_zero (hneg.mono_right atBot_le_cofinite)
    refine le_of_tendsto (by simpa using tendsto_const_nhds.sub hfz) ?_
    filter_upwards [(hy_bot.comp hneg).eventually (eventually_le_atBot x)] with n hn
    have h1 := (rpow_sub_rpow_le_of_locallyAC hf_ac hγ hn).1
    rw [intervalIntegral.integral_of_le hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint.integrableOn (.of_forall hnn) (.of_forall fun _ ht ↦ ht.2))
      hγ_pos.le)
  · have hfz := hpow_zero (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite)
    refine le_of_tendsto (by simpa using tendsto_const_nhds.sub hfz) ?_
    filter_upwards [(hy_top.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop x)] with n hn
    have h1 := (rpow_sub_rpow_le_of_locallyAC hf_ac hγ hn).2
    rw [intervalIntegral.integral_of_le hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint.integrableOn (.of_forall hnn) (.of_forall fun _ ht ↦ ht.1))
      hγ_pos.le)

private lemma tendsto_cocompact_zero_of_rpow_ray_bounds {f : ℝ → ℂ} {g : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hg : Integrable g volume)
    (hray : ∀ x : ℝ, ‖f x‖ ^ γ ≤ γ * ∫ t in Iic x, g t ∧ ‖f x‖ ^ γ ≤ γ * ∫ t in Ioi x, g t) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ
  have hof : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ ↦ ‖f x‖ ^ γ) l (𝓝 0) →
      Tendsto f l (𝓝 0) := fun h ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h1 := ((Real.continuous_rpow_const hinv_pos.le).tendsto 0).comp h
    rw [Real.zero_rpow hinv_pos.ne'] at h1
    exact h1.congr fun x ↦ by
      rw [Function.comp_apply, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hγ.ne',
        Real.rpow_one]
  rw [cocompact_eq_atBot_atTop]
  exact tendsto_sup.mpr ⟨hof (squeeze_zero (fun _ ↦ by positivity) (fun x ↦ (hray x).1)
      (by simpa using tendsto_const_nhds.mul (tendsto_setIntegral_ray_zero hg
        (fun _ ↦ measurableSet_Iic)
        (fun t ↦ (eventually_lt_atBot t).mono fun _ hx ↦ not_le.mpr hx)))),
    hof (squeeze_zero (fun _ ↦ by positivity) (fun x ↦ (hray x).2)
      (by simpa using tendsto_const_nhds.mul (tendsto_setIntegral_ray_zero hg
        (fun _ ↦ measurableSet_Ioi)
        (fun t ↦ (eventually_ge_atTop t).mono fun _ hx ↦ not_lt.mpr hx))))⟩

private lemma integrable_and_bound_top_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    Integrable (fun t ↦ ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖) volume ∧
      ∫ t, ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖ ≤
        Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
          (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal *
          (eLpNorm f 2 volume).toReal := by
  set M : ℝ := (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal
  let w : ℝ → ℂ := fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t
  have hprod_int : Integrable (fun t ↦ ‖w t‖ * ‖f t‖) volume := hpf'2.norm.integrable_mul hf2.norm
  have hpt : ∀ᵐ t ∂volume,
      ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖ ≤ Real.sqrt M * (‖w t‖ * ‖f t‖) := by
    filter_upwards [hp_pos, ae_inv_p_le_eLpNorm_top hp_pos hinv_top] with t ht htle
    have h1 : 1 ≤ M * p t := by
      have := mul_le_mul_of_nonneg_right htle ht.le; rwa [inv_mul_cancel₀ ht.ne'] at this
    have hsqrt : 1 ≤ Real.sqrt M * Real.sqrt (p t) := by
      rw [← Real.sqrt_mul ENNReal.toReal_nonneg]; exact Real.one_le_sqrt.mpr h1
    have hw : ‖w t‖ = Real.sqrt (p t) * ‖deriv f t‖ := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hpow : ‖f t‖ ^ ((2 : ℝ) - 1) = ‖f t‖ := by norm_num
    rw [hpow, hw]
    have := mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ ‖deriv f t‖ * ‖f t‖)
    linarith
  have hmeas : AEStronglyMeasurable (fun t ↦ ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖) volume :=
    ((Real.continuous_rpow_const (by norm_num)).comp
      (continuous_of_locallyAC hf_ac).norm).aestronglyMeasurable.mul
      (locallyIntegrable_deriv_of_locallyAC hf_ac).aestronglyMeasurable.norm
  have hint : Integrable (fun t ↦ ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖) volume :=
    (hprod_int.const_mul (Real.sqrt M)).mono' hmeas
      (hpt.mono fun _ ht ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact ht)
  refine ⟨hint, ?_⟩
  have hCS : ∫ t, ‖w t‖ * ‖f t‖ ≤ (eLpNorm w 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
    have hlint := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hpf'2.aestronglyMeasurable.eNorm hf2.aestronglyMeasurable.eNorm
    rw [← eLpNorm_two_eq hpf'2.aestronglyMeasurable, ← eLpNorm_two_eq hf2.aestronglyMeasurable]
      at hlint
    have hlhs : ENNReal.ofReal (∫ t, ‖w t‖ * ‖f t‖) = ∫⁻ t, ‖w t‖ₑ * ‖f t‖ₑ := by
      rw [ofReal_integral_eq_lintegral_enorm hprod_int (fun _ ↦ by positivity)]
      exact lintegral_congr fun t ↦ by
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, ofReal_norm]
    simp only [Pi.mul_apply] at hlint
    rw [← hlhs] at hlint
    have hne := ENNReal.mul_ne_top hpf'2.eLpNorm_ne_top hf2.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hne hlint
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto
  calc ∫ t, ‖f t‖ ^ ((2 : ℝ) - 1) * ‖deriv f t‖
    _ ≤ Real.sqrt M * ∫ t, ‖w t‖ * ‖f t‖ := by
        rw [← integral_const_mul]; exact integral_mono_ae hint (hprod_int.const_mul _) hpt
    _ ≤ Real.sqrt M * ((eLpNorm w 2 volume).toReal * (eLpNorm f 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Global weighted Sobolev pointwise $L^\infty$ bound when $1/p \in L^\infty(\mathbb{R})$:
$\lvert f(x) \rvert \le (2 \sqrt{\lVert 1/p \rVert_\infty}\,\lVert \sqrt{p}\,f' \rVert_2\,
\lVert f \rVert_2)^{1/2}$ for every $x \in \mathbb{R}$. -/
theorem norm_le_of_memLp_top_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) (x : ℝ) :
    ‖f x‖ ≤ (2 * Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
      (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal *
      (eLpNorm f 2 volume).toReal) ^ (1 / 2 : ℝ) := by
  obtain ⟨hint, hbound⟩ := integrable_and_bound_top_inv_p hf_ac hf2 hp_pos hinv_top hpf'2
  have hray := (rpow_le_gamma_mul_setIntegral_rays hf_ac hf2 (by norm_num : (1 : ℝ) ≤ 2) hint x).1
  have hle := setIntegral_le_integral (s := Iic x) hint (.of_forall fun _ ↦ by positivity)
  have hsq : ‖f x‖ ^ (2 : ℝ) ≤ 2 * Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
      (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal *
      (eLpNorm f 2 volume).toReal :=
    hray.trans ((mul_le_mul_of_nonneg_left (hle.trans hbound) (by norm_num)).trans_eq (by ring))
  have hr := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hr

/-- Global $L^\infty$ membership of $f \in AC_{\mathrm{loc}}(\mathbb{R}) \cap L^2(\mathbb{R})$ with
$\sqrt{p}\,f' \in L^2(\mathbb{R})$ when $1/p \in L^\infty(\mathbb{R})$. -/
theorem memLp_top_of_memLp_top_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    MemLp f ⊤ volume :=
  memLp_top_of_bound (continuous_of_locallyAC hf_ac).aestronglyMeasurable _
    (.of_forall (norm_le_of_memLp_top_inv_p hf_ac hf2 hp_pos hinv_top hpf'2))

/-- Global $L^\infty$ norm interpolation bound when $1/p \in L^\infty(\mathbb{R})$. -/
theorem eLpNorm_top_le_of_memLp_top_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    (eLpNorm f ⊤ volume).toReal ≤
      (2 * Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal *
        (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal *
        (eLpNorm f 2 volume).toReal) ^ (1 / 2 : ℝ) :=
  eLpNorm_top_toReal_le_of_bound hf_ac (by positivity)
    (norm_le_of_memLp_top_inv_p hf_ac hf2 hp_pos hinv_top hpf'2)

/-- Vanishing at infinity along `Filter.cocompact ℝ` when $1/p \in L^\infty(\mathbb{R})$. -/
theorem tendsto_cocompact_zero_of_memLp_top_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hinv_top : MemLp (fun t ↦ (p t)⁻¹) ⊤ volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  obtain ⟨hint, _⟩ := integrable_and_bound_top_inv_p hf_ac hf2 hp_pos hinv_top hpf'2
  exact tendsto_cocompact_zero_of_rpow_ray_bounds (by norm_num : (0 : ℝ) < 2) hint
    (rpow_le_gamma_mul_setIntegral_rays hf_ac hf2 (by norm_num : (1 : ℝ) ≤ 2) hint)

private lemma integrable_and_bound_eta_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {η : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hη : 1 ≤ η)
    (hinv_η : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    Integrable (fun t ↦ ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖) volume ∧
      ∫ t, ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖ ≤
        Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume).toReal *
          (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal *
          (eLpNorm f 2 volume).toReal ^ ((η - 1) / η) := by
  have hf_cont : Continuous f := continuous_of_locallyAC hf_ac
  have hη_pos : 0 < η := by linarith
  have hα_nn : 0 ≤ (η - 1) / η := div_nonneg (by linarith) hη_pos.le
  let w : ℝ → ℂ := fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t
  let A : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.sqrt (p t)⁻¹ * ‖f t‖ ^ ((η - 1) / η))
  have hmeas_F : AEStronglyMeasurable (fun t ↦ ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖) volume :=
    ((Real.continuous_rpow_const hα_nn).comp hf_cont.norm).aestronglyMeasurable.mul
      (locallyIntegrable_deriv_of_locallyAC hf_ac).aestronglyMeasurable.norm
  have hA_meas : AEMeasurable A volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hinv_η.aestronglyMeasurable).mul
        ((Real.continuous_rpow_const hα_nn).comp hf_cont.norm).aestronglyMeasurable).aemeasurable
  have hF_ae : (fun t ↦ ‖‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖‖ₑ) =ᵐ[volume]
      fun t ↦ A t * ‖w t‖ₑ := hp_pos.mono fun t ht ↦ by
    dsimp only
    rw [Real.eNorm_eq_ofReal (by positivity),
      show ‖w t‖ₑ = ENNReal.ofReal (Real.sqrt (p t) * ‖deriv f t‖) by
        rw [← ofReal_norm]; simp only [w, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)],
      ← ENNReal.ofReal_mul (by positivity)]
    have hinv_s : Real.sqrt (p t)⁻¹ * Real.sqrt (p t) = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', Real.sqrt_one]
    exact congrArg ENNReal.ofReal (by
      calc ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖
        _ = (Real.sqrt (p t)⁻¹ * Real.sqrt (p t)) * (‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖) := by
            rw [hinv_s, one_mul]
        _ = _ := by ring)
  have hstep1 : ∫⁻ t, A t * ‖w t‖ₑ ≤ (∫⁻ t, A t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * eLpNorm w 2 volume := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hA_meas hpf'2.aestronglyMeasurable.eNorm
    rwa [← eLpNorm_two_eq hpf'2.aestronglyMeasurable] at h
  have hA2_ae : (fun t ↦ A t ^ (2 : ℝ)) =ᵐ[volume]
      fun t ↦ ‖(p t)⁻¹‖ₑ * (‖f t‖ₑ ^ (2 : ℝ)) ^ ((η - 1) / η) := hp_pos.mono fun t ht ↦ by
    dsimp only
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      mul_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le), ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
      Real.eNorm_eq_ofReal (inv_nonneg.mpr ht.le), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hα_nn, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 3; ring
  have hstep2 : ∫⁻ t, A t ^ (2 : ℝ) ≤ eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume *
      (eLpNorm f 2 volume) ^ (2 * ((η - 1) / η)) := by
    rw [lintegral_congr_ae hA2_ae]
    rcases eq_or_lt_of_le hη with rfl | hη_gt
    · simp only [sub_self, zero_div, ENNReal.rpow_zero, mul_one, mul_zero, ENNReal.ofReal_one]
      rw [eLpNorm_one_eq_lintegral_eNorm hinv_η.aestronglyMeasurable]
    · have hne : η - 1 ≠ 0 := by linarith
      have hconj : Real.HolderConjugate η (η / (η - 1)) :=
        Real.holderConjugate_iff.mpr ⟨hη_gt, by field_simp; ring⟩
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        hinv_η.aestronglyMeasurable.eNorm
        ((hf2.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).pow_const ((η - 1) / η))
      have h1 : (∫⁻ t, ‖(p t)⁻¹‖ₑ ^ η) ^ (1 / η) =
          eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hη_pos).ne'
          ENNReal.ofReal_ne_top hinv_η.aestronglyMeasurable, ENNReal.toReal_ofReal hη_pos.le]
      have hpow (x : ℝ≥0∞) : ((x ^ (2 : ℝ)) ^ ((η - 1) / η)) ^ (η / (η - 1)) = x ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, show ((η - 1) / η) * (η / (η - 1)) = 1 by field_simp,
          ENNReal.rpow_one]
      have h2 : (∫⁻ t, ((‖f t‖ₑ ^ (2 : ℝ)) ^ ((η - 1) / η)) ^ (η / (η - 1))) ^
          (1 / (η / (η - 1))) = (eLpNorm f 2 volume) ^ (2 * ((η - 1) / η)) := by
        simp_rw [hpow]
        rw [eLpNorm_two_eq hf2.aestronglyMeasurable, ← ENNReal.rpow_mul]; congr 1; field_simp
      rwa [h1, h2] at hH
  have hlint_bound : ∫⁻ t, ‖‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖‖ₑ ≤
      (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume) ^ (1 / 2 : ℝ) *
        eLpNorm w 2 volume * (eLpNorm f 2 volume) ^ ((η - 1) / η) := by
    rw [lintegral_congr_ae hF_ae]
    have hpow2 := ENNReal.rpow_le_rpow hstep2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
      show 2 * ((η - 1) / η) * (1 / 2 : ℝ) = (η - 1) / η by ring] at hpow2
    calc ∫⁻ t, A t * ‖w t‖ₑ ≤ (∫⁻ t, A t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * eLpNorm w 2 volume := hstep1
      _ ≤ ((eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume) ^ (1 / 2 : ℝ) *
            (eLpNorm f 2 volume) ^ ((η - 1) / η)) * eLpNorm w 2 volume := by gcongr
      _ = _ := by ring
  have hrhs_ne : (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume) ^ (1 / 2 : ℝ) *
      eLpNorm w 2 volume * (eLpNorm f 2 volume) ^ ((η - 1) / η) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hinv_η.eLpNorm_ne_top) hpf'2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hα_nn hf2.eLpNorm_ne_top)
  have hint : Integrable (fun t ↦ ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖) volume :=
    ⟨hmeas_F, hlint_bound.trans_lt hrhs_ne.lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_enorm hint (fun _ ↦ by positivity)] at hlint_bound
  have hto := ENNReal.toReal_mono hrhs_ne hlint_bound
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hto

/-- Global weighted Sobolev pointwise $L^\infty$ interpolation bound when
$1/p \in L^\eta(\mathbb{R})$ with $\eta \in [1, \infty)$:
$\lvert f(x) \rvert \le \bigl(\frac{2\eta - 1}{\eta} \sqrt{\lVert 1/p \rVert_\eta}\,
\lVert \sqrt{p}\,f' \rVert_2\bigr)^{\frac{\eta}{2\eta - 1}}
\lVert f \rVert_2^{\frac{\eta - 1}{2\eta - 1}}$. -/
theorem norm_le_of_memLp_eta_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {η : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hη : 1 ≤ η)
    (hinv_η : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) (x : ℝ) :
    ‖f x‖ ≤
      (((2 * η - 1) / η) *
          Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume).toReal *
          (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal) ^
        (η / (2 * η - 1)) *
      (eLpNorm f 2 volume).toReal ^ ((η - 1) / (2 * η - 1)) := by
  have hη_pos : 0 < η := by linarith
  have h2η_pos : 0 < 2 * η - 1 := by linarith
  set γ : ℝ := (2 * η - 1) / η
  have hγ_ge : 1 ≤ γ := (one_le_div hη_pos).mpr (by linarith)
  have hγ_sub : γ - 1 = (η - 1) / η := by dsimp [γ]; field_simp; ring
  obtain ⟨hint, hbound⟩ := integrable_and_bound_eta_inv_p hf_ac hf2 hp_pos hη hinv_η hpf'2
  have hint' : Integrable (fun t ↦ ‖f t‖ ^ (γ - 1) * ‖deriv f t‖) volume := by
    simpa only [hγ_sub] using hint
  have hray := (rpow_le_gamma_mul_setIntegral_rays hf_ac hf2 hγ_ge hint' x).1
  have hle := setIntegral_le_integral (s := Iic x) hint' (.of_forall fun _ ↦ by positivity)
  have hpow : ‖f x‖ ^ γ ≤
      (γ * Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume).toReal *
        (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal) *
      (eLpNorm f 2 volume).toReal ^ ((η - 1) / η) := by
    have h1 : ‖f x‖ ^ γ ≤ γ * ∫ t, ‖f t‖ ^ ((η - 1) / η) * ‖deriv f t‖ := by
      rw [← hγ_sub]; exact hray.trans (mul_le_mul_of_nonneg_left hle (by linarith))
    exact (h1.trans (mul_le_mul_of_nonneg_left hbound (by linarith))).trans_eq (by ring)
  have hr := Real.rpow_le_rpow (by positivity) hpow (div_nonneg hη_pos.le h2η_pos.le)
  rwa [← Real.rpow_mul (norm_nonneg _), show γ * (η / (2 * η - 1)) = 1 by dsimp [γ]; field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    show ((η - 1) / η) * (η / (2 * η - 1)) = (η - 1) / (2 * η - 1) by field_simp] at hr

/-- Global $L^\infty$ membership of $f \in AC_{\mathrm{loc}}(\mathbb{R}) \cap L^2(\mathbb{R})$ with
$\sqrt{p}\,f' \in L^2(\mathbb{R})$ when $1/p \in L^\eta(\mathbb{R})$ with
$\eta \in [1, \infty)$. -/
theorem memLp_top_of_memLp_eta_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {η : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hη : 1 ≤ η)
    (hinv_η : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    MemLp f ⊤ volume :=
  memLp_top_of_bound (continuous_of_locallyAC hf_ac).aestronglyMeasurable _
    (.of_forall (norm_le_of_memLp_eta_inv_p hf_ac hf2 hp_pos hη hinv_η hpf'2))

/-- Global $L^\infty$ norm interpolation bound when $1/p \in L^\eta(\mathbb{R})$ with
$\eta \in [1, \infty)$. -/
theorem eLpNorm_top_le_of_memLp_eta_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {η : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hη : 1 ≤ η)
    (hinv_η : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    (eLpNorm f ⊤ volume).toReal ≤
      (((2 * η - 1) / η) *
          Real.sqrt (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume).toReal *
          (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal) ^
        (η / (2 * η - 1)) *
      (eLpNorm f 2 volume).toReal ^ ((η - 1) / (2 * η - 1)) := by
  have hη_pos : 0 < η := by linarith
  have h2η : 0 ≤ 2 * η - 1 := by linarith
  exact eLpNorm_top_toReal_le_of_bound hf_ac (by positivity)
    (norm_le_of_memLp_eta_inv_p hf_ac hf2 hp_pos hη hinv_η hpf'2)

/-- Vanishing at infinity along `Filter.cocompact ℝ` when $1/p \in L^\eta(\mathbb{R})$ with
$\eta \in [1, \infty)$. -/
theorem tendsto_cocompact_zero_of_memLp_eta_inv_p {f : ℝ → ℂ} {p : ℝ → ℝ} {η : ℝ}
    (hf_ac : LocallyAbsolutelyContinuousOn f Set.univ) (hf2 : MemLp f 2 volume)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t) (hη : 1 ≤ η)
    (hinv_η : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal η) volume)
    (hpf'2 : MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  set γ : ℝ := (2 * η - 1) / η
  have hγ_ge : 1 ≤ γ := (one_le_div (by linarith)).mpr (by linarith)
  have hγ_sub : γ - 1 = (η - 1) / η := by dsimp [γ]; field_simp; ring
  obtain ⟨hint, _⟩ := integrable_and_bound_eta_inv_p hf_ac hf2 hp_pos hη hinv_η hpf'2
  have hint' : Integrable (fun t ↦ ‖f t‖ ^ (γ - 1) * ‖deriv f t‖) volume := by
    simpa only [hγ_sub] using hint
  exact tendsto_cocompact_zero_of_rpow_ray_bounds (by linarith) hint'
    (rpow_le_gamma_mul_setIntegral_rays hf_ac hf2 hγ_ge hint')

/-- Unified weighted Sobolev $L^\infty$ energy bound across all exponents $\eta \in [1, \infty]$:
there exists $K \ge 1$ depending only on $p$ such that
$\lvert f(x) \rvert^2 \le K \bigl(\int_{\mathbb{R}} p \lvert f' \rvert^2 +
\int_{\mathbb{R}} \lvert f \rvert^2\bigr)$ for every $x \in \mathbb{R}$ and every
$f \in AC_{\mathrm{loc}}(\mathbb{R}) \cap L^2(\mathbb{R})$ with
$\sqrt{p}\,f' \in L^2(\mathbb{R})$. -/
theorem exists_norm_top_sq_le_energy {p : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hinv : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun t ↦ (p t)⁻¹) η volume) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (f : ℝ → ℂ),
        LocallyAbsolutelyContinuousOn f Set.univ →
        MemLp f 2 volume →
        MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume →
        ∀ x : ℝ, ‖f x‖ ^ 2 ≤ K * ((∫ t, p t * ‖deriv f t‖ ^ 2) + (∫ t, ‖f t‖ ^ 2)) := by
  obtain ⟨η, hη1, hinv_η⟩ := hinv
  by_cases htop : η = ⊤
  · subst htop
    set M : ℝ := (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal
    refine ⟨max 1 (Real.sqrt M), le_max_left _ _, fun f hf_ac hf2 hpf'2 x ↦ ?_⟩
    set N₁ := (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal
    set N₂ := (eLpNorm f 2 volume).toReal
    have hnorm := norm_le_of_memLp_top_inv_p hf_ac hf2 hp_pos hinv_η hpf'2 x
    have hfx_sq : ‖f x‖ ^ 2 ≤ 2 * Real.sqrt M * N₁ * N₂ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : ((2 * Real.sqrt M * N₁ * N₂) ^ (1 / 2 : ℝ)) ^ 2 = 2 * Real.sqrt M * N₁ * N₂ := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    rw [← eLpNorm_sqrt_p_deriv_toReal_sq hp_pos hpf'2, ← eLpNorm_two_toReal_sq hf2]
    have hle : Real.sqrt M ≤ max 1 (Real.sqrt M) := le_max_right _ _
    nlinarith [sq_nonneg (N₁ - N₂), Real.sqrt_nonneg M, sq_nonneg N₁, sq_nonneg N₂]
  · set r : ℝ := η.toReal
    have hr_ge : 1 ≤ r := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hη1
    have hinv_r : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal r) volume :=
      (ENNReal.ofReal_toReal htop).symm ▸ hinv_η
    have h2r_pos : 0 < 2 * r - 1 := by linarith
    set M := (eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal r) volume).toReal
    set θ : ℝ := r / (2 * r - 1)
    set φ : ℝ := (r - 1) / (2 * r - 1)
    set c : ℝ := (((2 * r - 1) / r) * Real.sqrt M) ^ θ
    refine ⟨max 1 (c ^ 2), le_max_left _ _, fun f hf_ac hf2 hpf'2 x ↦ ?_⟩
    set N₁ := (eLpNorm (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume).toReal
    set N₂ := (eLpNorm f 2 volume).toReal
    set E₁ := ∫ t, p t * ‖deriv f t‖ ^ 2
    set E₂ := ∫ t, ‖f t‖ ^ 2
    have hsq1 : N₁ ^ 2 = E₁ := eLpNorm_sqrt_p_deriv_toReal_sq hp_pos hpf'2
    have hsq2 : N₂ ^ 2 = E₂ := eLpNorm_two_toReal_sq hf2
    have hE₁ : 0 ≤ E₁ := hsq1 ▸ sq_nonneg N₁
    have hE₂ : 0 ≤ E₂ := hsq2 ▸ sq_nonneg N₂
    have hθ_pos : 0 < θ := div_pos (by linarith) h2r_pos
    have hφ_nn : 0 ≤ φ := div_nonneg (by linarith) h2r_pos.le
    have hθφ : θ + φ = 1 := by
      dsimp [θ, φ]; rw [← add_div, show r + (r - 1) = 2 * r - 1 by ring, div_self h2r_pos.ne']
    have hfx_sq : ‖f x‖ ^ 2 ≤ c ^ 2 * (E₁ ^ θ * E₂ ^ φ) := by
      have hnorm := norm_le_of_memLp_eta_inv_p hf_ac hf2 hp_pos hr_ge hinv_r hpf'2 x
      rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg] at hnorm
      have hrp : ∀ (N E α : ℝ), 0 ≤ N → N ^ 2 = E → (N ^ α) ^ 2 = E ^ α := fun N E α hN hE ↦ by
        rw [← Real.rpow_two, ← Real.rpow_mul hN, mul_comm, Real.rpow_mul hN, Real.rpow_two, hE]
      simpa only [mul_pow, hrp N₁ E₁ θ ENNReal.toReal_nonneg hsq1,
        hrp N₂ E₂ φ ENNReal.toReal_nonneg hsq2] using
        pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖f x‖ ≤ c * (N₁ ^ θ * N₂ ^ φ)) 2
    have hprod_le : E₁ ^ θ * E₂ ^ φ ≤ E₁ + E₂ := by
      set S : ℝ := max E₁ E₂
      rcases eq_or_lt_of_le (hE₁.trans (le_max_left E₁ E₂)) with hS0 | hSpos
      · rw [le_antisymm ((le_max_left E₁ E₂).trans_eq hS0.symm) hE₁,
          Real.zero_rpow hθ_pos.ne', zero_mul]; linarith
      · calc E₁ ^ θ * E₂ ^ φ ≤ S ^ θ * S ^ φ := mul_le_mul
              (Real.rpow_le_rpow hE₁ (le_max_left _ _) hθ_pos.le)
              (Real.rpow_le_rpow hE₂ (le_max_right _ _) hφ_nn) (by positivity) (by positivity)
          _ = S := by rw [← Real.rpow_add hSpos, hθφ, Real.rpow_one]
          _ ≤ E₁ + E₂ := max_le (by linarith) (by linarith)
    exact (hfx_sq.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end GlobalSobolev

/-! ### 4. Relative Form Bounds for Uniformly Local Negative Potentials -/

section RelativeFormBound

private lemma intervalIntegral_negPart_le_three_mul {q : ℝ → ℝ} (hq : MemUnitUlocL1 q)
    {u v : ℝ} (huv : u ≤ v) (hlen : v - u ≤ 2) :
    ∫ t in u..v, q⁻ t ≤ 3 * unitUlocL1Norm q⁻ := by
  have hqn := hq.negPart
  let m : ℤ := ⌊u⌋
  have hi : ∀ a b : ℝ, IntervalIntegrable q⁻ volume a b :=
    intervalIntegrable_of_loc hqn.locallyIntegrable
  have hmono : ∫ t in u..v, q⁻ t ≤ ∫ t in (m : ℝ)..((m : ℝ) + 3), q⁻ t :=
    intervalIntegral.integral_mono_interval (Int.floor_le u) huv
      (by linarith [Int.lt_floor_add_one u]) (.of_forall fun t ↦ negPart_nonneg q t) (hi _ _)
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hi m (m + 1)) (hi (m + 1) (m + 2))
  have h23 := intervalIntegral.integral_add_adjacent_intervals
    (hi m (m + 2)) (hi (m + 2) (m + 3))
  have hunit : ∀ k : ℤ, ∫ t in (k : ℝ)..((k : ℝ) + 1), q⁻ t ≤ unitUlocL1Norm q⁻ := fun k ↦ by
    simpa only [abs_of_nonneg (negPart_nonneg q _)] using
      intervalIntegral_abs_le_unitUlocL1Norm hqn k
  have hm1 : ∫ t in ((m : ℝ) + 1)..((m : ℝ) + 2), q⁻ t ≤ unitUlocL1Norm q⁻ := by
    convert hunit (m + 1) using 2 <;> push_cast <;> ring
  have hm2 : ∫ t in ((m : ℝ) + 2)..((m : ℝ) + 3), q⁻ t ≤ unitUlocL1Norm q⁻ := by
    convert hunit (m + 2) using 2 <;> push_cast <;> ring
  linarith [hunit m]

private lemma intervalIntegral_negPart_mul_sq_of_partition {p q : ℝ → ℝ} {f : ℝ → ℂ}
    {a b C : ℝ} {k : ℕ} (hab : a < b) (hk : 0 < k)
    (hq_loc : LocallyIntegrable q⁻ volume) (hf : LocallyAbsolutelyContinuousOn f univ)
    (hpf' : IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Icc a b) volume)
    (hsub : ∀ j < k,
      let h : ℝ := (b - a) / k
      let u : ℝ := a + (j : ℝ) * h
      let v : ℝ := a + ((j + 1 : ℕ) : ℝ) * h
      ∫ t in u..v, q⁻ t * ‖f t‖ ^ 2 ≤
        (1 / 2) * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in u..v, ‖f t‖ ^ 2)) :
    ∫ t in a..b, q⁻ t * ‖f t‖ ^ 2 ≤
      (1 / 2) * (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in a..b, ‖f t‖ ^ 2) := by
  have hf_cont : Continuous f := continuous_of_locallyAC hf
  set h : ℝ := (b - a) / k
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hk)
  let pt : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  have hpt_0 : pt 0 = a := by simp [pt]
  have hpt_k : pt k = b := by
    simp only [pt, h, mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hk.ne')]; ring
  have hpt_mem : ∀ j ≤ k, pt j ∈ Icc a b := fun j hj ↦
    ⟨by dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) j], by
      have : (j : ℝ) ≤ k := by exact_mod_cast hj
      have : (k : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hk.ne')
      dsimp [pt]; nlinarith⟩
  have hint_q : ∀ j < k, IntervalIntegrable (fun t ↦ q⁻ t * ‖f t‖ ^ 2) volume (pt j) (pt (j + 1)) :=
    fun _ _ ↦ (intervalIntegrable_of_loc hq_loc _ _).mul_continuousOn
      (hf_cont.norm.pow 2).continuousOn
  have hint_p : ∀ j < k,
      IntervalIntegrable (fun t ↦ p t * ‖deriv f t‖ ^ 2) volume (pt j) (pt (j + 1)) := fun j hj ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by dsimp [pt]; push_cast; linarith)).mpr
      (hpf'.mono_set (Icc_subset_Icc (hpt_mem j hj.le).1 (hpt_mem (j + 1) hj).2))
  have hint_f : ∀ j < k, IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume (pt j) (pt (j + 1)) :=
    fun _ _ ↦ (hf_cont.norm.pow 2).intervalIntegrable _ _
  rw [← hpt_0, ← hpt_k, ← intervalIntegral.sum_integral_adjacent_intervals hint_q,
    ← intervalIntegral.sum_integral_adjacent_intervals hint_p,
    ← intervalIntegral.sum_integral_adjacent_intervals hint_f,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ hsub j (Finset.mem_range.mp hj)

private lemma intervalIntegral_negPart_mul_sq_of_sub_bound {p q : ℝ → ℝ} {f : ℝ → ℂ}
    {u v Q α β C : ℝ} (huv : u ≤ v) (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hq_loc : LocallyIntegrable q⁻ volume) (hf : LocallyAbsolutelyContinuousOn f univ)
    (hq_uv : ∫ t in u..v, q⁻ t ≤ Q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hQα : Q * α ≤ 1 / 2) (hQβ : Q * β ≤ C)
    (hpt : ∀ x ∈ Icc u v, ‖f x‖ ^ 2 ≤
      α * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + β * (∫ t in u..v, ‖f t‖ ^ 2)) :
    ∫ t in u..v, q⁻ t * ‖f t‖ ^ 2 ≤
      (1 / 2) * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in u..v, ‖f t‖ ^ 2) := by
  set R : ℝ := α * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + β * (∫ t in u..v, ‖f t‖ ^ 2)
  have hpf'_nn := integral_p_deriv_sq_nonneg (f := f) huv hp_pos
  have hfsq_nn : 0 ≤ ∫ t in u..v, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
  have hmono : ∫ t in u..v, q⁻ t * ‖f t‖ ^ 2 ≤ (∫ t in u..v, q⁻ t) * R := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on huv
      ((intervalIntegrable_of_loc hq_loc u v).mul_continuousOn
        ((continuous_of_locallyAC hf).norm.pow 2).continuousOn)
      ((intervalIntegrable_of_loc hq_loc u v).mul_const R)
      fun t ht ↦ mul_le_mul_of_nonneg_left (hpt t ht) (negPart_nonneg q t)
  calc ∫ t in u..v, q⁻ t * ‖f t‖ ^ 2
    _ ≤ Q * R := hmono.trans (mul_le_mul_of_nonneg_right hq_uv (by positivity))
    _ = (Q * α) * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + (Q * β) * (∫ t in u..v, ‖f t‖ ^ 2) := by
        dsimp [R]; ring
    _ ≤ (1 / 2) * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in u..v, ‖f t‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hQα hpf'_nn) (mul_le_mul_of_nonneg_right hQβ hfsq_nn)

private lemma intervalIntegral_negPart_mul_sq_of_step_le_two {p q : ℝ → ℝ} {f : ℝ → ℂ}
    {a b C : ℝ} (hab : a + 1 ≤ b) (hq_loc : LocallyIntegrable q⁻ volume)
    (hf : LocallyAbsolutelyContinuousOn f univ)
    (hpf' : IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Icc a b) volume)
    (hstep : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → 1 ≤ v - u → v - u ≤ 2 →
      ∫ t in u..v, q⁻ t * ‖f t‖ ^ 2 ≤
        (1 / 2) * (∫ t in u..v, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in u..v, ‖f t‖ ^ 2)) :
    ∫ t in a..b, q⁻ t * ‖f t‖ ^ 2 ≤
      (1 / 2) * (∫ t in a..b, p t * ‖deriv f t‖ ^ 2) + C * (∫ t in a..b, ‖f t‖ ^ 2) := by
  let k : ℕ := Nat.floor (b - a)
  have hk_pos : 0 < k := Nat.floor_pos.mpr (by linarith)
  refine intervalIntegral_negPart_mul_sq_of_partition (by linarith) hk_pos hq_loc hf hpf'
    fun j hj ↦ ?_
  dsimp only
  set h : ℝ := (b - a) / k
  have hh_ge : 1 ≤ h := (one_le_div (Nat.cast_pos.mpr hk_pos)).mpr (Nat.floor_le (by linarith))
  have hh_le : h ≤ 2 := (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    linarith [Nat.lt_floor_add_one (b - a)])
  have hvu : a + ((j + 1 : ℕ) : ℝ) * h - (a + (j : ℝ) * h) = h := by push_cast; ring
  have hkh : (k : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hk_pos.ne')
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj
  exact hstep _ _ (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    (by nlinarith) (by linarith) (by linarith)

private lemma intervalIntegral_inv_p_le_of_memLp_r {p : ℝ → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hinv_r : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal r) volume)
    {N : ℕ} {u v : ℝ} (hNu : (N : ℝ) ≤ u) (huv : u ≤ v) (hlen : v - u ≤ 2) :
    ∫ t in u..v, (p t)⁻¹ ≤ 2 * (∫ t in Ioi (N : ℝ), |(p t)⁻¹| ^ r) ^ (1 / r) := by
  have hr_pos : 0 < r := by linarith
  have h1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hpow_int : Integrable (fun t ↦ |(p t)⁻¹| ^ r) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr_pos.le] using
      hinv_r.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
  have hinv_ioc := (intervalIntegrable_of_loc (hinv_r.locallyIntegrable h1r) u v).1
  have habs_le : ∫ t in u..v, (p t)⁻¹ ≤ ∫ t in Ioc u v, |(p t)⁻¹| := by
    rw [intervalIntegral.integral_of_le huv]
    exact integral_mono hinv_ioc hinv_ioc.abs fun _ ↦ le_abs_self _
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1r
    (f := fun t ↦ (p t)⁻¹) (μ := volume.restrict (Ioc u v)) hinv_r.aestronglyMeasurable.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hinv_r.aestronglyMeasurable.restrict] at hcomp
  have hr_eq : eLpNorm (fun t ↦ (p t)⁻¹) (ENNReal.ofReal r) (volume.restrict (Ioi (N : ℝ))) =
      (ENNReal.ofReal (∫ t in Ioi (N : ℝ), |(p t)⁻¹| ^ r)) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top hinv_r.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hr_pos.le,
      ofReal_integral_eq_lintegral_ofReal hpow_int.integrableOn (.of_forall fun _ ↦ by positivity)]
    exact congrArg (· ^ (1 / r)) (lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le])
  have h1_eq : ENNReal.ofReal (∫ t in Ioc u v, |(p t)⁻¹|) = ∫⁻ t in Ioc u v, ‖(p t)⁻¹‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hinv_ioc.abs (.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm
  rw [← h1_eq, show (volume.restrict (Ioc u v)) univ = ENNReal.ofReal (v - u) by
    simp [Real.volume_Ioc], ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr_pos.le] at hcomp
  have hbound : ENNReal.ofReal (∫ t in Ioc u v, |(p t)⁻¹|) ≤
      (ENNReal.ofReal (∫ t in Ioi (N : ℝ), |(p t)⁻¹| ^ r)) ^ (1 / r) *
        ENNReal.ofReal (v - u) ^ (1 - 1 / r) :=
    hcomp.trans (hr_eq ▸ mul_le_mul_left (eLpNorm_mono_measure _
      (Measure.restrict_mono (s := Ioc u v) (s' := Ioi (N : ℝ))
        (fun _ ht ↦ lt_of_le_of_lt hNu ht.1) le_rfl)) _)
  have h0 : 0 ≤ 1 - 1 / r := sub_nonneg.mpr (div_le_one_of_le₀ hr hr_pos.le)
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg h0 ENNReal.ofReal_ne_top)) hbound
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] at hto
  have h1le : 1 - 1 / r ≤ 1 := by linarith [div_pos one_pos hr_pos]
  have hv_le : (v - u) ^ (1 - 1 / r) ≤ 2 :=
    (Real.rpow_le_rpow (sub_nonneg.mpr huv) hlen h0).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1le).trans_eq (Real.rpow_one 2))
  exact (habs_le.trans hto).trans
    ((mul_le_mul_of_nonneg_left hv_le (by positivity)).trans_eq (mul_comm _ _))

/-- Right-ray relative form bound for the negative part $q^-$ of a uniformly local $L^1$ potential:
there exist $N_0 \in \mathbb{N}$ and $C \ge 0$ such that for all $b \ge N_0 + 1$ and all
$f \in AC_{\mathrm{loc}}(\mathbb{R})$ with $p \lvert f' \rvert^2 \in L^1([N_0, b])$,
$\int_{N_0}^b q^- \lvert f \rvert^2 \le \frac{1}{2} \int_{N_0}^b p \lvert f' \rvert^2 +
C \int_{N_0}^b \lvert f \rvert^2$. -/
theorem exists_ray_negPart_bound_right {p q : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hinv : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun t ↦ (p t)⁻¹) η volume)
    (hq : MemUnitUlocL1 q) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℝ), (N₀ : ℝ) + 1 ≤ b →
        ∀ (f : ℝ → ℂ),
          LocallyAbsolutelyContinuousOn f Set.univ →
          IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Set.Icc (N₀ : ℝ) b) volume →
          ∫ t in (N₀ : ℝ)..b, q⁻ t * ‖f t‖ ^ 2 ≤
            (1 / 2) * (∫ t in (N₀ : ℝ)..b, p t * ‖deriv f t‖ ^ 2) +
              C * (∫ t in (N₀ : ℝ)..b, ‖f t‖ ^ 2) := by
  obtain ⟨η, hη1, hinv_η⟩ := hinv
  set Q : ℝ := unitUlocL1Norm q⁻
  have hQ_nn : 0 ≤ Q := unitUlocL1Norm_nonneg q⁻
  by_cases htop : η = ⊤
  · subst htop
    set M := (eLpNorm (fun t ↦ (p t)⁻¹) ⊤ volume).toReal
    set ε : ℝ := (2 * (3 * Q * M + 1))⁻¹
    have hε_pos : 0 < ε := by positivity
    refine ⟨0, 3 * Q * (1 + ε⁻¹), by positivity, fun b hb f hf hpf' ↦ ?_⟩
    refine intervalIntegral_negPart_mul_sq_of_step_le_two hb hq.negPart.locallyIntegrable hf hpf'
      fun u v hu huv hv hlen1 hlen2 ↦ ?_
    refine intervalIntegral_negPart_mul_sq_of_sub_bound (Q := 3 * Q) (α := ε * M) (β := 1 + ε⁻¹)
      huv.le hp_pos hq.negPart.locallyIntegrable hf
      (intervalIntegral_negPart_le_three_mul hq huv.le hlen2) (by positivity) (by positivity)
      ?_ le_rfl fun x hx ↦ ?_
    · have hpos : 0 < 2 * (3 * Q * M + 1) := by positivity
      calc 3 * Q * (ε * M) = (3 * Q * M) / (2 * (3 * Q * M + 1)) := by dsimp [ε]; field_simp
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    · have h1 := norm_sq_le_eps_of_memLp_top_interval huv hε_pos hf hp_pos hinv_η
        (hpf'.mono_set (Icc_subset_Icc hu hv)) hx
      have hinv_h : (v - u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlen1
      have hfsq_nn : 0 ≤ ∫ t in u..v, ‖f t‖ ^ 2 :=
        intervalIntegral.integral_nonneg huv.le fun _ _ ↦ sq_nonneg _
      nlinarith
  · set r : ℝ := η.toReal
    have hr_ge : 1 ≤ r := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hη1
    have hr_pos : 0 < r := by linarith
    have hinv_r : MemLp (fun t ↦ (p t)⁻¹) (ENNReal.ofReal r) volume :=
      (ENNReal.ofReal_toReal htop).symm ▸ hinv_η
    have hpow_int : Integrable (fun t ↦ |(p t)⁻¹| ^ r) volume := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr_pos.le] using
        hinv_r.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    have htend : Tendsto (fun N : ℕ ↦
        (12 * Q) * (∫ t in Ioi (N : ℝ), |(p t)⁻¹| ^ r) ^ (1 / r)) atTop (𝓝 0) := by
      have hIoi := tendsto_setIntegral_ray_zero hpow_int (fun _ ↦ measurableSet_Ioi)
        (fun t ↦ (eventually_ge_atTop t).mono fun _ hx ↦ not_lt.mpr hx)
      have h1 := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / r)).tendsto 0).comp
        (hIoi.comp tendsto_natCast_atTop_atTop)
      rw [Real.zero_rpow (div_pos one_pos hr_pos).ne'] at h1
      simpa using tendsto_const_nhds.mul h1
    obtain ⟨N₀, hN₀⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    set α : ℝ := 4 * (∫ t in Ioi (N₀ : ℝ), |(p t)⁻¹| ^ r) ^ (1 / r)
    refine ⟨N₀, 6 * Q, by positivity, fun b hb f hf hpf' ↦ ?_⟩
    refine intervalIntegral_negPart_mul_sq_of_step_le_two hb hq.negPart.locallyIntegrable hf hpf'
      fun u v hNu huv hv hlen1 hlen2 ↦ ?_
    refine intervalIntegral_negPart_mul_sq_of_sub_bound (Q := 3 * Q) (α := α) (β := 2)
      huv.le hp_pos hq.negPart.locallyIntegrable hf
      (intervalIntegral_negPart_le_three_mul hq huv.le hlen2) (by positivity) (by norm_num)
      (by dsimp [α]; linarith) (by linarith) fun x hx ↦ ?_
    have h1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr_ge
    have h1 := norm_sq_le_of_locallyAC_interval_inv_p huv hf (ae_restrict_of_ae hp_pos)
      ((hinv_r.locallyIntegrable h1r).integrableOn_isCompact isCompact_Icc)
      (hpf'.mono_set (Icc_subset_Icc hNu hv)) hx
    have hinv_uv := intervalIntegral_inv_p_le_of_memLp_r hr_ge hinv_r hNu huv.le hlen2
    have h2 : 2 / (v - u) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpf'_nn := integral_p_deriv_sq_nonneg (f := f) huv.le hp_pos
    have hfsq_nn : 0 ≤ ∫ t in u..v, ‖f t‖ ^ 2 :=
      intervalIntegral.integral_nonneg huv.le fun _ _ ↦ sq_nonneg _
    dsimp [α]; nlinarith

private lemma locallyAC_comp_neg {f : ℝ → ℂ} (hf : LocallyAbsolutelyContinuousOn f univ) :
    LocallyAbsolutelyContinuousOn (fun t ↦ f (-t)) univ := by
  refine locallyAbsolutelyContinuousOn_iff.mpr fun a b hab _ ↦ ?_
  let c : ℝ := min a 0; let d : ℝ := max b 0
  have hc0 : c ≤ 0 := min_le_right a 0; have hd0 : 0 ≤ d := le_max_right b 0
  have hsub : uIcc a b ⊆ uIcc c d := by
    rw [uIcc_of_le hab, uIcc_of_le (hc0.trans hd0)]
    exact Icc_subset_Icc (min_le_left a 0) (le_max_left b 0)
  have hint_df : IntervalIntegrable (fun s ↦ -deriv f (-s)) volume c d := by
    have hac := hf.absolutelyContinuousOnInterval (-c) (-d)
    have h1 := (IntervalIntegrable.iff_comp_neg (a := -c) (b := -d)).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional
    simpa only [neg_neg, Pi.neg_def] using h1.neg
  have hbase : (0 : ℝ) ∈ uIcc c d := by rw [uIcc_of_le (hc0.trans hd0)]; exact ⟨hc0, hd0⟩
  have hac := (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hint_df.absolutelyContinuousOnInterval_intervalIntegral' hbase)
  refine (hac.congr fun t _ ↦ ?_).mono hsub
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_symm, neg_zero, neg_neg,
    (hf.absolutelyContinuousOnInterval 0 (-t)).integral_deriv_eq_sub_of_finiteDimensional]
  abel

private lemma memUnitUlocL1_comp_neg {q : ℝ → ℝ} (hq : MemUnitUlocL1 q) :
    MemUnitUlocL1 (fun t ↦ q (-t)) := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  refine ⟨locallyIntegrable_iff.mpr fun K hK ↦ ?_,
    (eUnitUlocL1Norm_le_iff.mpr fun n ↦ ?_).trans_lt hq.eUnitUlocL1Norm_lt_top⟩
  · have hpre : Neg.neg ⁻¹' (Neg.neg '' K) = K := by ext x; simp
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := q) (s := Neg.neg '' K)).mpr
      (hq.locallyIntegrable.integrableOn_isCompact (hK.image continuous_neg))
    rwa [hpre] at h1
  · have hpre : Neg.neg ⁻¹' Icc ((-(n + 1) : ℤ) : ℝ) (((-(n + 1) : ℤ) : ℝ) + 1) =
        Icc (n : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_preimage, mem_Icc, Int.cast_neg, Int.cast_add, Int.cast_one]
      constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
    have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t ↦ ‖q t‖ₑ) (Icc ((-(n + 1) : ℤ) : ℝ) (((-(n + 1) : ℤ) : ℝ) + 1))
    rw [hpre] at hcomp; exact hcomp.le.trans (le_eUnitUlocL1Norm q (-(n + 1)))

/-- Left-ray relative form bound for the negative part $q^-$ of a uniformly local $L^1$ potential:
there exist $N_0 \in \mathbb{N}$ and $C \ge 0$ such that for all $a \le -N_0 - 1$ and all
$f \in AC_{\mathrm{loc}}(\mathbb{R})$ with $p \lvert f' \rvert^2 \in L^1([a, -N_0])$,
$\int_a^{-N_0} q^- \lvert f \rvert^2 \le \frac{1}{2} \int_a^{-N_0} p \lvert f' \rvert^2 +
C \int_a^{-N_0} \lvert f \rvert^2$. -/
theorem exists_ray_negPart_bound_left {p q : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hinv : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun t ↦ (p t)⁻¹) η volume)
    (hq : MemUnitUlocL1 q) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ℝ), a ≤ -(N₀ : ℝ) - 1 →
        ∀ (f : ℝ → ℂ),
          LocallyAbsolutelyContinuousOn f Set.univ →
          IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Set.Icc a (-(N₀ : ℝ))) volume →
          ∫ t in a..(-(N₀ : ℝ)), q⁻ t * ‖f t‖ ^ 2 ≤
            (1 / 2) * (∫ t in a..(-(N₀ : ℝ)), p t * ‖deriv f t‖ ^ 2) +
              C * (∫ t in a..(-(N₀ : ℝ)), ‖f t‖ ^ 2) := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  obtain ⟨η, hη1, hmem⟩ := hinv
  have hp_neg : ∀ᵐ t ∂volume, 0 < p (-t) := hmp.quasiMeasurePreserving.ae hp_pos
  have hinv_neg : ∃ η' : ℝ≥0∞, 1 ≤ η' ∧ MemLp (fun t ↦ (p (-t))⁻¹) η' volume :=
    ⟨η, hη1, hmem.comp_measurePreserving hmp⟩
  obtain ⟨N₀, C, hC, hbound⟩ := exists_ray_negPart_bound_right (p := fun t ↦ p (-t))
    (q := fun t ↦ q (-t)) hp_neg hinv_neg (memUnitUlocL1_comp_neg hq)
  refine ⟨N₀, C, hC, fun a ha f hf hpf' ↦ ?_⟩
  have hderiv : ∀ t, ‖deriv (fun s ↦ f (-s)) t‖ ^ 2 = ‖deriv f (-t)‖ ^ 2 := fun t ↦ by
    rw [deriv_comp_neg, norm_neg]
  have hpf'_neg : IntegrableOn (fun t ↦ p (-t) * ‖deriv (fun s ↦ f (-s)) t‖ ^ 2)
      (Icc (N₀ : ℝ) (-a)) volume := by
    simp_rw [hderiv]
    have hpre : Neg.neg ⁻¹' Icc a (-(N₀ : ℝ)) = Icc (N₀ : ℝ) (-a) := by
      ext t; simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpf'
  have hres := hbound (-a) (by linarith) (fun t ↦ f (-t)) (locallyAC_comp_neg hf) hpf'_neg
  simp_rw [hderiv] at hres
  have hq_fn : (fun s ↦ q (-s))⁻ = fun t ↦ q⁻ (-t) := funext fun _ ↦ rfl
  rw [hq_fn] at hres
  have hneg_eq : ∀ g : ℝ → ℝ, ∫ t in (N₀ : ℝ)..(-a), g (-t) = ∫ t in a..(-(N₀ : ℝ)), g t :=
    fun g ↦ by
      simpa only [neg_neg] using
        intervalIntegral.integral_comp_neg (a := (N₀ : ℝ)) (b := -a) (f := g)
  rwa [hneg_eq (fun t ↦ q⁻ t * ‖f t‖ ^ 2), hneg_eq (fun t ↦ p t * ‖deriv f t‖ ^ 2),
    hneg_eq (fun t ↦ ‖f t‖ ^ 2)] at hres

private lemma exists_compact_negPart_bound {p q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hinv_loc : LocallyIntegrable (fun t ↦ (p t)⁻¹) volume)
    (hq_loc : LocallyIntegrable q⁻ volume) :
    ∃ C_mid : ℝ, 0 ≤ C_mid ∧
      ∀ (f : ℝ → ℂ), LocallyAbsolutelyContinuousOn f univ →
        IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Icc A B) volume →
        ∫ t in A..B, q⁻ t * ‖f t‖ ^ 2 ≤
          (1 / 2) * (∫ t in A..B, p t * ‖deriv f t‖ ^ 2) + C_mid * (∫ t in A..B, ‖f t‖ ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in A..x, (p t)⁻¹
  have hF_uc : UniformContinuousOn F (Icc A B) := isCompact_Icc.uniformContinuousOn_of_continuous
    (intervalIntegral.continuous_primitive (intervalIntegrable_of_loc hinv_loc) A).continuousOn
  set Q_AB : ℝ := ∫ t in A..B, q⁻ t
  have hQ_nn : 0 ≤ Q_AB := intervalIntegral.integral_nonneg hAB.le fun t _ ↦ negPart_nonneg q t
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hF_uc (4 * (Q_AB + 1))⁻¹ (by positivity)
  let M : ℕ := Nat.floor ((B - A) / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  set h : ℝ := (B - A) / M
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hAB) (Nat.cast_pos.mpr hM_pos)
  have hh_lt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr
    (((div_lt_iff₀ hδ_pos).mp (by
      simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((B - A) / δ))).trans_eq
      (mul_comm _ _))
  refine ⟨Q_AB * (2 / h), by positivity, fun f hf hpf' ↦
    intervalIntegral_negPart_mul_sq_of_partition hAB hM_pos hq_loc hf hpf' fun j hj ↦ ?_⟩
  dsimp only
  set u : ℝ := A + (j : ℝ) * h
  set v : ℝ := A + ((j + 1 : ℕ) : ℝ) * h
  have hvu : v - u = h := by simp only [u, v]; push_cast; ring
  have huv : u < v := by linarith
  have hMh : (M : ℝ) * h = B - A := mul_div_cancel₀ (B - A) (Nat.cast_ne_zero.mpr hM_pos.ne')
  have hu_mem : u ∈ Icc A B := ⟨by dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) j], by
    have hjM : (j : ℝ) ≤ M := Nat.cast_le.mpr hj.le
    have hmul : (j : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hjM hh_pos.le
    dsimp [u]; linarith⟩
  have hv_mem : v ∈ Icc A B := ⟨by dsimp [v]; nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)], by
    have hjM : ((j + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hj
    have hmul : ((j + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hjM hh_pos.le
    dsimp [v]; linarith⟩
  have hinv_uv : ∫ t in u..v, (p t)⁻¹ < (4 * (Q_AB + 1))⁻¹ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_loc hinv_loc A u) (intervalIntegrable_of_loc hinv_loc u v)
    have hF_dist := hδ v hv_mem u hu_mem (by rw [Real.dist_eq, hvu, abs_of_pos hh_pos]; exact hh_lt)
    rw [Real.dist_eq] at hF_dist; dsimp only [F] at hF_dist; linarith [le_abs_self (F v - F u)]
  refine intervalIntegral_negPart_mul_sq_of_sub_bound (Q := Q_AB) (α := 2 * (4 * (Q_AB + 1))⁻¹)
    (β := 2 / h) huv.le hp_pos hq_loc hf
    (intervalIntegral.integral_mono_interval hu_mem.1 huv.le hv_mem.2
      (.of_forall fun t ↦ negPart_nonneg q t) (intervalIntegrable_of_loc hq_loc A B))
    (by positivity) (by positivity) ?_ le_rfl fun x hx ↦ ?_
  · have hpos : 0 < 4 * (Q_AB + 1) := by positivity
    calc Q_AB * (2 * (4 * (Q_AB + 1))⁻¹) = (2 * Q_AB) / (4 * (Q_AB + 1)) := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  · have h1 := norm_sq_le_of_locallyAC_interval_inv_p huv hf (ae_restrict_of_ae hp_pos)
      (hinv_loc.integrableOn_isCompact isCompact_Icc)
      (hpf'.mono_set (Icc_subset_Icc hu_mem.1 hv_mem.2)) hx
    have hpf'_nn := integral_p_deriv_sq_nonneg (f := f) huv.le hp_pos
    rw [hvu] at h1; nlinarith

/-- Global relative form bound for the negative part $q^-$ of a uniformly local $L^1$ potential:
there exists $C_0 \ge 0$ depending only on $(p, q)$ such that for every
$f \in AC_{\mathrm{loc}}(\mathbb{R}) \cap L^2(\mathbb{R})$ with $\sqrt{p}\,f' \in L^2(\mathbb{R})$,
$q^- \lvert f \rvert^2 \in L^1(\mathbb{R})$ and
$\int_{\mathbb{R}} q^- \lvert f \rvert^2 \le \frac{1}{2} \int_{\mathbb{R}} p \lvert f' \rvert^2 +
C_0 \int_{\mathbb{R}} \lvert f \rvert^2$. -/
theorem exists_global_negPart_form_bound {p q : ℝ → ℝ}
    (hp_pos : ∀ᵐ t ∂volume, 0 < p t)
    (hinv : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun t ↦ (p t)⁻¹) η volume)
    (hq : MemUnitUlocL1 q) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (f : ℝ → ℂ),
        LocallyAbsolutelyContinuousOn f Set.univ →
        MemLp f 2 volume →
        MemLp (fun t ↦ ((Real.sqrt (p t) : ℝ) : ℂ) * deriv f t) 2 volume →
        Integrable (fun t ↦ q⁻ t * ‖f t‖ ^ 2) volume ∧
          ∫ t, q⁻ t * ‖f t‖ ^ 2 ≤
            (1 / 2) * (∫ t, p t * ‖deriv f t‖ ^ 2) + C₀ * (∫ t, ‖f t‖ ^ 2) := by
  obtain ⟨N_R, C_R, hCR, hright⟩ := exists_ray_negPart_bound_right hp_pos hinv hq
  obtain ⟨N_L, C_L, hCL, hleft⟩ := exists_ray_negPart_bound_left hp_pos hinv hq
  obtain ⟨η, hη1, hinv_η⟩ := hinv
  have hmid_ex : ∃ C_mid : ℝ, 0 ≤ C_mid ∧
      ∀ (f : ℝ → ℂ), LocallyAbsolutelyContinuousOn f univ →
        IntegrableOn (fun t ↦ p t * ‖deriv f t‖ ^ 2) (Icc (-(N_L : ℝ)) (N_R : ℝ)) volume →
        ∫ t in (-(N_L : ℝ))..(N_R : ℝ), q⁻ t * ‖f t‖ ^ 2 ≤
          (1 / 2) * (∫ t in (-(N_L : ℝ))..(N_R : ℝ), p t * ‖deriv f t‖ ^ 2) +
            C_mid * (∫ t in (-(N_L : ℝ))..(N_R : ℝ), ‖f t‖ ^ 2) := by
    have hle : -(N_L : ℝ) ≤ (N_R : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) N_L, Nat.cast_nonneg (α := ℝ) N_R]
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨0, le_rfl, fun _ _ _ ↦ by simp [heq]⟩
    · exact exists_compact_negPart_bound hlt hp_pos (hinv_η.locallyIntegrable hη1)
        hq.negPart.locallyIntegrable
  obtain ⟨C_mid, _, hmid⟩ := hmid_ex
  set C₀ : ℝ := max (max C_L C_mid) C_R
  have hC₀ : 0 ≤ C₀ := hCR.trans (le_max_right _ _)
  refine ⟨C₀, hC₀, fun f hf hf2 hpf'2 ↦ ?_⟩
  have hf_cont : Continuous f := continuous_of_locallyAC hf
  have hfsq_int := (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp hf2
  have hpf'_int := integrable_p_mul_deriv_sq_of_memLp hp_pos hpf'2
  set B_f : ℝ := (1 / 2) * (∫ t, p t * ‖deriv f t‖ ^ 2) + C₀ * (∫ t, ‖f t‖ ^ 2)
  have hBf_nn : 0 ≤ B_f := by
    have h1 : 0 ≤ ∫ t, p t * ‖deriv f t‖ ^ 2 :=
      integral_nonneg_of_ae (hp_pos.mono fun _ ht ↦ mul_nonneg ht.le (sq_nonneg _))
    have h2 : 0 ≤ ∫ t, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [B_f]; positivity
  have htrunc : ∀ R : ℝ, max ((N_R : ℝ) + 1) ((N_L : ℝ) + 1) ≤ R →
      ∫ t in (-R)..R, q⁻ t * ‖f t‖ ^ 2 ≤ B_f := fun R hR ↦ by
    have h1 := hleft (-R) (by linarith [(le_max_right _ _).trans hR]) f hf hpf'_int.integrableOn
    have h2 := hmid f hf hpf'_int.integrableOn
    have h3 := hright R ((le_max_left _ _).trans hR) f hf hpf'_int.integrableOn
    have hsplit : ∀ {g : ℝ → ℝ}, (∀ u v, IntervalIntegrable g volume u v) →
        ∫ t in (-R)..R, g t = (∫ t in (-R)..(-(N_L : ℝ)), g t) +
          (∫ t in (-(N_L : ℝ))..(N_R : ℝ), g t) + (∫ t in (N_R : ℝ)..R, g t) := fun hi ↦ by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    have hsum_q := hsplit (g := fun t ↦ q⁻ t * ‖f t‖ ^ 2) fun u v ↦
      (intervalIntegrable_of_loc hq.negPart.locallyIntegrable u v).mul_continuousOn
        ((continuous_pow 2).comp hf_cont.norm).continuousOn
    have hsum_p := hsplit fun _ _ ↦ hpf'_int.intervalIntegrable
    have hsum_f := hsplit fun _ _ ↦ hfsq_int.intervalIntegrable
    have hR_nn : -R ≤ R := by linarith [(le_max_left _ _).trans hR, Nat.cast_nonneg (α := ℝ) N_R]
    have hp_le : ∫ t in (-R)..R, p t * ‖deriv f t‖ ^ 2 ≤ ∫ t, p t * ‖deriv f t‖ ^ 2 :=
      (intervalIntegral.integral_of_le hR_nn).trans_le
        (setIntegral_le_integral hpf'_int (hp_pos.mono fun _ ht ↦ mul_nonneg ht.le (sq_nonneg _)))
    have hf_le : ∫ t in (-R)..R, ‖f t‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 :=
      (intervalIntegral.integral_of_le hR_nn).trans_le
        (setIntegral_le_integral hfsq_int (.of_forall fun _ ↦ sq_nonneg _))
    have hnn : ∀ u v : ℝ, u ≤ v → 0 ≤ ∫ t in u..v, ‖f t‖ ^ 2 :=
      fun _ _ h ↦ intervalIntegral.integral_nonneg h fun _ _ ↦ sq_nonneg _
    have hnn1 := hnn (-R) (-(N_L : ℝ)) (by linarith [(le_max_right _ _).trans hR])
    have hnn2 := hnn (-(N_L : ℝ)) (N_R : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) N_L, Nat.cast_nonneg (α := ℝ) N_R])
    have hnn3 := hnn (N_R : ℝ) R (by linarith [(le_max_left _ _).trans hR])
    have hCL0 : C_L ≤ C₀ := (le_max_left C_L C_mid).trans (le_max_left _ _)
    have hCM0 : C_mid ≤ C₀ := (le_max_right C_L C_mid).trans (le_max_left _ _)
    have hCR0 : C_R ≤ C₀ := le_max_right _ _
    dsimp only [B_f]; nlinarith
  have hmeas_g : AEStronglyMeasurable (fun t ↦ q⁻ t * ‖f t‖ ^ 2) volume :=
    hq.negPart.locallyIntegrable.aestronglyMeasurable.mul (hf_cont.norm.pow 2).aestronglyMeasurable
  let R₀ : ℕ := max N_R N_L + 1
  let s : ℕ → Set ℝ := fun n ↦ Ioc (-((n + R₀ : ℕ) : ℝ)) ((n + R₀ : ℕ) : ℝ)
  have hs_mono : Monotone s := fun _ _ hij ↦ Ioc_subset_Ioc
    (neg_le_neg (by exact_mod_cast Nat.add_le_add_right hij R₀))
    (by exact_mod_cast Nat.add_le_add_right hij R₀)
  have hnn_g : ∀ t, 0 ≤ q⁻ t * ‖f t‖ ^ 2 := fun t ↦ mul_nonneg (negPart_nonneg q t) (sq_nonneg _)
  have hlint_le : ∫⁻ t, ‖q⁻ t * ‖f t‖ ^ 2‖ₑ ≤ ENNReal.ofReal B_f := by
    have h1 := lintegral_iSup' (fun n ↦ hmeas_g.eNorm.indicator measurableSet_Ioc)
      (.of_forall fun t _ _ hij ↦ indicator_le_indicator_of_subset (hs_mono hij) (fun _ ↦ bot_le) t)
    simp only [lintegral_indicator measurableSet_Ioc] at h1
    have hpt : ∫⁻ t, ‖q⁻ t * ‖f t‖ ^ 2‖ₑ = ⨆ n : ℕ, ∫⁻ t in s n, ‖q⁻ t * ‖f t‖ ^ 2‖ₑ := by
      rw [← h1]
      refine lintegral_congr fun t ↦ (le_antisymm (iSup_le fun _ ↦
        indicator_le_self' (fun _ _ ↦ bot_le) t) ?_).symm
      obtain ⟨n, hn⟩ := exists_nat_gt |t|
      have hlt : |t| < ((n + R₀ : ℕ) : ℝ) := hn.trans_le (by exact_mod_cast Nat.le_add_right n R₀)
      have hmem : t ∈ s n := ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      exact (Set.indicator_of_mem hmem (fun x ↦ ‖q⁻ x * ‖f x‖ ^ 2‖ₑ)).symm.trans_le
        (le_iSup (fun k ↦ (s k).indicator (fun x ↦ ‖q⁻ x * ‖f x‖ ^ 2‖ₑ) t) n)
    rw [hpt]
    refine iSup_le fun n ↦ ?_
    set R : ℝ := ((n + R₀ : ℕ) : ℝ)
    have h3 : (R₀ : ℝ) ≤ R := by dsimp [R]; exact_mod_cast Nat.le_add_left R₀ n
    have h1 : (N_R : ℝ) + 1 ≤ R₀ := by
      dsimp [R₀]; exact_mod_cast Nat.add_le_add_right (le_max_left N_R N_L) 1
    have h2 : (N_L : ℝ) + 1 ≤ R₀ := by
      dsimp [R₀]; exact_mod_cast Nat.add_le_add_right (le_max_right N_R N_L) 1
    have hint_sn : IntegrableOn (fun t ↦ q⁻ t * ‖f t‖ ^ 2) (s n) volume :=
      ((intervalIntegrable_of_loc hq.negPart.locallyIntegrable (-R) R).mul_continuousOn
        (hf_cont.norm.pow 2).continuousOn).1
    rw [← ofReal_integral_eq_lintegral_enorm hint_sn hnn_g,
      ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) (n + R₀)])]
    exact ENNReal.ofReal_le_ofReal (htrunc R (max_le (h1.trans h3) (h2.trans h3)))
  have hint_global : Integrable (fun t ↦ q⁻ t * ‖f t‖ ^ 2) volume :=
    ⟨hmeas_g, hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint_global, ?_⟩
  rw [← ofReal_integral_eq_lintegral_enorm hint_global hnn_g] at hlint_le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn_g), ENNReal.toReal_ofReal hBf_nn] at hto

end RelativeFormBound

end MeasureTheory.SturmLiouville
