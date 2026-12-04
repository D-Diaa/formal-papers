/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FreeLaplacian.Homogeneous
public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Basic
public import PaperLib.Analysis.Wave.EuclideanWave

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Kirchhoff Representation of Three-Dimensional Free Wave Propagators

Identifies the spectral cosine and sine wave propagators `LinearPMap.cosPropagator` and
`LinearPMap.sinPropagator` of the self-adjoint free Laplacian `MeasureTheory.freeLaplacian E` on
`Lp ℂ 2 volume` over a three-dimensional real inner product space `E` (`Module.finrank ℝ E = 3`)
with Kirchhoff's spherical-means wave operator `TauCeti.kirchhoffWaveOp`.

## Main declarations

* `MeasureTheory.hasUpperBound_freeLaplacian_zero`, `MeasureTheory.isNonpositive_freeLaplacian`,
  `MeasureTheory.cosPropagator_freeLaplacian_star`,
  `MeasureTheory.sinPropagator_freeLaplacian_star`,
  `MeasureTheory.ae_im_eq_zero_cosPropagator_freeLaplacian`,
  `MeasureTheory.ae_im_eq_zero_sinPropagator_freeLaplacian`.
* `MeasureTheory.hasCompactSupport_kirchhoffWaveOp`, `MeasureTheory.memLp_two_kirchhoffWaveOp`,
  `MeasureTheory.isHomogeneousH2_kirchhoffWaveOp`,
  `MeasureTheory.memLp_two_laplacian_kirchhoffWaveOp`,
  `MeasureTheory.toLp_kirchhoffWaveOp_mem_freeLaplacian_domain`,
  `MeasureTheory.freeLaplacian_toLp_kirchhoffWaveOp`, `MeasureTheory.im_kirchhoffWaveOp_eq_zero`.
* `MeasureTheory.isMildWaveSol_toLp_kirchhoffWaveOp`,
  `MeasureTheory.cosPropagator_add_sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp`,
  `MeasureTheory.sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp`,
  `MeasureTheory.coeFn_sinPropagator_freeLaplacian_eq_kirchhoffWaveOp`, and `Fin 3` specializations
  plus `MeasureTheory.exists_nontrivial_sinPropagator_freeLaplacian_fin3`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Filter Set Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexInnerProductSpace LinearPMap SchwartzMap
  Laplacian LineDeriv Real Interval

namespace MeasureTheory

/-! ### Nonpositivity and Conjugation Symmetry of Free Wave Propagators -/

section FreePropagators

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The free self-adjoint Laplacian `freeLaplacian E` has upper bound `0`. -/
theorem hasUpperBound_freeLaplacian_zero : (freeLaplacian E).HasUpperBound 0 :=
  (LinearPMap.hasUpperBound_def _ _).mpr fun u ↦ by
    rw [zero_mul, RCLike.re_to_complex]; exact re_inner_freeLaplacian_nonpos u

/-- The free self-adjoint Laplacian `freeLaplacian E` is nonpositive. -/
theorem isNonpositive_freeLaplacian : (freeLaplacian E).IsNonpositive :=
  (LinearPMap.isNonpositive_def _).mpr (hasUpperBound_freeLaplacian_zero E)

variable {E}

private lemma isMildWaveSol_comp_clm_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (S : H →L[ℝ] H)
    (hdom_S : ∀ x : H, x ∈ A.domain → S x ∈ A.domain)
    (hA_S : ∀ x : A.domain, A ⟨S x.1, hdom_S x.1 x.2⟩ = S (A x))
    {u₀ v₀ : H} {u : ℝ → H} (hu : A.IsMildWaveSol u₀ v₀ u) :
    A.IsMildWaveSol (S u₀) (S v₀) (fun t ↦ S (u t)) := by
  obtain ⟨hu_cont, hu_eq⟩ := (LinearPMap.isMildWaveSol_def _ _ _ _).mp hu
  refine (LinearPMap.isMildWaveSol_def _ _ _ _).mpr
    ⟨S.continuous.comp_continuousOn hu_cont, fun r hr ↦ ?_⟩
  obtain ⟨hdom, heq⟩ := hu_eq r hr
  have hint : IntervalIntegrable (fun τ ↦ (r - τ) • u τ) volume 0 r :=
    ((continuousOn_const.sub continuousOn_id).smul
      (hu_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hr
  have hcomm : (∫ τ in (0 : ℝ)..r, (r - τ) • S (u τ)) = S (∫ τ in (0 : ℝ)..r, (r - τ) • u τ) :=
    (intervalIntegral.integral_congr fun τ _ ↦ (S.map_smul (r - τ) (u τ)).symm).trans
      (S.intervalIntegral_comp_comm hint)
  refine ⟨hcomm ▸ hdom_S _ hdom, ?_⟩
  rw [show (⟨∫ τ in (0 : ℝ)..r, (r - τ) • S (u τ), _⟩ : A.domain) =
      ⟨S (∫ τ in (0 : ℝ)..r, (r - τ) • u τ), hdom_S _ hdom⟩ from Subtype.ext hcomm, hA_S ⟨_, hdom⟩]
  simpa only [map_add, S.map_smul] using congrArg S heq

private def starRealCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [NormedStarGroup H]
    (hsmul : ∀ (r : ℝ) (x : H), star ((r : ℂ) • x) = (r : ℂ) • star x) : H →L[ℝ] H :=
  { toFun := star, map_add' := star_add, cont := continuous_star
    map_smul' := fun r x ↦ by simp only [RingHom.id_apply, ← Complex.coe_smul, hsmul] }

private abbrev freeWaveSum (f g : Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    Lp ℂ 2 (volume : Measure E) :=
  LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) t f +
    LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) t g

private lemma cos_add_sin_freeLaplacian_star_nonneg (f g : Lp ℂ 2 (volume : Measure E)) {t : ℝ}
    (ht : 0 ≤ t) : star (freeWaveSum f g t) = freeWaveSum (star f) (star g) t := by
  let S : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    starRealCLM fun r x ↦ by rw [star_smul, RCLike.star_def, Complex.conj_ofReal]
  exact (isMildWaveSol_comp_clm_real S (fun x ↦ (star_mem_freeLaplacian_domain_iff x).mpr)
    freeLaplacian_star (LinearPMap.isMildWaveSol_cos_add_sin (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) f g)).eq_cos_add_sin
    (isSelfAdjoint_freeLaplacian E) (hasUpperBound_freeLaplacian_zero E) ht

private lemma cos_add_sin_freeLaplacian_star (f g : Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    star (freeWaveSum f g t) = freeWaveSum (star f) (star g) t := by
  rcases le_or_gt 0 t with ht | ht
  · exact cos_add_sin_freeLaplacian_star_nonneg f g ht
  · simpa only [freeWaveSum, LinearPMap.cosPropagator_neg, LinearPMap.sinPropagator_neg,
      neg_apply, star_neg, map_neg, neg_neg] using
      cos_add_sin_freeLaplacian_star_nonneg f (-g) (neg_pos.mpr ht).le

/-- Complex-conjugation symmetry of the free wave cosine propagator on `L²(E)`. -/
theorem cosPropagator_freeLaplacian_star (f : Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (star f) =
      star (LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t f) := by
  simpa [freeWaveSum] using (cos_add_sin_freeLaplacian_star f 0 t).symm

/-- Complex-conjugation symmetry of the free wave sine propagator on `L²(E)`. -/
theorem sinPropagator_freeLaplacian_star (g : Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (star g) =
      star (LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t g) := by
  simpa [freeWaveSum] using (cos_add_sin_freeLaplacian_star 0 g t).symm

private lemma star_eq_self_iff_ae_im_eq_zero (u : Lp ℂ 2 (volume : Measure E)) :
    star u = u ↔ ∀ᵐ x ∂volume, ((u : E → ℂ) x).im = 0 := by
  rw [Lp.ext_iff]; constructor <;> intro h <;> filter_upwards [Lp.coeFn_star u, h] with x h1 h2
  · exact Complex.conj_eq_iff_im.mp (by simpa only [h1, Pi.star_apply, RCLike.star_def] using h2)
  · rw [h1, Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im.mpr h2]

/-- Real-valuedness preservation of the free wave cosine propagator on `L²(E)`. -/
theorem ae_im_eq_zero_cosPropagator_freeLaplacian {f : Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ x ∂volume, ((f : E → ℂ) x).im = 0) (t : ℝ) :
    ∀ᵐ x ∂volume, (((LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) t f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero _).mp <|
    (cosPropagator_freeLaplacian_star f t).symm.trans <|
      congrArg _ ((star_eq_self_iff_ae_im_eq_zero f).mpr hf)

/-- Real-valuedness preservation of the free wave sine propagator on `L²(E)`. -/
theorem ae_im_eq_zero_sinPropagator_freeLaplacian {g : Lp ℂ 2 (volume : Measure E)}
    (hg : ∀ᵐ x ∂volume, ((g : E → ℂ) x).im = 0) (t : ℝ) :
    ∀ᵐ x ∂volume, (((LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) t g : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero _).mp <|
    (sinPropagator_freeLaplacian_star g t).symm.trans <|
      congrArg _ ((star_eq_self_iff_ae_im_eq_zero g).mpr hg)

end FreePropagators

/-! ### Compact Support and `H²(E)` Regularity of Kirchhoff Wave Operators -/

section KirchhoffRegularity

open TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_schwartz_lineDerivOp_mul_eq_neg {w : E → ℂ} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) (φ : 𝓢(E, ℂ)) (v : E) :
    ∫ x : E, (∂_{v} φ) x * w x = -∫ x : E, φ x * fderiv ℝ w x v := by
  have hdw_cont : Continuous (fun x : E ↦ fderiv ℝ w x v) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdw_supp : HasCompactSupport (fun x : E ↦ fderiv ℝ w x v) :=
    (hwc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L v) rfl
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure E))
    ((hdw_cont.mul φ.continuous).integrable_of_hasCompactSupport hdw_supp.mul_right)
    ((hw.continuous.mul (∂_{v} φ).continuous).integrable_of_hasCompactSupport hwc.mul_right)
    ((hw.continuous.mul φ.continuous).integrable_of_hasCompactSupport hwc.mul_right)
    (fun x _ ↦ (hw.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
    (fun x _ ↦ ((φ.smooth 1).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
  simp only [ContinuousLinearMap.mul_apply'] at hibp
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans
    (hibp.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))))

private lemma integral_schwartz_laplacian_mul_eq {u : E → ℂ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (φ : 𝓢(E, ℂ)) :
    ∫ x : E, (Δ φ) x * u x = ∫ x : E, φ x * Δ u x := by
  let b := stdOrthonormalBasis ℝ E
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hui : ∀ i, ContDiff ℝ 1 (fun y : E ↦ fderiv ℝ u y (b i)) := fun i ↦
    hu1.clm_apply contDiff_const
  have huci : ∀ i, HasCompactSupport (fun y : E ↦ fderiv ℝ u y (b i)) := fun i ↦
    (huc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L (b i)) rfl
  have hint2 : ∀ i, Integrable
      (fun x : E ↦ φ x * fderiv ℝ (fun y : E ↦ fderiv ℝ u y (b i)) x (b i)) volume := fun i ↦
    (φ.continuous.mul (((hui i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (((huci i).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L (b i)) rfl).mul_left
  rw [SchwartzMap.laplacian_eq_sum b φ]; simp only [sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ (((∂_{b i} (∂_{b i} φ)).continuous).mul
    hu.continuous).integrable_of_hasCompactSupport huc.mul_left]
  simp_rw [fun i ↦ (integral_schwartz_lineDerivOp_mul_eq_neg (hu.of_le (by norm_num)) huc
      (∂_{b i} φ) (b i)).trans
    ((congrArg Neg.neg (integral_schwartz_lineDerivOp_mul_eq_neg (hui i) (huci i) φ (b i))).trans
      (neg_neg _))]
  rw [← integral_finsetSum _ fun i _ ↦ hint2 i]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  beta_reduce; rw [← Finset.mul_sum,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu1.differentiable one_ne_zero x)]

private lemma laplacian_boundedCont_eq_toLp {u : E → ℂ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (hcb : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C)
    (hΔ_lp : MemLp (Δ u) 2 (volume : Measure E)) :
    Δ (boundedContToTemperedDistribution u hcb) = (hΔ_lp.toLp (Δ u) : 𝓢'(E, ℂ)) := by
  ext φ
  rw [TemperedDistribution.laplacian_apply_apply, boundedContToTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, integral_schwartz_laplacian_mul_eq hu huc φ]
  exact integral_congr_ae (hΔ_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, smul_eq_mul])

private lemma isHomogeneousH2_of_contDiff_two_of_hasCompactSupport {u : E → ℂ}
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    IsHomogeneousH2 u := by
  have hcb : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C :=
    ⟨hu.continuous, huc.exists_bound_of_continuous hu.continuous⟩
  refine (isHomogeneousH2_iff u).mpr ⟨hcb, fun v ↦ ?_,
    ⟨(hu.continuous_laplacian.memLp_of_hasCompactSupport huc.laplacian).toLp (Δ u),
      laplacian_boundedCont_eq_toLp hu huc hcb _⟩⟩
  have hdv_lp : MemLp (fun x : E ↦ fderiv ℝ u x v) 2 (volume : Measure E) :=
    (((hu.of_le (by norm_num) : ContDiff ℝ 1 u).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      ((huc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L v) rfl)
  refine ⟨hdv_lp.toLp _, ?_⟩; ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, boundedContToTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  simp only [neg_apply, neg_mul, integral_neg,
    integral_schwartz_lineDerivOp_mul_eq_neg (hu.of_le (by norm_num)) huc φ v, neg_neg]
  exact integral_congr_ae (hdv_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, smul_eq_mul])

private lemma homogLaplacian_of_contDiff_two_of_hasCompactSupport {u : E → ℂ}
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (hΔ_lp : MemLp (Δ u) 2 (volume : Measure E)) :
    homogLaplacian u (isHomogeneousH2_of_contDiff_two_of_hasCompactSupport hu huc) =
      hΔ_lp.toLp (Δ u) :=
  homogLaplacian_eq_of_toTemperedDistribution_eq _ (laplacian_boundedCont_eq_toLp hu huc _ hΔ_lp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_support_subset_closedBall {F : Type*} [Zero F] {f g : E → F}
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ Function.support f ⊆ closedBall 0 R ∧ Function.support g ⊆ closedBall 0 R := by
  obtain ⟨Rf, hRf⟩ := hfc.isBounded.subset_closedBall (0 : E)
  obtain ⟨Rg, hRg⟩ := hgc.isBounded.subset_closedBall (0 : E)
  exact ⟨max 0 (max Rf Rg), le_max_left _ _,
    (subset_tsupport f).trans (hRf.trans (closedBall_subset_closedBall
      ((le_max_left Rf Rg).trans (le_max_right 0 _)))),
    (subset_tsupport g).trans (hRg.trans (closedBall_subset_closedBall
      ((le_max_right Rf Rg).trans (le_max_right 0 _))))⟩

private lemma kirchhoffWaveOp_eq_zero_outside_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ 1 f) {R : ℝ}
    (hsupp_f : Function.support f ⊆ closedBall 0 R)
    (hsupp_g : Function.support g ⊆ closedBall 0 R) (t : ℝ) {x : E}
    (hx : x ∉ closedBall (0 : E) (R + |t|)) :
    TauCeti.kirchhoffWaveOp f g 0 t x = 0 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  refine TauCeti.kirchhoffWaveOp_eq_zero_of_abs_sub_lt hf hsupp_f hsupp_g ?_
  rw [sub_zero, sub_zero]; linarith

/-- Finite propagation speed preserves compact spatial support for `TauCeti.kirchhoffWaveOp`. -/
theorem hasCompactSupport_kirchhoffWaveOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (t : ℝ) : HasCompactSupport (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) := by
  obtain ⟨R, -, hsupp_f, hsupp_g⟩ := exists_support_subset_closedBall hfc hgc
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R + |t|))
    fun x hx ↦ by_contra fun hb ↦ hx (kirchhoffWaveOp_eq_zero_outside_ball hf hsupp_f hsupp_g t hb)

/-- Compactly supported `C¹ × C⁰` data yield `TauCeti.kirchhoffWaveOp f g 0 t ∈ L²(E)`. -/
theorem memLp_two_kirchhoffWaveOp {f g : E → ℂ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (t : ℝ) :
    MemLp (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) 2 (volume : Measure E) :=
  ((TauCeti.contDiff_kirchhoffWaveOp (k := 0) hf (contDiff_zero.mpr hg) 0).continuous.comp
    (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (hasCompactSupport_kirchhoffWaveOp hf hfc hgc t)

/-- Compactly supported `C³ × C²` data yield `IsHomogeneousH2 (kirchhoffWaveOp f g 0 t)`. -/
theorem isHomogeneousH2_kirchhoffWaveOp {f g : E → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (t : ℝ) :
    IsHomogeneousH2 (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) :=
  isHomogeneousH2_of_contDiff_two_of_hasCompactSupport
    ((TauCeti.contDiff_kirchhoffWaveOp (k := 2) hf hg 0).comp (contDiff_const.prodMk contDiff_id))
    (hasCompactSupport_kirchhoffWaveOp (hf.of_le (by norm_num)) hfc hgc t)

/-- Compactly supported `C³ × C²` data yield `Δ (kirchhoffWaveOp f g 0 t) ∈ L²(E)`. -/
theorem memLp_two_laplacian_kirchhoffWaveOp {f g : E → ℂ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (t : ℝ) :
    MemLp (Δ (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x)) 2 (volume : Measure E) :=
  (((TauCeti.contDiff_kirchhoffWaveOp (k := 2) hf hg 0).comp
    (contDiff_const.prodMk contDiff_id)).continuous_laplacian).memLp_of_hasCompactSupport
    (hasCompactSupport_kirchhoffWaveOp (hf.of_le (by norm_num)) hfc hgc t).laplacian

/-- Compactly supported `C³ × C²` data map into `(freeLaplacian E).domain` at every `t : ℝ`. -/
theorem toLp_kirchhoffWaveOp_mem_freeLaplacian_domain {f g : E → ℂ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (t : ℝ)
    (hu_lp : MemLp (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) 2 (volume : Measure E)) :
    hu_lp.toLp (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) ∈ (freeLaplacian E).domain :=
  toLp_mem_freeLaplacian_domain_of_isHomogeneousH2
    (isHomogeneousH2_kirchhoffWaveOp hf hg hfc hgc t) hu_lp

/-- Action of `freeLaplacian E` on `TauCeti.kirchhoffWaveOp` for `C³ × C²` compactly supported
initial data. -/
theorem freeLaplacian_toLp_kirchhoffWaveOp {f g : E → ℂ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (t : ℝ)
    (hu_lp : MemLp (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) 2 (volume : Measure E)) :
    freeLaplacian E ⟨hu_lp.toLp (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x),
        toLp_kirchhoffWaveOp_mem_freeLaplacian_domain hf hg hfc hgc t hu_lp⟩ =
      (memLp_two_laplacian_kirchhoffWaveOp hf hg hfc hgc t).toLp
        (Δ (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x)) := by
  rw [freeLaplacian_toLp_eq_homogLaplacian (isHomogeneousH2_kirchhoffWaveOp hf hg hfc hgc t) hu_lp]
  exact homogLaplacian_of_contDiff_two_of_hasCompactSupport
    ((TauCeti.contDiff_kirchhoffWaveOp (k := 2) hf hg 0).comp (contDiff_const.prodMk contDiff_id))
    (hasCompactSupport_kirchhoffWaveOp (hf.of_le (by norm_num)) hfc hgc t)
    (memLp_two_laplacian_kirchhoffWaveOp hf hg hfc hgc t)

/-- Pointwise real-valuedness preservation of `TauCeti.kirchhoffWaveOp` for `C¹ × C⁰` data. -/
theorem im_kirchhoffWaveOp_eq_zero {f g : E → ℂ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_im : ∀ y : E, (f y).im = 0) (hg_im : ∀ y : E, (g y).im = 0) (τ₀ τ : ℝ) (x : E) :
    (TauCeti.kirchhoffWaveOp f g τ₀ τ x).im = 0 := by
  have hm : Continuous (fun θ : sphere (0 : E) 1 ↦ x + (τ - τ₀) • (θ : E)) :=
    continuous_const.add (continuous_const.smul continuous_subtype_val)
  have him_int : ∀ {F : sphere (0 : E) 1 → ℂ}, Continuous F → (∀ θ, (F θ).im = 0) →
      (∫ θ : sphere (0 : E) 1, F θ ∂(volume : Measure E).toSphere).im = 0 := fun hF h0 ↦ by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]; simp [h0]
  have hdf_im : ∀ (y : E) (v : E), (fderiv ℝ f y v).im = 0 := fun y v ↦ by
    have hcomp : Complex.imCLM ∘ f = 0 := funext fun z ↦ by simp [hf_im z]
    have hfd := Complex.imCLM.hasFDerivAt.comp y (hf.differentiable one_ne_zero y).hasFDerivAt
    rw [hcomp] at hfd
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (hfd.unique (hasFDerivAt_const (0 : ℝ) y)) v
  rw [TauCeti.kirchhoffWaveOp_eq_expanded hf, TauCeti.kirchhoffWaveOpExpanded_def,
    TauCeti.sphericalMean_eq_integral, TauCeti.radialDerivSphericalMean_eq_integral,
    TauCeti.sphericalMean_eq_integral, ← Complex.imCLM_apply]
  simp only [map_add, Complex.imCLM.map_smul, Complex.imCLM_apply]
  rw [him_int (F := fun θ ↦ f (x + (τ - τ₀) • (θ : E))) (hf.continuous.comp hm) fun _ ↦ hf_im _,
    him_int (F := fun θ ↦ fderiv ℝ f (x + (τ - τ₀) • (θ : E)) (θ : E))
      (((hf.continuous_fderiv one_ne_zero).comp hm).clm_apply continuous_subtype_val)
      fun _ ↦ hdf_im _ _,
    him_int (F := fun θ ↦ g (x + (τ - τ₀) • (θ : E))) (hg.comp hm) fun _ ↦ hg_im _]
  simp

end KirchhoffRegularity

/-! ### Mild Wave Equation and Three-Dimensional Propagator Identification -/

section KirchhoffMildAndPropagators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma mild_step_of_forall_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} {u₀ v₀ : H}
    {V : ℝ → H} {t : ℝ} (ht : 0 ≤ t) (hV : ContinuousOn V (Set.Icc 0 t))
    {W : H} (hW_dom : W ∈ A.domain)
    (hinner : ∀ ψ : H, ∫ s in (0 : ℝ)..t, ⟪ψ, ((t - s : ℝ) : ℂ) • V s⟫_ℂ = ⟪ψ, W⟫_ℂ)
    (hAW : V t = u₀ + (t : ℂ) • v₀ + A ⟨W, hW_dom⟩) :
    ∃ hdom : (∫ s in (0 : ℝ)..t, (t - s) • V s) ∈ A.domain,
      V t = u₀ + t • v₀ + A ⟨∫ s in (0 : ℝ)..t, (t - s) • V s, hdom⟩ := by
  have hI_eq : (∫ s in (0 : ℝ)..t, (t - s) • V s) = W := by
    refine ext_inner_left ℂ fun ψ ↦ ?_
    have hint : IntervalIntegrable (fun s ↦ (t - s) • V s) volume 0 t :=
      ((continuousOn_const.sub continuousOn_id).smul hV).intervalIntegrable_of_Icc ht
    have hcomm := ((innerSL ℂ ψ).intervalIntegral_comp_comm hint).symm
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, ← hinner ψ]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← Complex.coe_smul]
  refine ⟨hI_eq ▸ hW_dom, ?_⟩
  rw [show (⟨∫ s in (0 : ℝ)..t, (t - s) • V s, _⟩ : A.domain) = ⟨W, hW_dom⟩ from
    Subtype.ext hI_eq, ← Complex.coe_smul]
  exact hAW

private lemma integrable_comap_subtype_of_compact {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {s : Set X} (hs_meas : MeasurableSet s) (hs_comp : IsCompact s)
    {f : X → ℝ} (hf : ContinuousOn f s) :
    Integrable (fun y : s ↦ f y.1) (Measure.comap Subtype.val μ) := by
  change Integrable (f ∘ Subtype.val) (Measure.comap Subtype.val μ)
  rw [← (MeasurableEmbedding.subtype_coe hs_meas).integrable_map_iff, map_comap_subtype_coe hs_meas]
  exact hf.integrableOn_compact hs_comp

private lemma continuous_toLp_of_cont_of_support_ball {v : ℝ → E → ℂ} {R : ℝ}
    (hv_cont : Continuous (fun p : ℝ × E ↦ v p.1 p.2))
    (hv_supp : ∀ (t : ℝ) (x : E), x ∉ closedBall (0 : E) (R + |t|) → v t x = 0)
    (hv_lp : ∀ t : ℝ, MemLp (v t) 2 (volume : Measure E)) :
    Continuous (fun t : ℝ ↦ (hv_lp t).toLp (v t)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let K : Set E := closedBall (0 : E) (R + (|t₀| + 1))
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let μK : Measure K := Measure.comap Subtype.val (volume : Measure E)
  have h1_int : Integrable (fun _ : K ↦ (1 : ℝ)) μK :=
    integrable_comap_subtype_of_compact isClosed_closedBall.measurableSet
      (isCompact_closedBall _ _) continuousOn_const
  let G : ℝ → ℝ := fun t ↦ ∫ y : K, (1 : ℝ) • ‖v t y.1 - v t₀ y.1‖ ^ 2 ∂μK
  have hG_cont : Continuous G := contDiff_zero.mp <| contDiffOn_univ.mp <|
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 0) h1_int continuous_subtype_val
      isOpen_univ (contDiffOn_zero.mpr ((((hv_cont.sub
        (hv_cont.comp (continuous_const.prodMk continuous_snd))).norm).pow 2).continuousOn))
      (fun _ _ _ ↦ mem_univ _)
  let U : ℝ → Lp ℂ 2 (volume : Measure E) := fun t ↦ (hv_lp t).toLp (v t)
  have hnorm_sq : ∀ᶠ t in 𝓝 t₀, ‖U t - U t₀‖ ^ 2 = G t := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have htabs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hae : (fun x : E ↦ Complex.reCLM ⟪((U t - U t₀ : Lp ℂ 2 volume) : E → ℂ) x,
        ((U t - U t₀ : Lp ℂ 2 volume) : E → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : E ↦ ‖v t x - v t₀ x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (U t) (U t₀), (hv_lp t).coeFn_toLp,
        (hv_lp t₀).coeFn_toLp] with x hsub h1 h2
      rw [Complex.reCLM_apply, hsub, Pi.sub_apply, h1, h2,
        ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hcompl : ∀ x : E, x ∉ K → ‖v t x - v t₀ x‖ ^ 2 = 0 := fun x hxK ↦ by
      simp [hv_supp t x fun hx ↦ hxK (closedBall_subset_closedBall (by linarith) hx),
        hv_supp t₀ x fun hx ↦ hxK (closedBall_subset_closedBall (by linarith) hx)]
    rw [integral_congr_ae hae, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← integral_subtype_comap isClosed_closedBall.measurableSet (fun x : E ↦ ‖v t x - v t₀ x‖ ^ 2)]
    simp only [G, K, μK, one_smul]
  have htend_sq : Tendsto (fun t ↦ ‖U t - U t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) :=
    ((show G t₀ = 0 by simp [G]) ▸ hG_cont.continuousAt.tendsto).congr'
      (hnorm_sq.mono fun _ h ↦ h.symm)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

private lemma inner_intervalIntegral_toLp_eq {u : ℝ → E → ℂ} {R : ℝ}
    (hu_cont : Continuous (fun p : ℝ × E ↦ u p.1 p.2))
    (hu_supp : ∀ (s : ℝ) (x : E), x ∉ closedBall (0 : E) (R + |s|) → u s x = 0)
    (hu_lp : ∀ s : ℝ, MemLp (u s) 2 (volume : Measure E)) {t : ℝ} (ht : 0 ≤ t)
    {w : E → ℂ} (hw_eq : ∀ x : E, w x = ∫ s in (0 : ℝ)..t, (t - s) • u s x)
    (hw_lp : MemLp w 2 (volume : Measure E)) (ψ : Lp ℂ 2 (volume : Measure E)) :
    ∫ s in (0 : ℝ)..t, ⟪ψ, ((t - s : ℝ) : ℂ) • (hu_lp s).toLp (u s)⟫_ℂ =
      ⟪ψ, hw_lp.toLp w⟫_ℂ := by
  let B : Set E := closedBall (0 : E) (R + t)
  have hku : Continuous (fun p : ℝ × E ↦ (t - p.1) • u p.1 p.2) :=
    (continuous_const.sub continuous_fst).smul hu_cont
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) (R + t)))
    |>.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) t ×ˢ B) hku.continuousOn
  let M : ℝ := max 0 C
  have hψB : Integrable (B.indicator (fun x : E ↦ M * ‖(ψ : E → ℂ) x‖)) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((((Lp.memLp ψ).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall _ _)).norm.const_mul M)
  let Gprod : ℝ × E → ℂ := fun p ↦ ⟪(ψ : E → ℂ) p.2, ((t - p.1 : ℝ) : ℂ) * u p.1 p.2⟫_ℂ
  have hG_int : Integrable Gprod ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod hψB).mono'
      (((Lp.aestronglyMeasurable ψ).comp_snd).inner
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
          hu_cont).aestronglyMeasurable)) ?_
    have hprod_eq : (volume.restrict (Set.Ioc 0 t)).prod (volume : Measure E) =
        (volume.prod (volume : Measure E)).restrict (Set.Ioc 0 t ×ˢ Set.univ) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure E))]
      exact Measure.prod_restrict _ _
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    rw [one_mul]
    by_cases hxB : p.2 ∈ B
    · rw [indicator_of_mem hxB]
      have hbd_u : ‖((t - p.1 : ℝ) : ℂ) * u p.1 p.2‖ ≤ M := by
        rw [← smul_eq_mul, Complex.coe_smul]
        exact (hC p ⟨⟨hp.1.1.le, hp.1.2⟩, hxB⟩).trans (le_max_right 0 C)
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hbd_u (norm_nonneg _)).trans_eq (mul_comm _ _))
    · rw [indicator_of_notMem hxB]
      have hs_abs : |p.1| ≤ t := by rw [abs_of_pos hp.1.1]; exact hp.1.2
      simp [Gprod, hu_supp p.1 p.2 fun hx ↦ hxB (closedBall_subset_closedBall (by linarith) hx)]
  have hLHS : (∫ s in (0 : ℝ)..t, ⟪ψ, ((t - s : ℝ) : ℂ) • (hu_lp s).toLp (u s)⟫_ℂ) =
      ∫ s in Set.Ioc 0 t, ∫ x : E, Gprod (s, x) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((t - s : ℝ) : ℂ) ((hu_lp s).toLp (u s)),
      (hu_lp s).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hRHS : ⟪ψ, hw_lp.toLp w⟫_ℂ = ∫ x : E, ∫ s in Set.Ioc 0 t, Gprod (s, x) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hw_lp.coeFn_toLp] with x hx
    have hint_x : IntegrableOn (fun s : ℝ ↦ (t - s) • u s x) (Set.Ioc 0 t) volume :=
      (((continuous_const.sub continuous_id).smul
        (hu_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
          |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [hx, hw_eq x, intervalIntegral.integral_of_le ht, ← innerSL_apply_apply,
      ← (innerSL ℂ ((ψ : E → ℂ) x)).integral_comp_comm hint_x]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Gprod, ← Complex.coe_smul]
  rw [hLHS, hRHS]; exact integral_integral_swap hG_int

private lemma integral_sub_smul_deriv_deriv_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) • deriv (deriv φ) s = φ t - φ 0 - t • deriv φ 0 := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  let F : ℝ → ℂ := fun s ↦ (t - s) • deriv φ s + φ s
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F ((t - s) • deriv (deriv φ) s) s := by
    intro s _
    have hd_sub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hd_sub.smul (hφ1.differentiable one_ne_zero s).hasDerivAt).add
      (hφ.differentiable (by norm_num) s).hasDerivAt).congr_deriv (by rw [neg_one_smul]; abel)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).smul
      (hφ1.continuous_deriv le_rfl)).intervalIntegrable 0 t)]
  simp only [F, sub_self, zero_smul, zero_add, sub_zero]; abel

private lemma kirchhoffWaveOp_neg_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ 1 f) (t : ℝ) (x : E) :
    TauCeti.kirchhoffWaveOp f g 0 (-t) x = TauCeti.kirchhoffWaveOp f (-g) 0 t x := by
  rw [TauCeti.kirchhoffWaveOp_eq_expanded hf, TauCeti.kirchhoffWaveOp_eq_expanded hf,
    TauCeti.kirchhoffWaveOpExpanded_def, TauCeti.kirchhoffWaveOpExpanded_def]
  simp only [sub_zero, TauCeti.sphericalMean_neg_radius,
    TauCeti.radialDerivSphericalMean_neg_radius hf, TauCeti.sphericalMean_neg,
    neg_smul, smul_neg, neg_neg]

/-- **Mild wave equation for the 3D Kirchhoff wave operator**: in three dimensions
(`Module.finrank ℝ E = 3`), for `f ∈ C_c³(E, ℂ)` and `g ∈ C_c²(E, ℂ)`, the `L²(E)` curve
`t ↦ toLp (kirchhoffWaveOp f g 0 t)` is a mild wave solution for `freeLaplacian E` with initial
data `(toLp f, toLp g)`. -/
theorem isMildWaveSol_toLp_kirchhoffWaveOp (hdim : Module.finrank ℝ E = 3)
    {f g : E → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf_lp : MemLp f 2 (volume : Measure E)) (hg_lp : MemLp g 2 (volume : Measure E)) :
    (freeLaplacian E).IsMildWaveSol (hf_lp.toLp f) (hg_lp.toLp g)
      (fun t ↦ (memLp_two_kirchhoffWaveOp (hf.of_le (by norm_num)) hg.continuous hfc hgc t).toLp
        (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨R, -, hsupp_f, hsupp_g⟩ := exists_support_subset_closedBall hfc hgc
  let u : ℝ → E → ℂ := fun s x ↦ TauCeti.kirchhoffWaveOp f g 0 s x
  have hu_c2 : ContDiff ℝ 2 (fun p : ℝ × E ↦ u p.1 p.2) :=
    TauCeti.contDiff_kirchhoffWaveOp (k := 2) hf hg 0
  have hu_supp : ∀ (s : ℝ) (x : E), x ∉ closedBall (0 : E) (R + |s|) → u s x = 0 :=
    fun s _ hx ↦ kirchhoffWaveOp_eq_zero_outside_ball hf1 hsupp_f hsupp_g s hx
  let hu_lp : ∀ s : ℝ, MemLp (u s) 2 (volume : Measure E) :=
    fun s ↦ memLp_two_kirchhoffWaveOp hf1 hg.continuous hfc hgc s
  have hU_cont : Continuous (fun s ↦ (hu_lp s).toLp (u s)) :=
    continuous_toLp_of_cont_of_support_ball hu_c2.continuous hu_supp hu_lp
  refine (LinearPMap.isMildWaveSol_def _ _ _ _).mpr ⟨hU_cont.continuousOn, fun t ht ↦ ?_⟩
  let α := Set.Icc (0 : ℝ) t
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let μα : Measure α := Measure.comap Subtype.val (volume : Measure ℝ)
  have hgα_int : Integrable (fun s : α ↦ t - s.1) μα :=
    integrable_comap_subtype_of_compact measurableSet_Icc isCompact_Icc
      (continuous_const.sub continuous_id).continuousOn
  let w : E → ℂ := fun x ↦ ∫ s in (0 : ℝ)..t, (t - s) • u s x
  have hw_eq_α : w = fun x : E ↦ ∫ s : α, (t - s.1) • u s.1 x ∂μα := funext fun x ↦ by
    rw [show w x = ∫ s in (0 : ℝ)..t, (t - s) • u s x from rfl,
      intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc (fun s : ℝ ↦ (t - s) • u s x)]
  have hF_c2 : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ u p.2 p.1) univ :=
    (hu_c2.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have hw_c2 : ContDiff ℝ 2 w := hw_eq_α ▸ contDiffOn_univ.mp
    (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 2) hgα_int continuous_subtype_val
      isOpen_univ hF_c2 (fun _ _ _ ↦ mem_univ _))
  have hw_supp : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R + t))
      fun x hx ↦ by_contra fun hxB ↦ hx ?_
    dsimp only [w]; rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_abs : |s| ≤ t := by rw [abs_of_pos hs.1]; exact hs.2
    simp [hu_supp s x fun hx' ↦ hxB (closedBall_subset_closedBall (by linarith) hx')]
  have hw_lp : MemLp w 2 (volume : Measure E) :=
    hw_c2.continuous.memLp_of_hasCompactSupport hw_supp
  have hw_h2 : IsHomogeneousH2 w :=
    isHomogeneousH2_of_contDiff_two_of_hasCompactSupport hw_c2 hw_supp
  have hΔw_lp : MemLp (Δ w) 2 (volume : Measure E) :=
    hw_c2.continuous_laplacian.memLp_of_hasCompactSupport hw_supp.laplacian
  refine mild_step_of_forall_inner ht hU_cont.continuousOn
    (toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 hw_h2 hw_lp)
    (inner_intervalIntegral_toLp_eq hu_c2.continuous hu_supp hu_lp ht (fun _ ↦ rfl) hw_lp) ?_
  rw [freeLaplacian_toLp_eq_homogLaplacian hw_h2 hw_lp,
    homogLaplacian_of_contDiff_two_of_hasCompactSupport hw_c2 hw_supp hΔw_lp]
  have hΔw_eq : ∀ x : E, Δ w x = u t x - f x - t • g x := fun x ↦ by
    have hcomm_Δ : Δ w x = ∫ s in (0 : ℝ)..t, (t - s) • Δ (u s) x := by
      rw [hw_eq_α, TauCeti.laplacian_integral_smul_of_contDiffOn hgα_int continuous_subtype_val
        isOpen_univ hF_c2 (fun _ ↦ mem_univ _),
        integral_subtype_comap measurableSet_Icc (fun s : ℝ ↦ (t - s) • Δ (u s) x),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hφ_c2 : ContDiff ℝ 2 (fun r : ℝ ↦ u r x) :=
      hu_c2.comp (contDiff_id.prodMk (contDiff_const (c := x)))
    have hwave : ∀ s : ℝ, Δ (u s) x = deriv (deriv (fun r : ℝ ↦ u r x)) s := fun s ↦
      (sub_eq_zero.mp (TauCeti.kirchhoffWaveOp_waveEq hdim hf hg 0 s x)).symm
    rw [hcomm_Δ]; simp_rw [hwave]; rw [integral_sub_smul_deriv_deriv_eq hφ_c2 t]; dsimp only [u]
    rw [TauCeti.kirchhoffWaveOp_self hf1 g 0 x,
      TauCeti.deriv_kirchhoffWaveOp_self (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) 0 x]
  refine Lp.ext ?_
  filter_upwards [(hu_lp t).coeFn_toLp, Lp.coeFn_add (hf_lp.toLp f + (t : ℂ) • hg_lp.toLp g)
      (hΔw_lp.toLp (Δ w)), Lp.coeFn_add (hf_lp.toLp f) ((t : ℂ) • hg_lp.toLp g),
    Lp.coeFn_smul (t : ℂ) (hg_lp.toLp g), hf_lp.coeFn_toLp, hg_lp.coeFn_toLp,
    hΔw_lp.coeFn_toLp] with x hu_x hadd1 hadd2 hsmul hf_x hg_x hΔ_x
  rw [hu_x, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsmul, Pi.smul_apply, hf_x, hg_x, hΔ_x,
    hΔw_eq x, ← Complex.coe_smul]; abel

/-- **Kirchhoff representation of the 3D free wave propagators (`L²` equality, all `t : ℝ`)**:
for `Module.finrank ℝ E = 3`, `f ∈ C_c³(E, ℂ)`, `g ∈ C_c²(E, ℂ)`, and every `t : ℝ`,
`Cos_{Δ}(t) (toLp f) + Sin_{Δ}(t) (toLp g) = toLp (kirchhoffWaveOp f g 0 t)`. -/
theorem cosPropagator_add_sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp
    (hdim : Module.finrank ℝ E = 3) {f g : E → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {hf_lp : MemLp f 2 (volume : Measure E)} {hg_lp : MemLp g 2 (volume : Measure E)} (t : ℝ) :
    LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (hf_lp.toLp f) +
      LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (hg_lp.toLp g) =
      (memLp_two_kirchhoffWaveOp (hf.of_le (by norm_num)) hg.continuous hfc hgc t).toLp
        (fun x : E ↦ TauCeti.kirchhoffWaveOp f g 0 t x) := by
  rcases le_or_gt 0 t with ht | ht
  · exact ((isMildWaveSol_toLp_kirchhoffWaveOp hdim hf hg hfc hgc hf_lp hg_lp).eq_cos_add_sin
      (isSelfAdjoint_freeLaplacian E) (hasUpperBound_freeLaplacian_zero E) ht).symm
  · have hpos := ((isMildWaveSol_toLp_kirchhoffWaveOp (f := f) (g := -g) hdim hf hg.neg hfc
      hgc.neg hf_lp hg_lp.neg).eq_cos_add_sin (isSelfAdjoint_freeLaplacian E)
      (hasUpperBound_freeLaplacian_zero E) (neg_pos.mpr ht).le).symm
    rw [MemLp.toLp_neg hg_lp, map_neg, LinearPMap.cosPropagator_neg,
      LinearPMap.sinPropagator_neg, neg_apply, neg_neg] at hpos
    rw [hpos]; refine Lp.ext ?_
    filter_upwards [(memLp_two_kirchhoffWaveOp (f := f) (g := -g) (hf.of_le (by norm_num))
        hg.neg.continuous hfc hgc.neg (-t)).coeFn_toLp,
      (memLp_two_kirchhoffWaveOp (hf.of_le (by norm_num)) hg.continuous hfc hgc t).coeFn_toLp] with
      x h1 h2
    rw [h1, h2, kirchhoffWaveOp_neg_time (hf.of_le (by norm_num)) t x, neg_neg]

/-- Almost-everywhere Kirchhoff formula for `Cos_{Δ}(t) (toLp f) + Sin_{Δ}(t) (toLp g)` in 3D. -/
theorem coeFn_cosPropagator_add_sinPropagator_freeLaplacian_eq_kirchhoffWaveOp
    (hdim : Module.finrank ℝ E = 3) {f g : E → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {hf_lp : MemLp f 2 volume} {hg_lp : MemLp g 2 volume} (t : ℝ) :
    (((LinearPMap.cosPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
          (hasUpperBound_freeLaplacian_zero E) t (hf_lp.toLp f) +
        LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
          (hasUpperBound_freeLaplacian_zero E) t (hg_lp.toLp g)) :
        Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume] fun x ↦ TauCeti.kirchhoffWaveOp f g 0 t x :=
  (congrArg (fun u : Lp ℂ 2 volume ↦ (u : E → ℂ))
    (cosPropagator_add_sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp hdim hf hg hfc hgc t)) ▸
    (memLp_two_kirchhoffWaveOp (hf.of_le (by norm_num)) hg.continuous hfc hgc t).coeFn_toLp

/-- **Kirchhoff representation of the 3D free sine wave propagator (`L²`, all `t : ℝ`)**. -/
theorem sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp
    (hdim : Module.finrank ℝ E = 3) {g : E → ℂ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) {hg_lp : MemLp g 2 volume} (t : ℝ) :
    LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (hg_lp.toLp g) =
      (memLp_two_kirchhoffWaveOp contDiff_const hg.continuous HasCompactSupport.zero hgc t).toLp
        (fun x ↦ TauCeti.kirchhoffWaveOp 0 g 0 t x) := by
  have h0_lp : MemLp (0 : E → ℂ) 2 (volume : Measure E) := MemLp.zero
  simpa only [MemLp.toLp_zero h0_lp, map_zero, zero_add] using
    cosPropagator_add_sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp hdim
      (f := (0 : E → ℂ)) contDiff_const hg HasCompactSupport.zero hgc (hf_lp := h0_lp)
      (hg_lp := hg_lp) t

/-- **Almost-everywhere Kirchhoff representation of the 3D free sine wave propagator**. -/
theorem coeFn_sinPropagator_freeLaplacian_eq_kirchhoffWaveOp
    (hdim : Module.finrank ℝ E = 3) {g : E → ℂ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) {hg_lp : MemLp g 2 volume} (t : ℝ) :
    ((LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian E)
        (hasUpperBound_freeLaplacian_zero E) t (hg_lp.toLp g) :
        Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume] fun x ↦ TauCeti.kirchhoffWaveOp 0 g 0 t x :=
  (congrArg (fun u : Lp ℂ 2 volume ↦ (u : E → ℂ))
    (sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp hdim hg hgc t)) ▸
    (memLp_two_kirchhoffWaveOp contDiff_const hg.continuous HasCompactSupport.zero hgc t).coeFn_toLp

end KirchhoffMildAndPropagators

/-! ### `EuclideanSpace ℝ (Fin 3)` Specializations and Non-Vacuity Witness -/

section Fin3AndWitness

/-- Kirchhoff formula for `Cos_{Δ}(t) + Sin_{Δ}(t)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem cosPropagator_add_sinPropagator_freeLaplacian_fin3_eq_toLp_kirchhoffWaveOp
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {hf_lp : MemLp f 2 volume} {hg_lp : MemLp g 2 volume} (t : ℝ) :
    LinearPMap.cosPropagator (freeLaplacian (EuclideanSpace ℝ (Fin 3)))
        (isSelfAdjoint_freeLaplacian _) (hasUpperBound_freeLaplacian_zero _) t (hf_lp.toLp f) +
      LinearPMap.sinPropagator (freeLaplacian (EuclideanSpace ℝ (Fin 3)))
        (isSelfAdjoint_freeLaplacian _) (hasUpperBound_freeLaplacian_zero _) t (hg_lp.toLp g) =
      (memLp_two_kirchhoffWaveOp (hf.of_le (by norm_num)) hg.continuous hfc hgc t).toLp
        (fun x ↦ TauCeti.kirchhoffWaveOp f g 0 t x) :=
  cosPropagator_add_sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hf hg hfc hgc t

/-- Kirchhoff formula for `Sin_{Δ}(t)` in `L²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sinPropagator_freeLaplacian_fin3_eq_toLp_kirchhoffWaveOp
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    {hg_lp : MemLp g 2 volume} (t : ℝ) :
    LinearPMap.sinPropagator (freeLaplacian (EuclideanSpace ℝ (Fin 3)))
        (isSelfAdjoint_freeLaplacian _) (hasUpperBound_freeLaplacian_zero _) t (hg_lp.toLp g) =
      (memLp_two_kirchhoffWaveOp contDiff_const hg.continuous HasCompactSupport.zero hgc t).toLp
        (fun x ↦ TauCeti.kirchhoffWaveOp 0 g 0 t x) :=
  sinPropagator_freeLaplacian_eq_toLp_kirchhoffWaveOp
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hg hgc t

/-- Almost-everywhere Kirchhoff formula for `Sin_{Δ}(t)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem coeFn_sinPropagator_freeLaplacian_fin3_eq_kirchhoffWaveOp
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    {hg_lp : MemLp g 2 volume} (t : ℝ) :
    ((LinearPMap.sinPropagator (freeLaplacian (EuclideanSpace ℝ (Fin 3)))
        (isSelfAdjoint_freeLaplacian _) (hasUpperBound_freeLaplacian_zero _) t (hg_lp.toLp g) :
        Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun x ↦ TauCeti.kirchhoffWaveOp 0 g 0 t x :=
  coeFn_sinPropagator_freeLaplacian_eq_kirchhoffWaveOp
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hg hgc t

/-- **Non-vacuity witness on `ℝ³`**: there exists a smooth compactly supported real-valued radial
bump function `g : EuclideanSpace ℝ (Fin 3) → ℂ` with `g 0 = 1` such that `Sin_{Δ}(1 / 4) (toLp g)`
is nonzero in `L²(ℝ³)`, evaluates via Kirchhoff's formula to `1 / 4` at the origin at `t = 1 / 4`,
and vanishes at the origin at `t = 3` by the sharp Huygens principle. -/
theorem exists_nontrivial_sinPropagator_freeLaplacian_fin3 :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg_lp : MemLp g 2 volume),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, (g x).im = 0) ∧ g 0 = 1 ∧
      LinearPMap.sinPropagator (freeLaplacian (EuclideanSpace ℝ (Fin 3)))
        (isSelfAdjoint_freeLaplacian _) (hasUpperBound_freeLaplacian_zero _) (1 / 4)
        (hg_lp.toLp g) ≠ 0 ∧
      TauCeti.kirchhoffWaveOp 0 g 0 (1 / 4) 0 = (1 / 4 : ℂ) ∧
      TauCeti.kirchhoffWaveOp 0 g 0 3 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : E → ℂ := fun x ↦ (φ x : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by simp)
  have hg_supp : HasCompactSupport g := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hg_lp : MemLp g 2 (volume : Measure E) :=
    hg_c2.continuous.memLp_of_hasCompactSupport hg_supp
  have hval_zero : TauCeti.kirchhoffWaveOp 0 g 0 (1 / 4) (0 : E) = (1 / 4 : ℂ) := by
    have htheta : ∀ θ : sphere (0 : E) 1, g ((0 : E) + (1 / 4 : ℝ) • (θ : E)) = 1 := fun θ ↦ by
      have hmem : (0 : E) + (1 / 4 : ℝ) • (θ : E) ∈ closedBall (0 : E) φ.rIn := by
        rw [zero_add, mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ,
          mul_one, Real.norm_of_nonneg (by positivity)]
        change (1 / 4 : ℝ) ≤ 1; norm_num
      dsimp only [g]; rw [φ.one_of_mem_closedBall hmem, Complex.ofReal_one]
    have hmean : TauCeti.sphericalMean g (1 / 4) (0 : E) = 1 := by
      rw [TauCeti.sphericalMean_def, show (fun θ : sphere (0 : E) 1 ↦
          g ((0 : E) + (1 / 4 : ℝ) • (θ : E))) = fun _ ↦ (1 : ℂ) from funext htheta,
        ← TauCeti.sphericalMean_def (fun _ : E ↦ (1 : ℂ)) (1 / 4) 0, TauCeti.sphericalMean_const]
    rw [TauCeti.kirchhoffWaveOp_eq_expanded (f := (0 : E → ℂ)) contDiff_const,
      TauCeti.kirchhoffWaveOpExpanded_def]
    simp only [TauCeti.sphericalMean_zero, TauCeti.radialDerivSphericalMean_zero, smul_zero,
      add_zero, zero_add, sub_zero, hmean, ← Complex.coe_smul, smul_eq_mul, mul_one]; norm_num
  have hsin_ne : LinearPMap.sinPropagator (freeLaplacian E) (isSelfAdjoint_freeLaplacian _)
      (hasUpperBound_freeLaplacian_zero _) (1 / 4) (hg_lp.toLp g) ≠ 0 := fun h0 ↦ by
    have hzero_ae : ∀ᵐ x ∂(volume : Measure E), TauCeti.kirchhoffWaveOp 0 g 0 (1 / 4) x = 0 := by
      filter_upwards [coeFn_sinPropagator_freeLaplacian_fin3_eq_kirchhoffWaveOp hg_c2 hg_supp
        (hg_lp := hg_lp) (1 / 4), Lp.ext_iff.mp h0, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with
        x h1 h2 h3
      rw [← h1, h2, h3, Pi.zero_apply]
    have hk_cont : Continuous (fun x : E ↦ TauCeti.kirchhoffWaveOp 0 g 0 (1 / 4) x) :=
      (TauCeti.contDiff_kirchhoffWaveOp (k := 0) (contDiff_const (c := (0 : ℂ)))
        (contDiff_zero.mpr hg_c2.continuous) 0).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hk_zero := congrFun ((Continuous.ae_eq_iff_eq (volume : Measure E) hk_cont
      continuous_zero).mp hzero_ae) 0
    rw [hval_zero, Pi.zero_apply] at hk_zero; norm_num at hk_zero
  refine ⟨g, hg_lp, hg_smooth, hg_supp, fun _ ↦ Complex.ofReal_im _, ?_, hsin_ne, hval_zero,
    TauCeti.kirchhoffWaveOp_eq_zero_of_lt_abs_sub (f := (0 : E → ℂ)) contDiff_const (x₀ := (0 : E))
      (R := 2) (by simp)
      (fun x hx ↦ ball_subset_closedBall (φ.support_eq ▸ fun h ↦ hx (by simp [g, h])))
      (by norm_num)⟩
  dsimp only [g]; rw [φ.one_of_mem_closedBall (mem_closedBall_self zero_le_one), Complex.ofReal_one]

end Fin3AndWitness

end MeasureTheory
