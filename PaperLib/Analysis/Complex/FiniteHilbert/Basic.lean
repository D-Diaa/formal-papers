module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Bounded `L²` and Pointwise Finite Hilbert Transforms

This module develops the finite Hilbert transform on a symmetric bounded interval `(-s, s) ⊂ ℝ`:
* **Isometric zero-extension and restriction**: `MeasureTheory.finiteIntervalZeroExtendLI` and
  `MeasureTheory.finiteIntervalRestrictCLM`, adjoint duality, and `L²` norm splitting.
* **Bounded `L²` finite Hilbert transform**: `MeasureTheory.finiteHilbertCLM`, contraction bound,
  skew-adjointness, self-adjointness of `Complex.I • finiteHilbertCLM s`, and numerical range.
* **Pointwise PV and conjugate-Poisson regularizations**: `Complex.finiteHilbertPV`,
  `Complex.finiteHilbertReg`, `MeasureTheory.finiteHilbertRegCLM`, logarithmic evaluation on
  `u ≡ 1`, **Privalov's difference-kernel theorem**, strong `L²` convergence of regularizations,
  and almost-everywhere identification with `Complex.finiteHilbertPV`.

## Main declarations

* `MeasureTheory.finiteIntervalZeroExtendLI`, `MeasureTheory.finiteIntervalRestrictCLM`,
  `MeasureTheory.finiteHilbertCLM`, `MeasureTheory.finiteHilbertRegCLM`
* `Complex.finiteHilbertPV`, `Complex.finiteHilbertReg`,
  `Complex.tendsto_finiteHilbertReg_sub_trunc`, `MeasureTheory.tendsto_finiteHilbertRegCLM_apply`,
  `MeasureTheory.ae_eq_finiteHilbertPV_of_continuousOn`
-/

public section
noncomputable section
open Filter FourierTransform MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Real

namespace MeasureTheory

private def finiteIntervalZeroExtendLM (s : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioo (-s) s)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
    (Lp.memLp u)).toLp ((Ioo (-s) s).indicator u)
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioo).mp
      (Lp.coeFn_add u v)).trans (.of_eq (indicator_add' (Ioo (-s) s) _ _)))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioo).mp
      (Lp.coeFn_smul c u)).trans (.of_eq (indicator_const_smul (Ioo (-s) s) c _)))

/-- Isometric zero-extension from `L²(-s, s)` into `L²(ℝ)`, extending by `0` off `(-s, s)`. -/
def finiteIntervalZeroExtendLI (s : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioo (-s) s)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := finiteIntervalZeroExtendLM s
  norm_map' u := by
    change ‖finiteIntervalZeroExtendLM s u‖ = ‖u‖; dsimp [finiteIntervalZeroExtendLM]
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      ← Lp.norm_def]

/-- Definitional characterization of `MeasureTheory.finiteIntervalZeroExtendLI` via `MemLp.toLp`. -/
theorem finiteIntervalZeroExtendLI_apply (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    finiteIntervalZeroExtendLI s u =
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp u)).toLp
        ((Ioo (-s) s).indicator u) := by rfl

/-- Almost-everywhere characterization of `finiteIntervalZeroExtendLI s u` on `ℝ`. -/
theorem coeFn_finiteIntervalZeroExtendLI (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    (finiteIntervalZeroExtendLI s u : ℝ → ℂ) =ᵐ[volume] (Ioo (-s) s).indicator u := by
  rw [finiteIntervalZeroExtendLI_apply]; exact MemLp.coeFn_toLp _

/-- Restricted to `Set.Ioo (-s) s`, `finiteIntervalZeroExtendLI s u` agrees a.e. with `u`. -/
theorem coeFn_finiteIntervalZeroExtendLI_restrict (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    (finiteIntervalZeroExtendLI s u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)] u :=
  Filter.EventuallyEq.trans (ae_restrict_of_ae (coeFn_finiteIntervalZeroExtendLI s u))
    (indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet)

/-- `finiteIntervalZeroExtendLI s u` vanishes almost everywhere outside `Set.Ioo (-s) s`. -/
theorem ae_finiteIntervalZeroExtendLI_eq_zero_off_Ioo (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioo (-s) s → finiteIntervalZeroExtendLI s u x = 0 :=
  (coeFn_finiteIntervalZeroExtendLI s u).mono fun _ hx hnot ↦ hx.trans (indicator_of_notMem hnot _)

/-- `finiteIntervalZeroExtendLI s u` vanishes almost everywhere outside `Set.Icc (-s) s`. -/
theorem ae_finiteIntervalZeroExtendLI_eq_zero_off_Icc (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc (-s) s → finiteIntervalZeroExtendLI s u x = 0 :=
  (ae_finiteIntervalZeroExtendLI_eq_zero_off_Ioo s u).mono fun _ hx hnot ↦
    hx fun hmem ↦ hnot (Ioo_subset_Icc_self hmem)

/-- Bounded `ℂ`-linear restriction from `L²(ℝ)` to `L²(-s, s)`. -/
def finiteIntervalRestrictCLM (s : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo (-s) s)) :=
  LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Ioo (-s) s)

/-- Definitional formula for `MeasureTheory.finiteIntervalRestrictCLM`. -/
theorem finiteIntervalRestrictCLM_def (s : ℝ) :
    finiteIntervalRestrictCLM s =
      LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Ioo (-s) s) := by rfl

/-- On `Set.Ioo (-s) s`, `finiteIntervalRestrictCLM s v` agrees almost everywhere with `v`. -/
theorem coeFn_finiteIntervalRestrictCLM (s : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    (finiteIntervalRestrictCLM s v : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)] v :=
  LpToLpRestrictCLM_coeFn ℂ (Ioo (-s) s) v

/-- `finiteIntervalRestrictCLM s` is a contraction: `‖finiteIntervalRestrictCLM s‖ ≤ 1`. -/
theorem norm_finiteIntervalRestrictCLM_le (s : ℝ) : ‖finiteIntervalRestrictCLM s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_finiteIntervalRestrictCLM s v)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Restricting the zero-extension of `u ∈ L²(-s, s)` recovers `u`. -/
@[simp, grind =]
theorem finiteIntervalRestrictCLM_finiteIntervalZeroExtendLI (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    finiteIntervalRestrictCLM s (finiteIntervalZeroExtendLI s u) = u :=
  Lp.ext <| Filter.EventuallyEq.trans
    (coeFn_finiteIntervalRestrictCLM s (finiteIntervalZeroExtendLI s u))
    (coeFn_finiteIntervalZeroExtendLI_restrict s u)

/-- The Hilbert-space adjoint of `finiteIntervalZeroExtendLI s` is `finiteIntervalRestrictCLM s`. -/
@[simp]
theorem adjoint_finiteIntervalZeroExtendLI (s : ℝ) :
    ContinuousLinearMap.adjoint (finiteIntervalZeroExtendLI s).toContinuousLinearMap =
      finiteIntervalRestrictCLM s := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v u ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x : ℝ, ⟪v x, (finiteIntervalZeroExtendLI s).toContinuousLinearMap u x⟫_ℂ =
      ∫ x : ℝ, (Ioo (-s) s).indicator (fun x ↦ ⟪v x, u x⟫_ℂ) x := by
    refine integral_congr_ae ((coeFn_finiteIntervalZeroExtendLI s u).mono fun x hx ↦ ?_)
    change ⟪v x, finiteIntervalZeroExtendLI s u x⟫_ℂ = _
    rw [hx]; by_cases hmem : x ∈ Ioo (-s) s <;> simp [hmem]
  have h2 : ∫ x in Ioo (-s) s, ⟪finiteIntervalRestrictCLM s v x, u x⟫_ℂ =
      ∫ x in Ioo (-s) s, ⟪v x, u x⟫_ℂ :=
    integral_congr_ae ((coeFn_finiteIntervalRestrictCLM s v).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h2, h1, integral_indicator measurableSet_Ioo]

/-- The Hilbert-space adjoint of `finiteIntervalRestrictCLM s` is `finiteIntervalZeroExtendLI s`. -/
@[simp]
theorem adjoint_finiteIntervalRestrictCLM (s : ℝ) :
    ContinuousLinearMap.adjoint (finiteIntervalRestrictCLM s) =
      (finiteIntervalZeroExtendLI s).toContinuousLinearMap := by
  rw [← adjoint_finiteIntervalZeroExtendLI s, ContinuousLinearMap.adjoint_adjoint]

private lemma norm_sq_Lp_two_eq_integral {μ : Measure ℝ} (w : Lp ℂ 2 μ) :
    ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
  have h1 : ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ w
  have hcongr : (∫ x, ⟪w x, w x⟫_ℂ ∂μ) = ((∫ x, ‖w x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.ofReal_pow])
  rw [h1, L2.inner_def, hcongr, RCLike.re_to_complex, Complex.ofReal_re]

/-- Global-to-interior/exterior `L²` norm splitting on `(-s, s)` and `(-s, s)ᶜ`. -/
theorem norm_sq_eq_norm_finiteIntervalRestrictCLM_sq_add (s : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖v‖ ^ 2 = ‖finiteIntervalRestrictCLM s v‖ ^ 2 + ∫ x in (Ioo (-s) s)ᶜ, ‖v x‖ ^ 2 := by
  rw [norm_sq_Lp_two_eq_integral v, norm_sq_Lp_two_eq_integral (finiteIntervalRestrictCLM s v)]
  have hrest : (∫ x in Ioo (-s) s, ‖finiteIntervalRestrictCLM s v x‖ ^ 2) =
      ∫ x in Ioo (-s) s, ‖v x‖ ^ 2 :=
    integral_congr_ae ((coeFn_finiteIntervalRestrictCLM s v).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hrest, ← integral_add_compl measurableSet_Ioo ((Lp.memLp v).integrable_norm_pow two_ne_zero)]

/-- The bounded `L²` finite Hilbert transform `H_s = P_s ∘ H ∘ E_s` on `L²(-s, s)`. -/
def finiteHilbertCLM (s : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioo (-s) s)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo (-s) s)) :=
  (finiteIntervalRestrictCLM s).comp
    ((TauCeti.rieszTransform ℂ (1 : ℝ)).comp (finiteIntervalZeroExtendLI s).toContinuousLinearMap)

/-- Definitional formula for `MeasureTheory.finiteHilbertCLM`. -/
theorem finiteHilbertCLM_def (s : ℝ) :
    finiteHilbertCLM s = (finiteIntervalRestrictCLM s).comp
      ((TauCeti.rieszTransform ℂ (1 : ℝ)).comp
        (finiteIntervalZeroExtendLI s).toContinuousLinearMap) := by rfl

/-- Pointwise operator evaluation of `MeasureTheory.finiteHilbertCLM`. -/
@[simp, grind =]
theorem finiteHilbertCLM_apply (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    finiteHilbertCLM s u = finiteIntervalRestrictCLM s
      (TauCeti.rieszTransform ℂ (1 : ℝ) (finiteIntervalZeroExtendLI s u)) := by rfl

/-- `finiteHilbertCLM s` is a contraction on `L²(-s, s)`: `‖finiteHilbertCLM s‖ ≤ 1`. -/
theorem norm_finiteHilbertCLM_le (s : ℝ) : ‖finiteHilbertCLM s‖ ≤ 1 := by
  rw [finiteHilbertCLM_def]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
  calc ‖finiteIntervalRestrictCLM s‖ * (‖TauCeti.rieszTransform (E := ℝ) ℂ (1 : ℝ)‖ *
        ‖(finiteIntervalZeroExtendLI s).toContinuousLinearMap‖)
      ≤ 1 * (1 * 1) := by
        gcongr
        · exact norm_finiteIntervalRestrictCLM_le s
        · simpa using TauCeti.norm_rieszTransform_le (F := ℂ) (1 : ℝ)
        · exact (finiteIntervalZeroExtendLI s).norm_toContinuousLinearMap_le
    _ = 1 := by ring

/-- `finiteHilbertCLM s` is skew-adjoint: `(finiteHilbertCLM s)† = -finiteHilbertCLM s`. -/
@[simp]
theorem adjoint_finiteHilbertCLM (s : ℝ) :
    ContinuousLinearMap.adjoint (finiteHilbertCLM s) = -finiteHilbertCLM s := by
  rw [finiteHilbertCLM_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_finiteIntervalZeroExtendLI, adjoint_finiteIntervalRestrictCLM,
    TauCeti.adjoint_rieszTransform]
  simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_assoc]

/-- The rotated finite Hilbert operator `Complex.I • finiteHilbertCLM s` is self-adjoint. -/
theorem isSelfAdjoint_I_smul_finiteHilbertCLM (s : ℝ) :
    IsSelfAdjoint (Complex.I • finiteHilbertCLM s) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I,
    ContinuousLinearMap.star_eq_adjoint, adjoint_finiteHilbertCLM, smul_neg, neg_smul, neg_neg]

/-- Numerical-range bound `|RCLike.re ⟪u, (Complex.I • finiteHilbertCLM s) u⟫_ℂ| ≤ ‖u‖ ^ 2`. -/
theorem abs_re_inner_I_smul_finiteHilbertCLM_le (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    |RCLike.re ⟪u, (Complex.I • finiteHilbertCLM s) u⟫_ℂ| ≤ ‖u‖ ^ 2 := by
  calc |RCLike.re ⟪u, (Complex.I • finiteHilbertCLM s) u⟫_ℂ|
      ≤ ‖⟪u, (Complex.I • finiteHilbertCLM s) u⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖(Complex.I • finiteHilbertCLM s) u‖ := norm_inner_le_norm _ _
    _ = ‖u‖ * ‖finiteHilbertCLM s u‖ := by rw [smul_apply, norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖u‖ * (1 * ‖u‖) := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right (norm_finiteHilbertCLM_le s) (norm_nonneg u))) (norm_nonneg u)
    _ = ‖u‖ ^ 2 := by ring

end MeasureTheory

namespace Complex

/-- Pointwise Cauchy principal-value finite Hilbert transform on `Set.Ioo (-s) s`. -/
def finiteHilbertPV (s : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  hilbertTransformPV ((Ioo (-s) s).indicator u) x

/-- Definitional formula for `Complex.finiteHilbertPV`. -/
theorem finiteHilbertPV_def (s : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    finiteHilbertPV s u x = hilbertTransformPV ((Ioo (-s) s).indicator u) x := by rfl

private lemma truncIntegral_indicator_Ioo (s δ : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    (∫ y in {y : ℝ | δ ≤ |x - y|}, ((Ioo (-s) s).indicator u y) / ((x - y : ℝ) : ℂ)) =
      ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ) := by
  have hcongr : (fun y : ℝ ↦ ((Ioo (-s) s).indicator u y) / ((x - y : ℝ) : ℂ)) =
      (Ioo (-s) s).indicator (fun y : ℝ ↦ u y / ((x - y : ℝ) : ℂ)) := by
    ext y; by_cases hy : y ∈ Ioo (-s) s <;> simp [hy]
  rw [hcongr, setIntegral_indicator measurableSet_Ioo,
    show {y : ℝ | δ ≤ |x - y|} ∩ Ioo (-s) s = {y ∈ Ioo (-s) s | δ ≤ |x - y|} by ext; exact and_comm]

/-- Truncated principal-value limit characterization of `Complex.finiteHilbertPV`. -/
theorem finiteHilbertPV_eq_limUnder (s : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    finiteHilbertPV s u x = limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
      (Real.pi : ℂ)⁻¹ * ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ) := by
  rw [finiteHilbertPV_def, hilbertTransformPV_def]; congr 1; ext δ; rw [truncIntegral_indicator_Ioo]

/-- The principal-value finite Hilbert transform of `0` vanishes identically. -/
@[simp, grind =]
theorem finiteHilbertPV_zero (s x : ℝ) : finiteHilbertPV s 0 x = 0 := by
  rw [finiteHilbertPV_def, indicator_zero', hilbertTransformPV_zero]

/-- Complex scalar homogeneity of `Complex.finiteHilbertPV` under truncated PV convergence. -/
theorem finiteHilbertPV_const_mul {s x : ℝ} {u : ℝ → ℂ} {L : ℂ}
    (hL : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 L)) (c : ℂ) :
    finiteHilbertPV s (fun y ↦ c * u y) x = c * finiteHilbertPV s u x := by
  rw [finiteHilbertPV_eq_limUnder, finiteHilbertPV_eq_limUnder, hL.limUnder_eq]
  refine ((hL.const_mul c).congr fun δ ↦ ?_).limUnder_eq
  simp_rw [mul_div_assoc, integral_const_mul]; ring

private lemma measurableSet_trunc_Ioo (s x δ : ℝ) :
    MeasurableSet {y ∈ Ioo (-s) s | δ ≤ |x - y|} :=
  show MeasurableSet (Ioo (-s) s ∩ {y : ℝ | δ ≤ |x - y|}) from measurableSet_Ioo.inter
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet

/-- Complex conjugation commutes with `Complex.finiteHilbertPV` under truncated PV convergence. -/
theorem finiteHilbertPV_conj {s x : ℝ} {u : ℝ → ℂ} {L : ℂ}
    (hL : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 L)) :
    finiteHilbertPV s (fun y ↦ starRingEnd ℂ (u y)) x = starRingEnd ℂ (finiteHilbertPV s u x) := by
  rw [finiteHilbertPV_eq_limUnder, finiteHilbertPV_eq_limUnder, hL.limUnder_eq]
  refine ((continuous_conj.tendsto L |>.comp hL).congr fun δ ↦ ?_).limUnder_eq
  simp only [Function.comp_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]; congr 1
  exact setIntegral_congr_fun (measurableSet_trunc_Ioo s x δ) fun y _ ↦ by
    rw [map_div₀, Complex.conj_ofReal]

private lemma integral_inv_sub_trunc_const_one {s x δ : ℝ}
    (hx : x ∈ Ioo (-s) s) (hδ0 : 0 < δ) (hδ : δ < min (s + x) (s - x)) :
    (∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, (1 : ℂ) / ((x - y : ℝ) : ℂ)) =
      ((Real.log ((s + x) / (s - x)) : ℝ) : ℂ) := by
  have hsx1 : 0 < s + x := by linarith [hx.1]
  have hsx2 : 0 < s - x := by linarith [hx.2]
  have hδ1 : δ < s + x := hδ.trans_le (min_le_left _ _)
  have hδ2 : δ < s - x := hδ.trans_le (min_le_right _ _)
  have hset_eq : {y ∈ Ioo (-s) s | δ ≤ |x - y|} = Ioc (-s) (x - δ) ∪ Ico (x + δ) s := by
    ext y; simp only [mem_ofPred_eq, mem_Ioo, mem_union, mem_Ioc, mem_Ico, le_abs]
    exact ⟨fun ⟨⟨hy1, hy2⟩, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hy1, by linarith⟩)
        (fun h2 ↦ Or.inr ⟨by linarith, hy2⟩),
      fun h ↦ h.elim (fun ⟨hy1, hy2⟩ ↦ ⟨⟨hy1, by linarith⟩, Or.inl (by linarith)⟩)
        (fun ⟨hy1, hy2⟩ ↦ ⟨⟨by linarith, hy2⟩, Or.inr (by linarith)⟩)⟩
  have hdisj : Disjoint (Ioc (-s) (x - δ)) (Ico (x + δ) s) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1]
  have hint_left : IntegrableOn (fun y : ℝ ↦ (x - y)⁻¹) (Ioc (-s) (x - δ)) :=
    (((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ by dsimp; linarith [hy.2])
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_right_Icc : IntegrableOn (fun y : ℝ ↦ (x - y)⁻¹) (Icc (x + δ) s) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ by dsimp; linarith [hy.1])
      |>.integrableOn_Icc
  have hcast_eq : (∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, (1 : ℂ) / ((x - y : ℝ) : ℂ)) =
      ((∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, (x - y)⁻¹ : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (measurableSet_trunc_Ioo s x δ)
      (g := fun y : ℝ ↦ Complex.ofRealCLM ((x - y)⁻¹)) fun y _ ↦ by simp [one_div],
      Complex.ofRealCLM.integral_comp_comm]
    · rfl
    · rw [hset_eq]; exact hint_left.union (hint_right_Icc.mono_set Ico_subset_Icc_self)
  rw [hcast_eq]; congr 1
  rw [hset_eq, setIntegral_union hdisj measurableSet_Ico hint_left
    (hint_right_Icc.mono_set Ico_subset_Icc_self), Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -s ≤ x - δ),
    ← intervalIntegral.integral_of_le (by linarith : x + δ ≤ s)]
  have hftc1 : (∫ y in (-s)..(x - δ), (x - y)⁻¹) = -Real.log δ - (-Real.log (s + x)) := by
    have hd : ∀ y ∈ uIcc (-s) (x - δ),
        HasDerivAt (fun t : ℝ ↦ -Real.log (x - t)) (x - y)⁻¹ y := fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy
      exact (((hasDerivAt_const y x).sub (hasDerivAt_id y)).log
        (sub_ne_zero.mpr (by linarith [hy.2] : x ≠ y))).neg.congr_deriv (by dsimp; ring)
    simpa [sub_sub_cancel, sub_neg_eq_add, add_comm] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hint_left)
  have hftc2 : (∫ y in (x + δ)..s, (x - y)⁻¹) = -Real.log (s - x) - (-Real.log δ) := by
    have hd : ∀ y ∈ uIcc (x + δ) s,
        HasDerivAt (fun t : ℝ ↦ -Real.log (t - x)) (x - y)⁻¹ y := fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy
      have hpos : 0 < y - x := by linarith [hy.1]
      exact (((hasDerivAt_id y).sub (hasDerivAt_const y x)).log hpos.ne').neg.congr_deriv
        (by dsimp; field_simp [hpos.ne', (by linarith : x - y ≠ 0)]; ring)
    simpa [add_sub_cancel_left] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hint_right_Icc.mono_set Ioc_subset_Icc_self))
  rw [hftc1, hftc2, Real.log_div hsx1.ne' hsx2.ne']; ring

/-- Convergence of the truncated principal-value integrals for `u ≡ 1` on `Set.Ioo (-s) s`. -/
theorem tendsto_finiteHilbertPV_trunc_const_one {s x : ℝ} (hx : x ∈ Ioo (-s) s) :
    Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, (1 : ℂ) / ((x - y : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.pi⁻¹ * Real.log ((s + x) / (s - x)) : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith [hx.1] : 0 < s + x)
    (by linarith [hx.2] : 0 < s - x))] with δ hδ
  rw [integral_inv_sub_trunc_const_one hx hδ.1 hδ.2, Complex.ofReal_mul, Complex.ofReal_inv]

/-- Closed-form principal-value finite Hilbert transform of `u ≡ 1` on `Set.Ioo (-s) s`. -/
theorem finiteHilbertPV_const_one {s x : ℝ} (hx : x ∈ Ioo (-s) s) :
    finiteHilbertPV s (fun _ ↦ (1 : ℂ)) x =
      ((Real.pi⁻¹ * Real.log ((s + x) / (s - x)) : ℝ) : ℂ) := by
  rw [finiteHilbertPV_eq_limUnder]; exact (tendsto_finiteHilbertPV_trunc_const_one hx).limUnder_eq

/-- Benchmark witness at `x = s / 2`: `finiteHilbertPV s (fun _ ↦ 1) (s / 2) = π⁻¹ * log 3 ≠ 0`. -/
theorem finiteHilbertPV_const_one_half_ne_zero {s : ℝ} (hs : 0 < s) :
    finiteHilbertPV s (fun _ ↦ (1 : ℂ)) (s / 2) = ((Real.pi⁻¹ * Real.log 3 : ℝ) : ℂ) ∧
      finiteHilbertPV s (fun _ ↦ (1 : ℂ)) (s / 2) ≠ 0 := by
  have hval : finiteHilbertPV s (fun _ ↦ (1 : ℂ)) (s / 2) = ((Real.pi⁻¹ * Real.log 3 : ℝ) : ℂ) := by
    rw [finiteHilbertPV_const_one ⟨by linarith, by linarith⟩,
      show (s + s / 2) / (s - s / 2) = 3 by field_simp [hs.ne']; ring]
  refine ⟨hval, ?_⟩; rw [hval, ne_eq, Complex.ofReal_eq_zero]
  exact (mul_pos (inv_pos.mpr Real.pi_pos) (Real.log_pos (by norm_num))).ne'

/-- Conjugate-Poisson regularized finite Hilbert transform at scale `ε : ℝ`. -/
def finiteHilbertReg (s ε : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ y in Ioo (-s) s, u y * (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ))

/-- Definitional formula for `Complex.finiteHilbertReg`. -/
theorem finiteHilbertReg_def (s ε : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    finiteHilbertReg s ε u x = (Real.pi : ℂ)⁻¹ *
      ∫ y in Ioo (-s) s, u y * (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ)) := by rfl

private def privalovDiffKernel (ε t : ℝ) : ℂ :=
  ((t : ℂ) / ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) - if ε ≤ |t| then (t : ℂ)⁻¹ else 0

private lemma privalovDiffKernel_neg (ε t : ℝ) :
    privalovDiffKernel ε (-t) = -privalovDiffKernel ε t := by
  simp only [privalovDiffKernel, neg_sq, abs_neg, Complex.ofReal_neg, neg_div, inv_neg]
  split_ifs <;> ring

private lemma norm_privalovDiffKernel_le_poisson {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖privalovDiffKernel ε t‖ ≤ ε / (t ^ 2 + ε ^ 2) := by
  have hden : 0 < t ^ 2 + ε ^ 2 := by positivity
  simp only [privalovDiffKernel]; split_ifs with ht
  · have ht_pos : 0 < |t| := hε.trans_le ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
    have hden_ne : ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
    have hsub : ((t : ℂ) / ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) - (t : ℂ)⁻¹ =
        -((ε ^ 2 : ℝ) : ℂ) / ((t : ℂ) * ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) := by
      field_simp [ht_ne, hden_ne]; push_cast; ring
    rw [hsub, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hden.le,
      show ε ^ 2 / (|t| * (t ^ 2 + ε ^ 2)) = (ε / |t|) * (ε / (t ^ 2 + ε ^ 2)) by
        field_simp [ht_pos.ne', hden.ne']]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one ht_pos).mpr ht)
  · push Not at ht
    rw [sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg hden.le]
    exact div_le_div_of_nonneg_right ht.le hden.le

private lemma norm_privalovDiffKernel_le_far {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hεr : ε ≤ r) (hrt : r ≤ |t|) :
    ‖privalovDiffKernel ε t‖ ≤ ε ^ 2 / r ^ 3 := by
  have ht : ε ≤ |t| := hεr.trans hrt
  have ht_pos : 0 < |t| := hr.trans_le hrt
  have hden : 0 < t ^ 2 + ε ^ 2 := by positivity
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
  have hden_ne : ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  simp only [privalovDiffKernel, ht, ↓reduceIte]
  have hsub : ((t : ℂ) / ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) - (t : ℂ)⁻¹ =
      -((ε ^ 2 : ℝ) : ℂ) / ((t : ℂ) * ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) := by
    field_simp [ht_ne, hden_ne]; push_cast; ring
  rw [hsub, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hden.le]
  refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
  have hr2 : r ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hr.le hrt 2
  calc r ^ 3 = r * r ^ 2 := by ring
    _ ≤ |t| * (t ^ 2 + ε ^ 2) := mul_le_mul hrt (by linarith [sq_nonneg ε]) (sq_nonneg r) ht_pos.le

private lemma integral_poisson_unscaled {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) volume ∧
      (∫ t : ℝ, ε / (t ^ 2 + ε ^ 2)) = Real.pi := by
  have heq : (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) = fun t ↦ Real.pi * Real.poissonKernelRight ε t := by
    ext t; rw [Real.poissonKernelRight_apply]; field_simp [Real.pi_ne_zero]; ring
  rw [heq]; refine ⟨(Real.integrable_poissonKernelRight hε).const_mul Real.pi, ?_⟩
  rw [integral_const_mul, Real.integral_poissonKernelRight hε, mul_one]

private lemma integral_privalovDiffKernel_Ioo_symm (ε x r : ℝ) :
    (∫ y in Ioo (x - r) (x + r), privalovDiffKernel ε (x - y)) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Ioo_eq_empty (by linarith), setIntegral_empty]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - r ≤ x + r)]
  have hshift := intervalIntegral.integral_comp_sub_left (fun t ↦ privalovDiffKernel ε t) x
    (a := x - r) (b := x + r)
  rw [show x - (x + r) = -r by ring, show x - (x - r) = r by ring] at hshift; rw [hshift]
  have hneg := intervalIntegral.integral_comp_neg (fun t ↦ privalovDiffKernel ε t)
    (a := -r) (b := r)
  simp only [neg_neg, privalovDiffKernel_neg, intervalIntegral.integral_neg] at hneg
  exact add_self_eq_zero.mp (by linear_combination -hneg)

private lemma finiteHilbertReg_sub_trunc_eq_integral_diff {s x ε : ℝ} (hε : 0 < ε) {u : ℝ → ℂ}
    (hu_int : IntegrableOn u (Ioo (-s) s)) :
    Measurable (fun y : ℝ ↦ privalovDiffKernel ε (x - y)) ∧
      IntegrableOn (fun y : ℝ ↦ u y * privalovDiffKernel ε (x - y)) (Ioo (-s) s) ∧
      finiteHilbertReg s ε u x -
          (Real.pi : ℂ)⁻¹ * ∫ y in {y ∈ Ioo (-s) s | ε ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ) =
        (Real.pi : ℂ)⁻¹ * ∫ y in Ioo (-s) s, u y * privalovDiffKernel ε (x - y) := by
  have hm_trunc : MeasurableSet {y : ℝ | ε ≤ |x - y|} := (isClosed_le continuous_const
    (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  have hcont_regK : Continuous (fun y : ℝ ↦
      (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).div
      (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).pow 2).add
        continuous_const)) fun _ ↦ Complex.ofReal_ne_zero.mpr (by positivity)
  have hm_inv : Measurable (fun y : ℝ ↦ (((x - y : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).measurable.inv
  have hm_psi : Measurable (fun y : ℝ ↦ privalovDiffKernel ε (x - y)) :=
    hcont_regK.measurable.sub (Measurable.ite hm_trunc hm_inv measurable_const)
  have hint_reg : IntegrableOn
      (fun y : ℝ ↦ u y * (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ))) (Ioo (-s) s) := by
    refine (hu_int.norm.const_mul ((2 * ε)⁻¹)).mono'
      (hu_int.aestronglyMeasurable.mul hcont_regK.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) (norm_nonneg _)
    have h2ε : 0 < 2 * ε := by positivity
    calc |x - y| = (2 * ε)⁻¹ * (2 * ε * |x - y|) := by field_simp [h2ε.ne']
      _ ≤ (2 * ε)⁻¹ * ((x - y) ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (|x - y| - ε), sq_abs (x - y)]) (inv_nonneg.mpr h2ε.le)
  have hint_trunc : IntegrableOn
      (fun y : ℝ ↦ if ε ≤ |x - y| then u y / ((x - y : ℝ) : ℂ) else 0) (Ioo (-s) s) := by
    refine (hu_int.norm.const_mul ε⁻¹).mono'
      (((hu_int.aestronglyMeasurable.mul hm_inv.aestronglyMeasurable).indicator hm_trunc).congr
        (.of_forall fun y ↦ by by_cases h : ε ≤ |x - y| <;> simp [h, div_eq_mul_inv])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    by_cases h : ε ≤ |x - y|
    · simp only [h, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_comm _ ‖u y‖]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hε h) (norm_nonneg _)
    · simp only [h, ↓reduceIte, norm_zero]; positivity
  have htrunc_eq : (∫ y in {y ∈ Ioo (-s) s | ε ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ)) =
      ∫ y in Ioo (-s) s, if ε ≤ |x - y| then u y / ((x - y : ℝ) : ℂ) else 0 := by
    change (∫ y in Ioo (-s) s ∩ {y : ℝ | ε ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ)) = _
    rw [← setIntegral_indicator hm_trunc]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by by_cases h : ε ≤ |x - y| <;> simp [h]
  refine ⟨hm_psi, (hint_reg.sub hint_trunc).congr_fun (fun y _ ↦ by
      simp only [Pi.sub_apply, privalovDiffKernel, mul_sub]; split_ifs <;> ring)
    measurableSet_Ioo, ?_⟩
  rw [finiteHilbertReg_def, htrunc_eq, ← mul_sub, ← integral_sub hint_reg hint_trunc]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
    simp only [privalovDiffKernel, mul_sub]; split_ifs <;> ring

/-- **Privalov's difference-kernel theorem** on `(-s, s)`: if `u` is integrable on `(-s, s)` and
continuous at `x ∈ (-s, s)`, `finiteHilbertReg s ε u x` minus the `ε`-truncated PV tends to `0`. -/
theorem tendsto_finiteHilbertReg_sub_trunc {s x : ℝ} {u : ℝ → ℂ}
    (hu_int : IntegrableOn u (Ioo (-s) s)) (hx : x ∈ Ioo (-s) s) (hu_cont : ContinuousAt u x) :
    Tendsto (fun ε : ℝ ↦ finiteHilbertReg s ε u x -
      (Real.pi : ℂ)⁻¹ * ∫ y in {y ∈ Ioo (-s) s | ε ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hd : 0 < min (s + x) (s - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hu_cont (η / 2) (half_pos hη)
  let r : ℝ := min (r₀ / 2) (min (s + x) (s - x) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hd)
  have hr_lt_d : r < min (s + x) (s - x) := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hr_cont : ∀ y, |x - y| < r → ‖u y - u x‖ ≤ η / 2 := fun y hy ↦ by
    simpa [dist_eq_norm] using (hr₀ (by
      rw [Real.dist_eq, abs_sub_comm]
      exact hy.trans ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos)))).le
  let M : ℝ := ∫ y in Ioo (-s) s, ‖u y‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hε₁_pos : 0 < min r (Real.sqrt (Real.pi * r ^ 3 * (η / 4) / (M + 1))) :=
    lt_min hr_pos (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε ⟨hε0, hε_lt⟩
  have hεr : ε ≤ r := hε_lt.le.trans (min_le_left _ _)
  rw [dist_zero_right]
  obtain ⟨hm_psi, hint_prod, hdiff_eq⟩ := finiteHilbertReg_sub_trunc_eq_integral_diff hε0 hu_int
  let A : Set ℝ := Ioo (x - r) (x + r)
  let B : Set ℝ := Ioo (-s) s \ A
  have hA_sub : A ⊆ Ioo (-s) s := fun y hy ↦
    ⟨by linarith only [(le_min_iff.mp hr_lt_d.le).1, hy.1],
     by linarith only [(le_min_iff.mp hr_lt_d.le).2, hy.2]⟩
  have hsplit : (∫ y in Ioo (-s) s, u y * privalovDiffKernel ε (x - y)) =
      (∫ y in A, u y * privalovDiffKernel ε (x - y)) +
        ∫ y in B, u y * privalovDiffKernel ε (x - y) := by
    conv_lhs => rw [(Set.union_sdiff_cancel hA_sub).symm]
    exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff measurableSet_Ioo)
      (hint_prod.mono_set hA_sub) (hint_prod.mono_set Set.sdiff_subset)
  have hpoiss_shift : Integrable (fun y : ℝ ↦ ε / ((x - y) ^ 2 + ε ^ 2)) volume ∧
      (∫ y : ℝ, ε / ((x - y) ^ 2 + ε ^ 2)) = Real.pi := by
    obtain ⟨hp_int, hp_val⟩ := integral_poisson_unscaled hε0
    exact ⟨hp_int.comp_sub_left x, by simpa using (MeasureTheory.integral_sub_left_eq_self
      (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) volume x).trans hp_val⟩
  have hint_const : IntegrableOn (fun y : ℝ ↦ u x * privalovDiffKernel ε (x - y)) A :=
    (hpoiss_shift.1.const_mul ‖u x‖).integrableOn.mono'
      ((hm_psi.const_mul (u x)).aestronglyMeasurable) (.of_forall fun _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_privalovDiffKernel_le_poisson hε0 _) (norm_nonneg _))
  have hnear_eq : (∫ y in A, u y * privalovDiffKernel ε (x - y)) =
      ∫ y in A, (u y - u x) * privalovDiffKernel ε (x - y) := by
    have hzero : (∫ y in A, u x * privalovDiffKernel ε (x - y)) = 0 := by
      rw [integral_const_mul, integral_privalovDiffKernel_Ioo_symm ε x r, mul_zero]
    rw [← sub_zero (∫ y in A, u y * privalovDiffKernel ε (x - y)), ← hzero,
      ← integral_sub (hint_prod.mono_set hA_sub) hint_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hnear_bound : ‖∫ y in A, u y * privalovDiffKernel ε (x - y)‖ ≤ (η / 2) * Real.pi := by
    rw [hnear_eq]
    calc ‖∫ y in A, (u y - u x) * privalovDiffKernel ε (x - y)‖
        ≤ ∫ y in A, ‖(u y - u x) * privalovDiffKernel ε (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in A, (η / 2) * (ε / ((x - y) ^ 2 + ε ^ 2)) := by
          refine setIntegral_mono_on (((hint_prod.mono_set hA_sub).sub hint_const).congr_fun
              (fun _ _ ↦ by simp [sub_mul]) measurableSet_Ioo).norm
            (hpoiss_shift.1.const_mul (η / 2)).integrableOn measurableSet_Ioo fun y hy ↦ ?_
          rw [norm_mul]
          exact mul_le_mul
            (hr_cont y (abs_lt.mpr ⟨by linarith only [hy.2], by linarith only [hy.1]⟩))
            (norm_privalovDiffKernel_le_poisson hε0 _) (norm_nonneg _) (by positivity)
      _ ≤ ∫ y : ℝ, (η / 2) * (ε / ((x - y) ^ 2 + ε ^ 2)) := setIntegral_le_integral
          (hpoiss_shift.1.const_mul (η / 2)) (.of_forall fun _ ↦ by positivity)
      _ = (η / 2) * Real.pi := by rw [integral_const_mul, hpoiss_shift.2]
  have hu_norm_int : IntegrableOn (fun y : ℝ ↦ ‖u y‖) (Ioo (-s) s) := hu_int.norm
  have hfar_bound : ‖∫ y in B, u y * privalovDiffKernel ε (x - y)‖ ≤ (ε ^ 2 / r ^ 3) * M := by
    calc ‖∫ y in B, u y * privalovDiffKernel ε (x - y)‖
        ≤ ∫ y in B, ‖u y * privalovDiffKernel ε (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in B, (ε ^ 2 / r ^ 3) * ‖u y‖ := by
          refine setIntegral_mono_on (hint_prod.mono_set Set.sdiff_subset).norm
            ((hu_norm_int.mono_set Set.sdiff_subset).const_mul _)
            (measurableSet_Ioo.diff measurableSet_Ioo) fun y hy ↦ ?_
          have hyr : r ≤ |x - y| := by
            by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
            exact hy.2 ⟨by linarith only [hlt.2], by linarith only [hlt.1]⟩
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_privalovDiffKernel_le_far hε0 hr_pos hεr hyr)
            (norm_nonneg _)
      _ = (ε ^ 2 / r ^ 3) * ∫ y in B, ‖u y‖ := integral_const_mul _ _
      _ ≤ (ε ^ 2 / r ^ 3) * M := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hu_norm_int (.of_forall fun _ ↦ norm_nonneg _)
            Set.sdiff_subset.eventuallySubset) (by positivity)
  have hε_sq : ε ^ 2 < Real.pi * r ^ 3 * (η / 4) / (M + 1) :=
    (pow_lt_pow_left₀ (hε_lt.trans_le (min_le_right _ _)) hε0.le two_ne_zero).trans_eq
      (Real.sq_sqrt (by positivity))
  have hfar_small : Real.pi⁻¹ * ((ε ^ 2 / r ^ 3) * M) < η / 2 := by
    calc Real.pi⁻¹ * ((ε ^ 2 / r ^ 3) * M)
        ≤ Real.pi⁻¹ * ((ε ^ 2 / r ^ 3) * (M + 1)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
            (inv_nonneg.mpr Real.pi_pos.le)
      _ < Real.pi⁻¹ * (((Real.pi * r ^ 3 * (η / 4) / (M + 1)) / r ^ 3) * (M + 1)) := by
          have : 0 < M + 1 := by positivity
          gcongr
      _ = η / 4 := by field_simp [Real.pi_ne_zero, hr_pos.ne', (by positivity : M + 1 ≠ 0)]
      _ < η / 2 := div_lt_div_of_pos_left hη two_pos (by norm_num)
  rw [hdiff_eq, hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ * ‖(∫ y in A, u y * privalovDiffKernel ε (x - y)) +
        ∫ y in B, u y * privalovDiffKernel ε (x - y)‖
      ≤ Real.pi⁻¹ * (‖∫ y in A, u y * privalovDiffKernel ε (x - y)‖ +
          ‖∫ y in B, u y * privalovDiffKernel ε (x - y)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ Real.pi⁻¹ * ((η / 2) * Real.pi + (ε ^ 2 / r ^ 3) * M) := mul_le_mul_of_nonneg_left
        (add_le_add hnear_bound hfar_bound) (inv_nonneg.mpr Real.pi_pos.le)
    _ = η / 2 + Real.pi⁻¹ * ((ε ^ 2 / r ^ 3) * M) := by field_simp [Real.pi_ne_zero]
    _ < η / 2 + η / 2 := by gcongr
    _ = η := add_halves η

/-- Equivalence between conjugate-Poisson and truncated PV limits at interior continuity points. -/
theorem tendsto_finiteHilbertReg_iff_tendsto_trunc {s x : ℝ} {u : ℝ → ℂ}
    (hu_int : IntegrableOn u (Ioo (-s) s)) (hx : x ∈ Ioo (-s) s) (hu_cont : ContinuousAt u x)
    (L : ℂ) :
    Tendsto (fun ε : ℝ ↦ finiteHilbertReg s ε u x) (𝓝[>] 0) (𝓝 L) ↔
      Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ y in {y ∈ Ioo (-s) s | δ ≤ |x - y|}, u y / ((x - y : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 L) := by
  have hdiff := tendsto_finiteHilbertReg_sub_trunc hu_int hx hu_cont
  exact ⟨fun hreg ↦ by simpa [sub_sub_cancel] using hreg.sub hdiff,
    fun htrunc ↦ by simpa [sub_add_cancel] using hdiff.add htrunc⟩

/-- If `finiteHilbertReg s ε u x → L` at an interior continuity point, `finiteHilbertPV = L`. -/
theorem finiteHilbertPV_eq_of_tendsto_finiteHilbertReg {s x : ℝ} {u : ℝ → ℂ}
    (hu_int : IntegrableOn u (Ioo (-s) s)) (hx : x ∈ Ioo (-s) s) (hu_cont : ContinuousAt u x)
    {L : ℂ} (hreg : Tendsto (fun ε : ℝ ↦ finiteHilbertReg s ε u x) (𝓝[>] 0) (𝓝 L)) :
    finiteHilbertPV s u x = L := by
  rw [finiteHilbertPV_eq_limUnder]
  exact ((tendsto_finiteHilbertReg_iff_tendsto_trunc hu_int hx hu_cont L).mp hreg).limUnder_eq

/-! ### Inverse Fourier transform of the damped Hilbert symbol -/

/-- The damped Hilbert Fourier symbol `ξ ↦ -I * sign(ξ) * exp(-2 * π * |ε| * |ξ|)`. -/
def dampedHilbertSymbol (ε ξ : ℝ) : ℂ :=
  TauCeti.rieszSymbol (1 : ℝ) ξ * (Real.exp (-(2 * Real.pi * |ε| * |ξ|)) : ℂ)

/-- Definitional formula for `Complex.dampedHilbertSymbol`. -/
theorem dampedHilbertSymbol_def (ε ξ : ℝ) :
    dampedHilbertSymbol ε ξ =
      TauCeti.rieszSymbol (1 : ℝ) ξ * (Real.exp (-(2 * Real.pi * |ε| * |ξ|)) : ℂ) := by rfl

/-- Uniform pointwise bound `‖dampedHilbertSymbol ε ξ‖ ≤ 1`. -/
theorem norm_dampedHilbertSymbol_le_one (ε ξ : ℝ) : ‖dampedHilbertSymbol ε ξ‖ ≤ 1 := by
  rw [dampedHilbertSymbol_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul (by simpa using TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- For `ε ≠ 0`, `dampedHilbertSymbol ε` is integrable on `ℝ`. -/
theorem integrable_dampedHilbertSymbol {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (dampedHilbertSymbol ε) volume :=
  ((TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.two_pi_pos (abs_pos.mpr hε))).ofReal).bdd_mul
    (c := 1) ((TauCeti.measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable)
    (.of_forall fun ξ ↦ by simpa using TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ)

private lemma fourierInv_eq_integral_exp (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * t) * f ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only; rw [smul_eq_mul]; congr 2
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

/-- For `0 < ε`, `𝓕⁻ (dampedHilbertSymbol ε) t = π⁻¹ * t / (t² + ε²)`. -/
theorem fourierInv_dampedHilbertSymbol {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    𝓕⁻ (dampedHilbertSymbol ε) t =
      (Real.pi : ℂ)⁻¹ * (((t : ℝ) : ℂ) / ((t ^ 2 + ε ^ 2 : ℝ) : ℂ)) := by
  let a : ℝ := 2 * Real.pi * ε
  have ha : 0 < a := mul_pos Real.two_pi_pos hε
  have habs_ε : 2 * Real.pi * |ε| = a := by rw [abs_of_pos hε]
  have hint_all : Integrable (fun ξ : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ξ * t) * dampedHilbertSymbol ε ξ) volume := by
    refine (integrable_dampedHilbertSymbol hε.ne').norm.mono'
      (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ξ * t)).aestronglyMeasurable).mul
        (integrable_dampedHilbertSymbol hε.ne').aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp,
      show (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  rw [fourierInv_eq_integral_exp, ← intervalIntegral.integral_Iic_add_Ioi
    (hint_all.integrableOn (s := Iic (0 : ℝ))) (hint_all.integrableOn (s := Ioi (0 : ℝ)))]
  let z₁ : ℂ := (a : ℂ) + 2 * Real.pi * (t : ℂ) * Complex.I
  let z₂ : ℂ := -(a : ℂ) + 2 * Real.pi * (t : ℂ) * Complex.I
  have hIic : (∫ ξ in Iic (0 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * ξ * t) * dampedHilbertSymbol ε ξ) =
      Complex.I * ∫ ξ in Iic (0 : ℝ), Complex.exp (z₁ * ξ) := by
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iio fun ξ (hξ : ξ < 0) ↦ ?_
    have hsym : TauCeti.rieszSymbol (1 : ℝ) ξ = Complex.I := by
      rw [TauCeti.rieszSymbol_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        one_mul, Real.norm_eq_abs, abs_of_neg hξ, div_neg_self hξ.ne]; simp
    rw [dampedHilbertSymbol_def, habs_ε, hsym, abs_of_neg hξ, Complex.ofReal_exp,
      show Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        (Complex.I * Complex.exp ((↑(-(a * -ξ)) : ℂ))) =
        Complex.I * (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
          Complex.exp ((↑(-(a * -ξ)) : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast [z₁]; ring
  have hIoi : (∫ ξ in Ioi (0 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * ξ * t) * dampedHilbertSymbol ε ξ) =
      -Complex.I * ∫ ξ in Ioi (0 : ℝ), Complex.exp (z₂ * ξ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    have hsym : TauCeti.rieszSymbol (1 : ℝ) ξ = -Complex.I := by
      rw [TauCeti.rieszSymbol_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        one_mul, Real.norm_eq_abs, abs_of_pos hξ, div_self hξ.ne']; simp
    rw [dampedHilbertSymbol_def, habs_ε, hsym, abs_of_pos hξ, Complex.ofReal_exp,
      show Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        (-Complex.I * Complex.exp ((↑(-(a * ξ)) : ℂ))) =
        -Complex.I * (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
          Complex.exp ((↑(-(a * ξ)) : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast [z₂]; ring
  have hz₁_re : 0 < z₁.re := by simpa [z₁] using ha
  have hz₂_re : z₂.re < 0 := by simpa [z₂] using ha
  have hden_ne : ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < t ^ 2 + ε ^ 2).ne'
  rw [hIic, hIoi, integral_exp_mul_complex_Iic hz₁_re, integral_exp_mul_complex_Ioi hz₂_re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have halg : Complex.I * (1 / z₁) + -Complex.I * (-1 / z₂) =
      Complex.I * (z₁ + z₂) / (z₁ * z₂) := by
    field_simp [show z₁ ≠ 0 from fun h ↦ by simp [h] at hz₁_re,
      show z₂ ≠ 0 from fun h ↦ by simp [h] at hz₂_re]; ring
  rw [halg, show z₁ + z₂ = 4 * (Real.pi : ℂ) * (t : ℂ) * Complex.I by
      simp only [z₁, z₂, a]; push_cast; ring,
    show z₁ * z₂ = -4 * (Real.pi : ℂ) ^ 2 * ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) by
      simp only [z₁, z₂, a]; push_cast
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq,
    show Complex.I * (4 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) =
      -4 * (Real.pi : ℂ) * (t : ℂ) by
      linear_combination (4 * (Real.pi : ℂ) * (t : ℂ)) * Complex.I_sq]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hden_ne]

end Complex

namespace MeasureTheory

private lemma measurable_dampedHilbertSymbol (ε : ℝ) :
    Measurable (Complex.dampedHilbertSymbol ε) :=
  (TauCeti.measurable_rieszSymbol (1 : ℝ)).mul (by fun_prop)

/-- The `L^∞(ℝ)` class of `Complex.dampedHilbertSymbol ε`. -/
def dampedHilbertSymbolLp (ε : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound (measurable_dampedHilbertSymbol ε).aestronglyMeasurable 1
    (.of_forall (Complex.norm_dampedHilbertSymbol_le_one ε))).toLp _

/-- `dampedHilbertSymbolLp ε` agrees almost everywhere with `Complex.dampedHilbertSymbol ε`. -/
theorem coeFn_dampedHilbertSymbolLp (ε : ℝ) :
    dampedHilbertSymbolLp ε =ᵐ[volume] Complex.dampedHilbertSymbol ε := by
  unfold dampedHilbertSymbolLp; exact MemLp.coeFn_toLp _

/-- The `L^∞` norm of `dampedHilbertSymbolLp ε` is at most `1`. -/
theorem norm_dampedHilbertSymbolLp_le_one (ε : ℝ) : ‖dampedHilbertSymbolLp ε‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_dampedHilbertSymbolLp ε] with ξ hξ
  rw [hξ]; exact Complex.norm_dampedHilbertSymbol_le_one ε ξ

/-- Bounded `L²(-s, s)` operator compressing the damped Hilbert Fourier multiplier at scale `ε`. -/
def finiteHilbertRegCLM (s ε : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioo (-s) s)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo (-s) s)) :=
  (finiteIntervalRestrictCLM s).comp ((Lp.fourierMultiplierCLM ℂ (dampedHilbertSymbolLp ε)).comp
    (finiteIntervalZeroExtendLI s).toContinuousLinearMap)

/-- Definitional formula for `MeasureTheory.finiteHilbertRegCLM`. -/
theorem finiteHilbertRegCLM_def (s ε : ℝ) :
    finiteHilbertRegCLM s ε = (finiteIntervalRestrictCLM s).comp
      ((Lp.fourierMultiplierCLM ℂ (dampedHilbertSymbolLp ε)).comp
        (finiteIntervalZeroExtendLI s).toContinuousLinearMap) := by rfl

private lemma coeFn_fourierInv_of_integrable (w : Lp ℂ 2 (volume : Measure ℝ)) {g : ℝ → ℂ}
    (hg : Integrable g volume) (hwg : (w : ℝ → ℂ) =ᵐ[volume] g) :
    (𝓕⁻ w : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ g :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ w)
    hg.continuous_fourierInv.locallyIntegrable fun φ ↦ by
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.fourierInv_toTemperedDistribution_apply w hg hwg φ

private lemma coeFn_fourierMultiplier_dampedHilbertSymbolLp {s ε : ℝ} (hε : 0 < ε)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    (Lp.fourierMultiplierCLM ℂ (dampedHilbertSymbolLp ε)
      (finiteIntervalZeroExtendLI s u) : ℝ → ℂ) =ᵐ[volume] Complex.finiteHilbertReg s ε u := by
  let v := finiteIntervalZeroExtendLI s u
  let v₀ : ℝ → ℂ := (Ioo (-s) s).indicator u
  have : IsFiniteMeasure (volume.restrict (Ioo (-s) s)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo, ENNReal.ofReal_ne_top])
  have hv₀_int : Integrable v₀ volume :=
    IntegrableOn.integrable_indicator ((Lp.memLp u).integrable one_le_two) measurableSet_Ioo
  have hv₀_l2 : MemLp v₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp u)
  have hFv : (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 v₀ := by
    rw [show v = hv₀_l2.toLp v₀ from
      Lp.ext ((coeFn_finiteIntervalZeroExtendLI s u).trans (MemLp.coeFn_toLp hv₀_l2).symm)]
    exact hv₀_int.coeFn_fourier_toLp hv₀_l2
  let g : ℝ → ℂ := fun ξ ↦ Complex.dampedHilbertSymbol ε ξ * 𝓕 v₀ ξ
  have hg_int : Integrable g volume :=
    ((Complex.integrable_dampedHilbertSymbol hε.ne').bdd_mul (c := ∫ y : ℝ, ‖v₀ y‖)
      hv₀_int.continuous_fourier.aestronglyMeasurable (.of_forall fun ξ ↦ by
        rw [Real.fourier_eq']
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun y ↦ ?_))
        dsimp only; rw [norm_smul, Complex.norm_exp,
          show (↑(-2 * Real.pi * (inner ℝ y ξ : ℝ)) * Complex.I).re = 0 by simp,
          Real.exp_zero, one_mul])).congr (.of_forall fun _ ↦ mul_comm _ _)
  have hprod_ae :
      ((dampedHilbertSymbolLp ε • 𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] g := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (dampedHilbertSymbolLp ε) (𝓕 v),
      coeFn_dampedHilbertSymbolLp ε, hFv] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3]
  rw [Lp.fourierMultiplierCLM_apply]
  filter_upwards [coeFn_fourierInv_of_integrable _ hg_int hprod_ae] with x hx; rw [hx]
  let H : ℝ → ℝ → ℂ := fun ξ y ↦
    Complex.exp (2 * Real.pi * Complex.I * (x - y) * ξ) * Complex.dampedHilbertSymbol ε ξ * v₀ y
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine ((Complex.integrable_dampedHilbertSymbol hε.ne').norm.mul_prod hv₀_int.norm).mono'
      ((((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (x - p.2) * p.1)).mul
        ((measurable_dampedHilbertSymbol ε).comp measurable_fst)).aestronglyMeasurable).mul
        hv₀_int.aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]; rw [norm_mul, norm_mul, Complex.norm_exp,
      show (2 * Real.pi * Complex.I * ((x : ℂ) - p.2) * p.1).re = 0 by simp, Real.exp_zero, one_mul]
  have hF_lhs : 𝓕⁻ g x = ∫ ξ : ℝ, ∫ y : ℝ, H ξ y := by
    rw [Complex.fourierInv_eq_integral_exp]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [g]; rw [Real.fourier_eq', ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only [H]; rw [smul_eq_mul,
      show Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (Complex.dampedHilbertSymbol ε ξ *
          (Complex.exp (↑(-2 * Real.pi * (inner ℝ y ξ : ℝ)) * Complex.I) * v₀ y)) =
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) +
          ↑(-2 * Real.pi * (inner ℝ y ξ : ℝ)) * Complex.I) *
          Complex.dampedHilbertSymbol ε ξ * v₀ y by rw [Complex.exp_add]; ring]
    congr 3; push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  rw [hF_lhs, integral_integral_swap hH_int]
  have hF_rhs : (∫ y : ℝ, ∫ ξ : ℝ, H ξ y) =
      ∫ y : ℝ, v₀ y * 𝓕⁻ (Complex.dampedHilbertSymbol ε) (x - y) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [H, integral_mul_const, Complex.fourierInv_eq_integral_exp]
    rw [mul_comm _ (v₀ y)]; congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  rw [hF_rhs]; simp_rw [Complex.fourierInv_dampedHilbertSymbol hε]
  rw [show (fun y : ℝ ↦ v₀ y *
      ((Real.pi : ℂ)⁻¹ * (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ)))) =
      (Ioo (-s) s).indicator (fun y : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        (u y * (((x - y : ℝ) : ℂ) / (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ)))) by
    ext y; by_cases hy : y ∈ Ioo (-s) s
    · simp only [v₀, indicator_of_mem hy]; ring
    · simp [v₀, hy], integral_indicator measurableSet_Ioo, integral_const_mul,
    Complex.finiteHilbertReg_def]

/-- For `0 < ε`, `Complex.finiteHilbertReg s ε u` belongs to `L²(-s, s)`. -/
theorem memLp_finiteHilbertReg (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    MemLp (Complex.finiteHilbertReg s ε u) 2 (volume.restrict (Ioo (-s) s)) :=
  (Lp.memLp (finiteHilbertRegCLM s ε u)).ae_eq <| Filter.EventuallyEq.trans
    (coeFn_finiteIntervalRestrictCLM s _)
    (ae_restrict_of_ae (coeFn_fourierMultiplier_dampedHilbertSymbolLp hε u))

/-- For `0 < ε`, `finiteHilbertRegCLM s ε u` agrees a.e. on `(-s, s)` with `finiteHilbertReg`. -/
theorem coeFn_finiteHilbertRegCLM (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    (finiteHilbertRegCLM s ε u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)]
      Complex.finiteHilbertReg s ε u :=
  Filter.EventuallyEq.trans (coeFn_finiteIntervalRestrictCLM s _)
    (ae_restrict_of_ae (coeFn_fourierMultiplier_dampedHilbertSymbolLp hε u))

/-- For `0 < ε`, the `L²(-s, s)` class of `finiteHilbertReg s ε u` equals `finiteHilbertRegCLM`. -/
theorem toLp_finiteHilbertReg_eq (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    (memLp_finiteHilbertReg s hε u).toLp (Complex.finiteHilbertReg s ε u) =
      finiteHilbertRegCLM s ε u :=
  Lp.ext <| Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) (coeFn_finiteHilbertRegCLM s hε u).symm

/-- Strong `L²(-s, s)` convergence `finiteHilbertRegCLM s ε u → finiteHilbertCLM s u` (`ε → 0⁺`). -/
theorem tendsto_finiteHilbertRegCLM_apply (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    Tendsto (fun ε : ℝ ↦ finiteHilbertRegCLM s ε u) (𝓝[>] 0) (𝓝 (finiteHilbertCLM s u)) := by
  refine tendsto_iff_seq_tendsto.2 fun εseq hεseq ↦ ?_
  have hε0 : Tendsto εseq atTop (𝓝 (0 : ℝ)) := hεseq.mono_right nhdsWithin_le_nhds
  have hae_sym : ∀ᵐ ξ ∂(volume : Measure ℝ), Tendsto (fun k : ℕ ↦ dampedHilbertSymbolLp (εseq k) ξ)
      atTop (𝓝 (TauCeti.rieszSymbolLp (1 : ℝ) ξ)) := by
    filter_upwards [ae_all_iff.2 fun k ↦ coeFn_dampedHilbertSymbolLp (εseq k),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hk h0
    simp_rw [hk, h0, Complex.dampedHilbertSymbol_def]
    have hexp : Tendsto (fun k : ℕ ↦ (Real.exp (-(2 * Real.pi * |εseq k| * |ξ|)) : ℂ))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((Complex.continuous_ofReal.comp
        Real.continuous_exp).continuousAt.tendsto.comp
          (by simpa using ((hε0.abs.const_mul (2 * Real.pi)).mul_const |ξ|).neg :
            Tendsto (fun k : ℕ ↦ -(2 * Real.pi * |εseq k| * |ξ|)) atTop (𝓝 0)))
    simpa using tendsto_const_nhds.mul hexp
  simpa only [Function.comp_def, finiteHilbertRegCLM_def, finiteHilbertCLM_def,
    TauCeti.rieszTransform_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap] using
      ((finiteIntervalRestrictCLM s).continuous.tendsto _).comp
        (Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (C := 1)
          (Eventually.of_forall fun k ↦ norm_dampedHilbertSymbolLp_le_one (εseq k))
          hae_sym (finiteIntervalZeroExtendLI s u))

/-- Sequential `L²(-s, s)` convergence of `finiteHilbertReg s (1 / (k + 1)) u`. -/
theorem tendsto_toLp_finiteHilbertReg_nat (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    Tendsto (fun k : ℕ ↦ (memLp_finiteHilbertReg s (Nat.one_div_pos_of_nat (n := k)) u).toLp
      (Complex.finiteHilbertReg s (1 / ((k : ℝ) + 1)) u)) atTop (𝓝 (finiteHilbertCLM s u)) := by
  rw [show (fun k : ℕ ↦ (memLp_finiteHilbertReg s (Nat.one_div_pos_of_nat (n := k)) u).toLp
      (Complex.finiteHilbertReg s (1 / ((k : ℝ) + 1)) u)) =
      fun k : ℕ ↦ finiteHilbertRegCLM s (1 / ((k : ℝ) + 1)) u from
    funext fun _ ↦ toLp_finiteHilbertReg_eq s Nat.one_div_pos_of_nat u]
  exact (tendsto_finiteHilbertRegCLM_apply s u).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ ↦ Nat.one_div_pos_of_nat⟩)

/-- Pointwise-to-`L²` bridge: if `u : ℝ → ℂ` is continuous on `[-s, s]` with `L²(-s, s)` class
`u_lp` and `finiteHilbertReg s ε u x` converges a.e., then `finiteHilbertCLM s u_lp` agrees a.e.
with `Complex.finiteHilbertPV s u`. -/
theorem ae_eq_finiteHilbertPV_of_continuousOn {s : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc (-s) s)) (u_lp : Lp ℂ 2 (volume.restrict (Ioo (-s) s)))
    (hu_lp : (u_lp : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)] u)
    (hconv : ∀ᵐ x ∂(volume.restrict (Ioo (-s) s)),
      ∃ L : ℂ, Tendsto (fun ε : ℝ ↦ Complex.finiteHilbertReg s ε u x) (𝓝[>] 0) (𝓝 L)) :
    (finiteHilbertCLM s u_lp : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)]
      Complex.finiteHilbertPV s u := by
  let εseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hεseq_pos : ∀ k : ℕ, 0 < εseq k := fun _ ↦ Nat.one_div_pos_of_nat
  have hεseq_lim : Tendsto εseq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hεseq_pos⟩
  obtain ⟨ns, hns, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((tendsto_finiteHilbertRegCLM_apply s u_lp).comp hεseq_lim)).exists_seq_tendsto_ae
  have hae_eval : ∀ᵐ x ∂(volume.restrict (Ioo (-s) s)),
      ∀ k : ℕ, finiteHilbertRegCLM s (εseq k) u_lp x = Complex.finiteHilbertReg s (εseq k) u x := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [coeFn_finiteHilbertRegCLM s (hεseq_pos k) u_lp] with x hx
    rw [hx, Complex.finiteHilbertReg_def, Complex.finiteHilbertReg_def]; congr 1
    exact integral_congr_ae (hu_lp.mono fun y hy ↦ by dsimp only; rw [hy])
  have hu_int : IntegrableOn u (Ioo (-s) s) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub, hae_eval, hconv] with x hx hsub hev
    ⟨L, hL⟩
  rw [Complex.finiteHilbertPV_eq_of_tendsto_finiteHilbertReg hu_int hx
    ((hu.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx)) hL]
  exact tendsto_nhds_unique hsub
    ((hL.comp (hεseq_lim.comp hns.tendsto_atTop)).congr fun k ↦ (hev (ns k)).symm)

end MeasureTheory
end
