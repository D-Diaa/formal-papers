/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing.PshMultiplierIdeal
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Poincaré–Lelong Green Inversion and Nadel Multiplier Vanishing

Poincaré–Lelong curvature-current identity and Green-current inversion, strict-curvature Demailly
regularization, Hörmander–Demailly `L²` Nadel vanishing and non-klt cosupport/divisor extraction,
and closed `0`-binder ground realizations and sharpness counterexamples (Nadel 1990; Demailly 1993).
-/

public section
noncomputable section

open Complex ComplexConjugate Filter Finset Function InnerProductSpace Laplacian Manifold
  MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ### 1. Poincaré–Lelong Curvature-Current Identity and Green-Current Inversion -/
section PoincareLelongGreen
open scoped RealInnerProductSpace
/-- Real Laplacian `Δ η (z) = D²η(z)(1, 1) + D²η(z)(i, i) = 4 ∂_z ∂_{z̄} η(z)` on `ℂ`. -/
@[expose] def realLaplacianC (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ η) z 1 1 + fderiv ℝ (fderiv ℝ η) z I I

/-- Distributional pairing `⟨(i / π) ∂∂̄ u, η⟩ := (2π)⁻¹ ∫_ℂ u(z) Δ η(z) dA(z)` on `ℂ`. -/
@[expose] def ddbarPairingC (u : ℂ → ℝ) (η : ℂ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ z : ℂ, (u z : ℂ) * realLaplacianC η z ∂volume

/-- Real Laplacian `Δ_{ℂⁿ} η (z) = ∑_j (D²η(e_j, e_j) + D²η(i e_j, i e_j))` on `Fin n → ℂ`. -/
@[expose] def realLaplacianCn {n : ℕ} (η : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, (fderiv ℝ (fderiv ℝ η) z (Pi.single j 1) (Pi.single j 1) +
    fderiv ℝ (fderiv ℝ η) z (Pi.single j I) (Pi.single j I))

/-- Euclidean-trace distributional pairing
`⟨(i / π) ∂∂̄ u, η⟩_{ω₀} := (2π)⁻¹ ∫_{ℂⁿ} u(z) Δ_{ℂⁿ} η(z) dV(z)` on `Fin n → ℂ`
(pairing `(i / π) ∂∂̄ u` against the standard Euclidean Kähler form `ω₀^{n-1} / (n-1)!`). -/
@[expose] def ddbarPairingCn {n : ℕ} (u : (Fin n → ℂ) → ℝ) (η : (Fin n → ℂ) → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ z : Fin n → ℂ, (u z : ℂ) * realLaplacianCn η z ∂volume

/-- Vanishing of the 1D distributional pairing on the zero potential. -/
@[simp] theorem ddbarPairingC_zero (η : ℂ → ℂ) : ddbarPairingC 0 η = 0 := by simp [ddbarPairingC]

/-- Vanishing of the `ℂⁿ` distributional pairing on the zero potential. -/
@[simp] theorem ddbarPairingCn_zero {n : ℕ} (η : (Fin n → ℂ) → ℂ) :
    ddbarPairingCn (n := n) 0 η = 0 := by simp [ddbarPairingCn]

private lemma fderiv2_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {z : E} (hz : z ∉ tsupport f) : fderiv ℝ (fderiv ℝ f) z = 0 := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 z] 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hz).fderiv.mono fun _ hw ↦ by simpa [fderiv_const] using hw
  rw [h1.fderiv_eq]; simp

private lemma continuous_fderiv2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ 2 f) (v : E) : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) :=
  (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).clm_apply continuous_const

private lemma hasCompactSupport_fderiv2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hs : HasCompactSupport f) (v : E) :
    HasCompactSupport (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact fun _ hz ↦ by
    by_contra h; exact hz (by simp [fderiv2_eq_zero_of_notMem_tsupport h])

private lemma fderiv2_clm_comp_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (v : E) :
    fderiv ℝ (fderiv ℝ (L ∘ f)) z v v = L (fderiv ℝ (fderiv ℝ f) z v v) := by
  have h1 : fderiv ℝ (L ∘ f) =ᶠ[𝓝 z] (ContinuousLinearMap.compL ℝ E F G L) ∘ fderiv ℝ f :=
    (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))).mono fun w hw ↦
      (L.hasFDerivAt.comp w (hw.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [h1.fderiv_eq, ((ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp z
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  simp

private lemma fderiv_apply_eq_fderiv2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (v : E) : fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  simpa using congrArg (fun L : E →L[ℝ] F ↦ L v) (hd.clm_apply (hasFDerivAt_const v z)).fderiv

private lemma laplacian_eq_realLaplacianC_real {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    (Δ f z : ℂ) = realLaplacianC (fun w ↦ (f w : ℂ)) z := by
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)),
    fderiv_apply_eq_fderiv2 hf 1, fderiv_apply_eq_fderiv2 hf I, Complex.ofReal_add, realLaplacianC,
    show (fun w ↦ (f w : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
    fderiv2_clm_comp_apply Complex.ofRealCLM hf 1, fderiv2_clm_comp_apply Complex.ofRealCLM hf I]
  rfl

private lemma continuous_realLaplacianC {η : ℂ → ℂ} (hη : ContDiff ℝ 2 η) :
    Continuous (realLaplacianC η) :=
  (continuous_fderiv2_apply hη 1).add (continuous_fderiv2_apply hη I)

private lemma hasCompactSupport_realLaplacianC {η : ℂ → ℂ} (hs : HasCompactSupport η) :
    HasCompactSupport (realLaplacianC η) :=
  (hasCompactSupport_fderiv2_apply hs 1).add (hasCompactSupport_fderiv2_apply hs I)

private lemma continuous_realLaplacianCn {n : ℕ} {η : (Fin n → ℂ) → ℂ} (hη : ContDiff ℝ 2 η) :
    Continuous (realLaplacianCn η) := by
  rw [show realLaplacianCn η = ∑ j : Fin n, fun z ↦
      fderiv ℝ (fderiv ℝ η) z (Pi.single j 1) (Pi.single j 1) +
        fderiv ℝ (fderiv ℝ η) z (Pi.single j I) (Pi.single j I) from
    funext fun z ↦ by simp [realLaplacianCn]]
  exact Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ↦ Continuous.add) continuous_const
    fun _ _ ↦ (continuous_fderiv2_apply hη _).add (continuous_fderiv2_apply hη _)

private lemma hasCompactSupport_realLaplacianCn {n : ℕ} {η : (Fin n → ℂ) → ℂ}
    (hs : HasCompactSupport η) : HasCompactSupport (realLaplacianCn η) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact fun _ hz ↦ by
    by_contra h; exact hz (by simp [realLaplacianCn, fderiv2_eq_zero_of_notMem_tsupport h])

private lemma integral_mul_fderiv2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {u η : E → ℂ} (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η)
    (hs : HasCompactSupport η) (v : E) :
    ∫ x, u x * fderiv ℝ (fderiv ℝ η) x v v ∂μ = ∫ x, fderiv ℝ (fderiv ℝ u) x v v * η x ∂μ := by
  have h1 (f : E → ℂ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hs1 : HasCompactSupport (fun x ↦ fderiv ℝ η x v) :=
    (hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L v) rfl
  have hdu := h1 u hu; have hdη := h1 η hη
  have hmid : Integrable (fun x ↦ fderiv ℝ u x v * fderiv ℝ η x v) μ :=
    (hdu.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hs1.mul_left
  have hrew (f : E → ℂ) (hf : ContDiff ℝ 2 f) (x : E) :
      fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun w ↦ fderiv ℝ f w v) x v :=
    (fderiv_apply_eq_fderiv2 hf.contDiffAt v).symm
  simp_rw [hrew η hη, hrew u hu]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hmid
      ((hu.continuous.mul (continuous_fderiv2_apply hη v)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv2_apply hs v).mul_left |>.congr (ae_of_all _ fun x ↦ by
          simp [fderiv_apply_eq_fderiv2 hη.contDiffAt v]))
      ((hu.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hs1.mul_left)
      (fun x _ ↦ hu.differentiable (by norm_num) x) (fun x _ ↦ hdη.differentiable one_ne_zero x),
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((continuous_fderiv2_apply hu v).mul hη.continuous).integrable_of_hasCompactSupport
        hs.mul_left |>.congr (ae_of_all _ fun x ↦ by
          simp [fderiv_apply_eq_fderiv2 hu.contDiffAt v])) hmid
      ((hdu.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ ↦ hdu.differentiable one_ne_zero x) (fun x _ ↦ hη.differentiable (by norm_num) x),
    neg_neg]

private lemma integral_mul_realLaplacianC_eq {u η : ℂ → ℂ} (hu : ContDiff ℝ 2 u)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    ∫ z : ℂ, u z * realLaplacianC η z ∂volume = ∫ z : ℂ, realLaplacianC u z * η z ∂volume := by
  have hL (v : ℂ) : Integrable (fun z ↦ u z * fderiv ℝ (fderiv ℝ η) z v v) volume :=
    (hu.continuous.mul (continuous_fderiv2_apply hη v)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv2_apply hs v).mul_left
  have hR (v : ℂ) : Integrable (fun z ↦ fderiv ℝ (fderiv ℝ u) z v v * η z) volume :=
    ((continuous_fderiv2_apply hu v).mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left
  simp only [realLaplacianC, mul_add, add_mul]
  rw [integral_add (hL 1) (hL I), integral_add (hR 1) (hR I),
    integral_mul_fderiv2_eq hu hη hs 1, integral_mul_fderiv2_eq hu hη hs I]

private lemma integral_mul_realLaplacianCn_eq {n : ℕ} {u η : (Fin n → ℂ) → ℂ}
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    ∫ z : Fin n → ℂ, u z * realLaplacianCn η z ∂volume =
      ∫ z : Fin n → ℂ, realLaplacianCn u z * η z ∂volume := by
  have hL (v : Fin n → ℂ) : Integrable (fun z ↦ u z * fderiv ℝ (fderiv ℝ η) z v v) volume :=
    (hu.continuous.mul (continuous_fderiv2_apply hη v)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv2_apply hs v).mul_left
  have hR (v : Fin n → ℂ) : Integrable (fun z ↦ fderiv ℝ (fderiv ℝ u) z v v * η z) volume :=
    ((continuous_fderiv2_apply hu v).mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left
  simp only [realLaplacianCn, mul_sum, sum_mul]
  rw [integral_finsetSum _ fun _ _ ↦ by simp_rw [mul_add]; exact (hL _).add (hL _),
    integral_finsetSum _ fun _ _ ↦ by simp_rw [add_mul]; exact (hR _).add (hR _)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [mul_add, add_mul]
  rw [integral_add (hL _) (hL _), integral_add (hR _) (hR _),
    integral_mul_fderiv2_eq hu hη hs _, integral_mul_fderiv2_eq hu hη hs _]

private lemma integrable_log_norm_sub_mul_compact (a : ℂ) {g : ℂ → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun z : ℂ ↦ (Real.log ‖z - a‖ : ℂ) * g z) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ) * g (w + a)) volume :=
    ((TauCeti.locallyIntegrable_log_norm (E := ℂ)
      (μ := volume)).integrable_smul_right_of_hasCompactSupport
      (hg.comp (continuous_id.add continuous_const))
      (hs.comp_homeomorph (Homeomorph.addRight a))).congr
      (ae_of_all _ fun _ ↦ by simp [Complex.real_smul])
  simpa [sub_add_cancel] using h0.comp_sub_right a

private lemma integral_log_norm_mul_laplacian_real {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ∫ z : ℂ, Real.log ‖z‖ * Δ f z ∂volume = 2 * Real.pi * f 0 := by
  let k (t : ℝ) (z : ℂ) : ℝ := (2 : ℝ)⁻¹ * (Real.log (‖z‖ ^ 2 + t) - Real.log (1 + t))
  let dk (v : ℂ) (t : ℝ) (z : ℂ) : ℝ := (‖z‖ ^ 2 + t)⁻¹ * ⟪z, v⟫
  have hk_fd (t : ℝ) (ht : 0 < t) (z : ℂ) :
      HasFDerivAt (k t) ((‖z‖ ^ 2 + t)⁻¹ • innerSL ℝ z) z :=
    (((((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const t).log
      (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne').sub_const _).const_mul
      (2 : ℝ)⁻¹).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hk_le {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ≠ 0) : |k t z| ≤ |Real.log ‖z‖| := by
    have hr : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz)
    have hmul := (Real.log_mul hr.ne' (by linarith : (0 : ℝ) < 1 + t).ne').symm
    have habs : |Real.log (‖z‖ ^ 2 + t) - Real.log (1 + t)| ≤ |Real.log (‖z‖ ^ 2)| := by
      rcases le_total 1 (‖z‖ ^ 2) with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith))),
          abs_of_nonneg (Real.log_nonneg h)]
        linarith [Real.log_le_log (by linarith) (by nlinarith : ‖z‖ ^ 2 + t ≤ ‖z‖ ^ 2 * (1 + t))]
      · rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log (by linarith) (by linarith))),
          abs_of_nonpos (Real.log_nonpos hr.le h)]
        linarith [Real.log_le_log (by positivity) (by nlinarith : ‖z‖ ^ 2 * (1 + t) ≤ ‖z‖ ^ 2 + t)]
    rw [show k t z = (2 : ℝ)⁻¹ * (Real.log (‖z‖ ^ 2 + t) - Real.log (1 + t)) from rfl,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at habs; linarith
  have hloc_inv (v : ℂ) : LocallyIntegrable (fun z : ℂ ↦ ‖z‖ ^ (-(1 : ℝ)) * ‖v‖) volume :=
    locallyIntegrable_of_norm_le_rpow (E := ℂ) (α := 1) (C := ‖v‖)
      (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex])
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
          mul_comm])
      ((continuous_norm.measurable.pow_const _).mul measurable_const).aestronglyMeasurable
  have hibp_log (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : ℂ) :
      ∫ z : ℂ, Real.log ‖z‖ * fderiv ℝ g z v ∂volume =
        -∫ z : ℂ, (‖z‖ ^ 2)⁻¹ * ⟪z, v⟫ * g z ∂volume := by
    let seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹; have hsp (n : ℕ) : 0 < seq n := by positivity
    have hst : Tendsto seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hgc' : HasCompactSupport (fun z ↦ fderiv ℝ g z v) :=
      (hgc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) rfl
    have hg' : Continuous (fun z ↦ fderiv ℝ g z v) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hck (n : ℕ) : Continuous (k (seq n)) := continuous_const.mul
      ((((continuous_norm.pow 2).add continuous_const).log fun z ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (hsp n)).ne').sub continuous_const)
    have hcdk (n : ℕ) : Continuous (dk v (seq n)) :=
      (((continuous_norm.pow 2).add continuous_const).inv₀ fun z ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (hsp n)).ne').mul
        (continuous_id.inner continuous_const)
    have hibp_n (n : ℕ) : ∫ z : ℂ, k (seq n) z * fderiv ℝ g z v ∂volume =
        -∫ z : ℂ, dk v (seq n) z * g z ∂volume := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
        (((hcdk n).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left |>.congr
          (ae_of_all _ fun z ↦ by
            dsimp only [Pi.mul_apply]; rw [(hk_fd _ (hsp n) z).fderiv]; simp [dk]))
        (((hck n).mul hg').integrable_of_hasCompactSupport hgc'.mul_left)
        (((hck n).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
        (fun z _ ↦ (hk_fd _ (hsp n) z).differentiableAt) (fun z _ ↦ hg.differentiable one_ne_zero z)
      simpa [fun z ↦ (hk_fd _ (hsp n) z).fderiv, dk] using h
    have hL : Tendsto (fun n ↦ ∫ z : ℂ, k (seq n) z * fderiv ℝ g z v ∂volume) atTop
        (𝓝 (∫ z : ℂ, Real.log ‖z‖ * fderiv ℝ g z v ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ |Real.log ‖z‖| * ‖fderiv ℝ g z v‖)
        (fun n ↦ ((hck n).mul hg').aestronglyMeasurable)
        (((TauCeti.locallyIntegrable_log_norm (E := ℂ)
          (μ := volume)).integrable_smul_right_of_hasCompactSupport
          hg' hgc').norm.congr (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])) (fun n ↦ ?_) ?_
      · filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hk_le (hsp n).le hz) (abs_nonneg _)
      · filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
        have hklim : Tendsto (fun n ↦ k (seq n) z) atTop (𝓝 (Real.log ‖z‖)) := by
          simpa [k, Real.log_pow] using
            (((Real.continuousAt_log (by simpa using hz : ‖z‖ ^ 2 + (0 : ℝ) ≠ 0)).tendsto.comp
              ((tendsto_const_nhds (x := ‖z‖ ^ 2)).add hst)).sub
              ((Real.continuousAt_log one_ne_zero).tendsto.comp
                (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hst))).const_mul (2 : ℝ)⁻¹
        exact hklim.mul tendsto_const_nhds
    have hR : Tendsto (fun n ↦ ∫ z : ℂ, dk v (seq n) z * g z ∂volume) atTop
        (𝓝 (∫ z : ℂ, (‖z‖ ^ 2)⁻¹ * ⟪z, v⟫ * g z ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ (‖z‖ ^ (-(1 : ℝ)) * ‖v‖) * ‖g z‖)
        (fun n ↦ ((hcdk n).mul hg.continuous).aestronglyMeasurable)
        (by simpa [smul_eq_mul] using
          (hloc_inv v).integrable_smul_right_of_hasCompactSupport hg.continuous.norm hgc.norm)
        (fun n ↦ ?_) ?_
      · filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
        have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [show dk v (seq n) z = (‖z‖ ^ 2 + seq n)⁻¹ * ⟪z, v⟫ from rfl, abs_mul,
          abs_of_pos (inv_pos.2 (add_pos (sq_pos_of_pos hz0) (hsp n)))]
        calc (‖z‖ ^ 2 + seq n)⁻¹ * |⟪z, v⟫| ≤ (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖v‖) :=
              mul_le_mul (inv_anti₀ (sq_pos_of_pos hz0) (by linarith [hsp n]))
                (abs_real_inner_le_norm z v) (abs_nonneg _) (by positivity)
          _ = ‖z‖ ^ (-(1 : ℝ)) * ‖v‖ := by rw [Real.rpow_neg_one]; field_simp [hz0.ne']
      · filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
        have h1 : Tendsto (fun n ↦ dk v (seq n) z) atTop (𝓝 ((‖z‖ ^ 2 + 0)⁻¹ * ⟪z, v⟫)) :=
          ((continuousAt_inv₀ (by simpa using hz)).tendsto.comp
            ((tendsto_const_nhds (x := ‖z‖ ^ 2)).add hst)).mul tendsto_const_nhds
        simpa using h1.mul tendsto_const_nhds
    exact tendsto_nhds_unique (hL.congr fun n ↦ hibp_n n) hR.neg
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc1 (v : ℂ) : HasCompactSupport (fun z ↦ fderiv ℝ f z v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) rfl
  have hint_dir (v : ℂ) :
      Integrable (fun z ↦ Real.log ‖z‖ * fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v) volume := by
    simpa only [smul_eq_mul] using (TauCeti.locallyIntegrable_log_norm (E := ℂ)
      (μ := volume)).integrable_smul_right_of_hasCompactSupport
      (((hf1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (((hc1 v).fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) rfl)
  have hint_r (v : ℂ) : Integrable (fun z ↦ (‖z‖ ^ 2)⁻¹ * ⟪z, v⟫ * fderiv ℝ f z v) volume := by
    refine (show Integrable (fun z ↦ (‖z‖ ^ (-(1 : ℝ)) * ‖v‖) * ‖fderiv ℝ f z v‖) volume by
      simpa [smul_eq_mul] using (hloc_inv v).integrable_smul_right_of_hasCompactSupport
        ((hf1.continuous.clm_apply continuous_const).norm) (hc1 v).norm).mono'
      ((((continuous_norm.measurable.pow_const 2).inv.mul
        (continuous_id.inner continuous_const).measurable).mul
        (hf1.continuous.clm_apply continuous_const).measurable).aestronglyMeasurable) ?_
    filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos hz0)),
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc (‖z‖ ^ 2)⁻¹ * |⟪z, v⟫| ≤ (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by positivity)
      _ = ‖z‖ ^ (-(1 : ℝ)) * ‖v‖ := by rw [Real.rpow_neg_one]; field_simp [hz0.ne']
  have hsum : ∫ z : ℂ, Real.log ‖z‖ * Δ f z ∂volume =
      -∫ z : ℂ, ‖z‖ ^ (-(2 : ℝ)) * fderiv ℝ f z z ∂volume := by
    simp_rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (hf1.differentiable one_ne_zero _), mul_add]
    rw [integral_add (hint_dir 1) (hint_dir I),
      hibp_log _ (hf1.clm_apply contDiff_const) (hc1 1) 1,
      hibp_log _ (hf1.clm_apply contDiff_const) (hc1 I) I,
      ← neg_add, ← integral_add (hint_r 1) (hint_r I)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hfd : fderiv ℝ f z z = ⟪z, (1 : ℂ)⟫ * fderiv ℝ f z 1 + ⟪z, I⟫ * fderiv ℝ f z I := by
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg (fderiv ℝ f z)
        (show z = ⟪z, (1 : ℂ)⟫ • (1 : ℂ) + ⟪z, I⟫ • I by apply Complex.ext <;> simp [Complex.inner])
    dsimp only; rw [hfd, Real.rpow_neg (norm_nonneg z), Real.rpow_two]; ring
  have hrad := TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self
    (μ := (volume : Measure ℂ)) (hf.of_le one_le_two) hc
  rw [Complex.finrank_real_complex, show volume.real (ball (0 : ℂ) 1) = Real.pi by
    simp [Measure.real, Complex.volume_ball]] at hrad
  push_cast at hrad; rw [hsum, hrad]; ring

/-- **Distributional fundamental solution on `ℂ`**: for every `a : ℂ` and every compactly supported
`C²` test function `η : ℂ → ℂ`,
`⟨(i / π) ∂∂̄ log ‖z - a‖, η⟩ = (2π)⁻¹ ∫_ℂ log ‖z - a‖ · Δ η(z) dA(z) = η a`. -/
theorem poincareLelong_log_norm_sub (a : ℂ) {η : ℂ → ℂ} (hη : ContDiff ℝ 2 η)
    (hsupp : HasCompactSupport η) : ddbarPairingC (fun z ↦ Real.log ‖z - a‖) η = η a := by
  have hreal (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
      ddbarPairingC (fun z ↦ Real.log ‖z - a‖) (fun z ↦ (f z : ℂ)) = (f a : ℂ) := by
    have h1 := integral_log_norm_mul_laplacian_real (f := fun y : ℂ ↦ f (y + a))
      (hf.comp (contDiff_id.add contDiff_const))
      (by simpa [Function.comp_def] using hfs.comp_homeomorph (Homeomorph.addRight a))
    rw [TauCeti.laplacian_comp_add_right, zero_add] at h1
    have h2 : ∫ z : ℂ, Real.log ‖z - a‖ * Δ f z ∂volume = 2 * Real.pi * f a := by
      rw [← integral_add_right_eq_self (fun z ↦ Real.log ‖z - a‖ * Δ f z) a]; simpa using h1
    have hcast : ∫ z : ℂ, (Real.log ‖z - a‖ : ℂ) * realLaplacianC (fun w ↦ (f w : ℂ)) z ∂volume =
        ((∫ z : ℂ, Real.log ‖z - a‖ * Δ f z ∂volume : ℝ) : ℂ) := by
      simp_rw [← laplacian_eq_realLaplacianC_real hf.contDiffAt, ← Complex.ofReal_mul]
      exact integral_ofReal
    rw [ddbarPairingC, hcast, h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hre_cd : ContDiff ℝ 2 (fun w ↦ (η w).re) := Complex.reCLM.contDiff.comp hη
  have him_cd : ContDiff ℝ 2 (fun w ↦ (η w).im) := Complex.imCLM.contDiff.comp hη
  have hre_s : HasCompactSupport (fun w ↦ (η w).re) := hsupp.comp_left Complex.zero_re
  have him_s : HasCompactSupport (fun w ↦ (η w).im) := hsupp.comp_left Complex.zero_im
  have hlap (z : ℂ) : realLaplacianC η z = realLaplacianC (fun w ↦ ((η w).re : ℂ)) z +
      realLaplacianC (fun w ↦ ((η w).im : ℂ)) z * I := by
    have hfd2 (v : ℂ) : fderiv ℝ (fderiv ℝ η) z v v =
        ((fderiv ℝ (fderiv ℝ (Complex.reCLM ∘ η)) z v v : ℝ) : ℂ) +
          ((fderiv ℝ (fderiv ℝ (Complex.imCLM ∘ η)) z v v : ℝ) : ℂ) * I := by
      rw [fderiv2_clm_comp_apply Complex.reCLM (z := z) hη.contDiffAt v,
        fderiv2_clm_comp_apply Complex.imCLM (z := z) hη.contDiffAt v]
      exact (Complex.re_add_im _).symm
    have hof (g : ℂ → ℝ) (hg : ContDiff ℝ 2 g) (v : ℂ) :
        fderiv ℝ (fderiv ℝ (fun w ↦ (g w : ℂ))) z v v = ((fderiv ℝ (fderiv ℝ g) z v v : ℝ) : ℂ) :=
      fderiv2_clm_comp_apply Complex.ofRealCLM hg.contDiffAt v
    simp only [realLaplacianC, hfd2, hof _ hre_cd, hof _ him_cd, Function.comp_def,
      Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hint (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
      Integrable (fun z ↦ (Real.log ‖z - a‖ : ℂ) * realLaplacianC (fun w ↦ (f w : ℂ)) z) volume :=
    integrable_log_norm_sub_mul_compact a
      (continuous_realLaplacianC (Complex.ofRealCLM.contDiff.comp hf))
      (hasCompactSupport_realLaplacianC (hfs.comp_left Complex.ofReal_zero))
  rw [ddbarPairingC, show (fun z ↦ (Real.log ‖z - a‖ : ℂ) * realLaplacianC η z) =
    fun z ↦ (Real.log ‖z - a‖ : ℂ) * realLaplacianC (fun w ↦ ((η w).re : ℂ)) z +
      ((Real.log ‖z - a‖ : ℂ) * realLaplacianC (fun w ↦ ((η w).im : ℂ)) z) * I from
    funext fun z ↦ by rw [hlap z]; ring,
    integral_add (hint _ hre_cd hre_s) ((hint _ him_cd him_s).mul_const I), integral_mul_const,
    mul_add, ← mul_assoc]
  change ddbarPairingC (fun z ↦ Real.log ‖z - a‖) (fun w ↦ ((η w).re : ℂ)) +
    ddbarPairingC (fun z ↦ Real.log ‖z - a‖) (fun w ↦ ((η w).im : ℂ)) * I = η a
  rw [hreal _ hre_cd hre_s, hreal _ him_cd him_s, Complex.re_add_im]

private lemma lap_eq_zero_of_pair_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (L : (E → ℂ) → E → ℂ)
    (hLc : ∀ {u}, ContDiff ℝ 2 u → Continuous (L u))
    (hLs : ∀ {u}, HasCompactSupport u → HasCompactSupport (L u))
    (hibp : ∀ {u η}, ContDiff ℝ 2 u → ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z : E, u z * L η z ∂volume = ∫ z : E, L u z * η z ∂volume)
    {g₁ g₂ : E → ℝ} (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume)
    (hcd : ContDiff ℝ 2 (fun z ↦ g₁ z - g₂ z))
    (hpair : ∀ η : E → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ z : E, (g₁ z : ℂ) * L η z ∂volume =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ z : E, (g₂ z : ℂ) * L η z ∂volume) :
    ∀ z : E, L (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) z = 0 := by
  have hhC : ContDiff ℝ 2 (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd
  have hae : L (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hLc hhC).locallyIntegrable
      fun ϕ hϕ hϕs ↦ ?_
    let η : E → ℂ := fun z ↦ (ϕ z : ℂ)
    have hη_cd : ContDiff ℝ 2 η := (Complex.ofRealCLM.contDiff.comp hϕ).of_le (by simp)
    have hη_s : HasCompactSupport η := hϕs.comp_left Complex.ofReal_zero
    have hcomm : ∫ z, ϕ z • L (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) z ∂volume =
        ∫ z, ((g₁ z - g₂ z : ℝ) : ℂ) * L η z ∂volume := by
      rw [hibp hhC hη_cd hη_s]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [η, Complex.real_smul, mul_comm])
    rw [hcomm, show (fun z ↦ ((g₁ z - g₂ z : ℝ) : ℂ) * L η z) =
      fun z ↦ (g₁ z : ℂ) * L η z - (g₂ z : ℂ) * L η z from funext fun _ ↦ by simp [sub_mul],
      integral_sub (by simpa only [Complex.real_smul] using
          hg₁.integrable_smul_right_of_hasCompactSupport (hLc hη_cd) (hLs hη_s))
        (by simpa only [Complex.real_smul] using
          hg₂.integrable_smul_right_of_hasCompactSupport (hLc hη_cd) (hLs hη_s)),
      mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)))
        (hpair η hη_cd hη_s), sub_self]
  exact congrFun (((hLc hhC).ae_eq_iff_eq volume continuous_const).1 hae)

private lemma eq_const_of_realLaplacianC_eq_zero {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z : ℂ, realLaplacianC (fun w ↦ (u w : ℂ)) z = 0)
    {U : Set ℂ} {z₀ : ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (hz₀ : z₀ ∈ U)
    (hext : (∀ z ∈ U, u z ≤ u z₀) ∨ (∀ z ∈ U, u z₀ ≤ u z)) : ∀ z ∈ U, u z = u z₀ := by
  obtain ⟨F, hFan, hFre⟩ := (show HarmonicOnNhd u univ from fun z _ ↦ ⟨hu.contDiffAt,
    Eventually.of_forall fun z ↦ Complex.ofReal_eq_zero.1 ((laplacian_eq_realLaplacianC_real
      hu.contDiffAt).trans (hlap z))⟩).exists_analyticOnNhd_univ_re_eq
  have hFdiff : Differentiable ℂ F := fun z ↦ (hFan z trivial).differentiableAt
  have hmax_re (G : ℂ → ℂ) (hG : Differentiable ℂ G) (hmax : ∀ w ∈ U, (G w).re ≤ (G z₀).re)
      {z : ℂ} (hz : z ∈ U) : (G z).re = (G z₀).re := Real.exp_injective <| by
    simpa only [Function.comp_apply, Function.const_apply, Complex.norm_exp] using
      Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hUc.isPreconnected hUo
        (Complex.differentiable_exp.comp hG).differentiableOn hz₀ (fun w hw ↦ by
          simp only [Function.comp_apply, Complex.norm_exp]; exact Real.exp_le_exp.2 (hmax w hw))
        hz
  have hre (w : ℂ) : (F w).re = u w := congrFun hFre w
  rcases hext with hmax | hmin <;> intro z hz
  · simpa [hre] using hmax_re F hFdiff (fun w hw ↦ by simpa [hre] using hmax w hw) hz
  · simpa [hre] using hmax_re (-F) hFdiff.neg (fun w hw ↦ by
      simpa [hre] using neg_le_neg (hmin w hw)) hz

/-- **Poincaré–Lelong curvature-current identity and Green-current inversion**:
(a) For any `f : ℂ → ℂ` analytic and not identically zero on `closedBall z₀ R` (`0 < r < R`) and
any `η ∈ C_c²(ℂ, ℂ)` with `tsupport η ⊆ ball z₀ r`,
`⟨(i / π) ∂∂̄ log ‖f‖, η⟩ = ∑_{ρ ∈ supp(Z_f)} m_ρ η(ρ)`.
(b) For any effective / `ℝ`-divisor `D = ∑_α c_α [a_α]` on `ℂ` and `ψ ∈ C²(ℂ, ℝ)`, the logarithmic
Green potential `g_D(z) = ψ(z) - ∑_α c_α log ‖z - a_α‖²` satisfies
`⟨(i / 2π) ∂∂̄ g_D, η⟩ + ∑_α c_α η(a_α) = ⟨(i / 2π) ∂∂̄ ψ, η⟩`.
(c) Multivariate Green-equation harmonicity on `ℂⁿ`: if `g₁, g₂` are locally integrable on `ℂⁿ` with
`g₁ - g₂ ∈ C²` and equal Euclidean-trace pairings `ddbarPairingCn g₁ η = ddbarPairingCn g₂ η` for
all `η ∈ C_c²`, then `Δ_{ℂⁿ}(g₁ - g₂) = 0` everywhere.
(d) 1D Green-current inversion uniqueness on `ℂ`: if `g₁, g₂ : ℂ → ℝ` are locally integrable with
`g₁ - g₂ ∈ C²` and `ddbarPairingC g₁ η = ddbarPairingC g₂ η` for all `η ∈ C_c²`, then
`Δ (g₁ - g₂) = 0` everywhere, and hence by the harmonic strong maximum principle (`HarmonicOnNhd`),
`g₁ - g₂` is constant on any connected open `U ⊆ ℂ` where it attains a maximum or minimum. -/
theorem poincareLelong_green_inversion :
    (∀ (f : ℂ → ℂ) (z₀ : ℂ) (r R : ℝ), 0 < r → r < R →
      AnalyticOnNhd ℂ f (Metric.closedBall z₀ R) → (∃ u ∈ Metric.closedBall z₀ R, f u ≠ 0) →
      ∀ (η : ℂ → ℂ), ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Metric.ball z₀ r →
      let D := MeromorphicOn.divisor f (Metric.closedBall z₀ r)
      ddbarPairingC (fun z ↦ Real.log ‖f z‖) η =
        ∑ ρ ∈ (D.finiteSupport (isCompact_closedBall z₀ r)).toFinset, (D ρ : ℂ) * η ρ) ∧
    (∀ {k : ℕ} (c : Fin k → ℝ) (a : Fin k → ℂ) (ψ : ℂ → ℝ), ContDiff ℝ 2 ψ →
      ∀ (η : ℂ → ℂ), ContDiff ℝ 2 η → HasCompactSupport η →
      (2 : ℂ)⁻¹ * ddbarPairingC (fun z ↦ ψ z - ∑ α : Fin k, c α * Real.log (‖z - a α‖ ^ 2)) η +
        ∑ α : Fin k, (c α : ℂ) * η (a α) = (2 : ℂ)⁻¹ * ddbarPairingC ψ η) ∧
    (∀ {n : ℕ} (g₁ g₂ : (Fin n → ℂ) → ℝ),
      LocallyIntegrable g₁ volume → LocallyIntegrable g₂ volume →
      ContDiff ℝ 2 (fun z ↦ g₁ z - g₂ z) →
      (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
        ddbarPairingCn g₁ η = ddbarPairingCn g₂ η) →
      ∀ z : Fin n → ℂ, realLaplacianCn (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) z = 0) ∧
    (∀ (g₁ g₂ : ℂ → ℝ), LocallyIntegrable g₁ volume → LocallyIntegrable g₂ volume →
      ContDiff ℝ 2 (fun z ↦ g₁ z - g₂ z) →
      (∀ η : ℂ → ℂ, ContDiff ℝ 2 η → HasCompactSupport η →
        ddbarPairingC g₁ η = ddbarPairingC g₂ η) →
      (∀ z : ℂ, realLaplacianC (fun w ↦ ((g₁ w - g₂ w : ℝ) : ℂ)) z = 0) ∧
      (∀ (U : Set ℂ) (z₀ : ℂ), IsOpen U → IsConnected U → z₀ ∈ U →
        ((∀ z ∈ U, g₁ z - g₂ z ≤ g₁ z₀ - g₂ z₀) ∨ (∀ z ∈ U, g₁ z₀ - g₂ z₀ ≤ g₁ z - g₂ z)) →
        ∀ z ∈ U, g₁ z - g₂ z = g₁ z₀ - g₂ z₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f z₀ r R hr hrR hf hfne η hη hsupp hts D
    obtain ⟨G, hG_an, hG_ne0, hfact⟩ := hf.exists_eq_finprod_zpow_mul (hr.trans hrR) hrR.le hfne
    let S : Finset ℂ := (D.finiteSupport (isCompact_closedBall z₀ r)).toFinset
    obtain ⟨r₁, hr₁, hr₁r, hts₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r ∧ tsupport η ⊆ ball z₀ r₁ := by
      rcases (tsupport η).eq_empty_or_nonempty with hemp | hne
      · exact ⟨r / 2, half_pos hr, half_lt_self hr, hemp ▸ empty_subset _⟩
      · obtain ⟨w, hw, hmax⟩ := hsupp.isCompact.exists_isMaxOn hne
          (continuous_id.dist continuous_const).continuousOn
        have hlt : dist w z₀ < r := mem_ball.1 (hts hw)
        exact ⟨(dist w z₀ + r) / 2, by linarith [dist_nonneg (x := w) (y := z₀)], by linarith,
          fun z hz ↦ mem_ball.2 (by linarith [show dist z z₀ ≤ dist w z₀ by simpa using hmax hz])⟩
    let χ : ContDiffBump z₀ := ⟨r₁, (r₁ + r) / 2, hr₁, by linarith⟩
    let uG : ℂ → ℝ := fun z ↦ χ z * Real.log ‖G z‖
    have hharm (z : ℂ) (hz : z ∈ ball z₀ r) : HarmonicAt (fun w ↦ Real.log ‖G w‖) z :=
      (hG_an z (closedBall_subset_closedBall hrR.le
        (ball_subset_closedBall hz))).harmonicAt_log_norm (hG_ne0 z (ball_subset_closedBall hz))
    have huG_cd : ContDiff ℝ 2 uG := contDiff_iff_contDiffAt.2 fun z ↦ by
      by_cases hz : z ∈ ball z₀ r
      · exact χ.contDiff.contDiffAt.mul (hharm z hz).1
      · have hnot : z ∉ tsupport χ := fun hm ↦ hz (mem_ball.2 ((mem_closedBall.1
          (χ.tsupport_eq ▸ hm)).trans_lt (by dsimp only [χ]; linarith)))
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.1 hnot).mono fun _ hw ↦ by simp [uG, hw])
    have hpair_uG : ddbarPairingC uG η = 0 := by
      rw [ddbarPairingC, integral_mul_realLaplacianC_eq
        (show ContDiff ℝ 2 (fun w ↦ (uG w : ℂ)) from Complex.ofRealCLM.contDiff.comp huG_cd)
        hη hsupp, integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_), mul_zero]
      dsimp only [Pi.zero_apply]
      by_cases hz : z ∈ tsupport η
      · have hev : (fun w ↦ (uG w : ℂ)) =ᶠ[𝓝 z] fun w ↦ (Real.log ‖G w‖ : ℂ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (hts₁ hz)) fun _ hw ↦ by
            simp [uG, χ.one_of_mem_closedBall (ball_subset_closedBall hw)]
        rw [realLaplacianC, hev.fderiv.fderiv_eq]
        change realLaplacianC (fun w ↦ (Real.log ‖G w‖ : ℂ)) z * η z = 0
        rw [← laplacian_eq_realLaplacianC_real (hharm z (hts hz)).1,
          (hharm z (hts hz)).2.eq_of_nhds, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hae : (fun z : ℂ ↦ (Real.log ‖f z‖ : ℂ) * realLaplacianC η z) =ᵐ[volume]
        fun z : ℂ ↦ (∑ ρ ∈ S, ((D ρ : ℝ) : ℂ) * ((Real.log ‖z - ρ‖ : ℂ) * realLaplacianC η z)) +
          (uG z : ℂ) * realLaplacianC η z := by
      filter_upwards [compl_mem_ae_iff.2 (S.finite_toSet.measure_zero volume)] with z hzS
      by_cases hz : z ∈ tsupport η
      · have hzb := hts hz
        have hfz : f z = (∏ ρ ∈ S, (z - ρ) ^ D ρ) * G z := by
          have h1 : f z = (∏ᶠ ρ : ℂ, (fun x : ℂ ↦ x - ρ) ^ D ρ) z * G z :=
            hfact z (closedBall_subset_closedBall hrR.le (ball_subset_closedBall hzb))
          rw [h1, finprod_eq_prod_of_mulSupport_subset _ fun ρ hρ ↦
            (D.finiteSupport (isCompact_closedBall z₀ r)).mem_toFinset.2
              (Function.mem_support.2 fun h0 ↦ hρ (by simp [h0])), Finset.prod_apply]; rfl
        have hne (ρ : ℂ) (hρ : ρ ∈ S) : ‖(z - ρ) ^ D ρ‖ ≠ 0 := by
          rw [norm_zpow]
          exact zpow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hzS (h ▸ hρ)))
        have hlog : Real.log ‖f z‖ = (∑ ρ ∈ S, (D ρ : ℝ) * Real.log ‖z - ρ‖) + uG z := by
          rw [hfz, norm_mul, norm_prod, Real.log_mul (Finset.prod_ne_zero_iff.2 hne)
            (norm_ne_zero_iff.2 (hG_ne0 z (ball_subset_closedBall hzb))), Real.log_prod hne]
          simp only [uG, χ.one_of_mem_closedBall (ball_subset_closedBall (hts₁ hz)), one_mul,
            norm_zpow, Real.log_zpow]
        rw [hlog, Complex.ofReal_add, Complex.ofReal_sum, add_mul, sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; ring
      · rw [realLaplacianC, fderiv2_eq_zero_of_notMem_tsupport hz]; simp
    have hint_ρ (ρ : ℂ) :
        Integrable (fun z ↦ ((D ρ : ℝ) : ℂ) * ((Real.log ‖z - ρ‖ : ℂ) * realLaplacianC η z))
          volume :=
      (integrable_log_norm_sub_mul_compact ρ (continuous_realLaplacianC hη)
        (hasCompactSupport_realLaplacianC hsupp)).const_mul _
    have hint_uG : Integrable (fun z ↦ (uG z : ℂ) * realLaplacianC η z) volume :=
      ((Complex.continuous_ofReal.comp huG_cd.continuous).mul
        (continuous_realLaplacianC hη)).integrable_of_hasCompactSupport
          (hasCompactSupport_realLaplacianC hsupp).mul_left
    rw [ddbarPairingC, integral_congr_ae hae,
      integral_add (integrable_finsetSum S fun ρ _ ↦ hint_ρ ρ) hint_uG,
      integral_finsetSum S fun ρ _ ↦ hint_ρ ρ, mul_add, Finset.mul_sum]
    have hterm (ρ : ℂ) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ z : ℂ, ((D ρ : ℝ) : ℂ) * ((Real.log ‖z - ρ‖ : ℂ) * realLaplacianC η z) ∂volume =
        (D ρ : ℂ) * η ρ := by
      rw [integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc]
      simpa only [ddbarPairingC, Complex.ofReal_intCast] using
        congrArg (fun w ↦ (D ρ : ℂ) * w) (poincareLelong_log_norm_sub ρ hη hsupp)
    simp_rw [hterm]
    exact (congrArg _ hpair_uG).trans (add_zero _)
  · intro k c a ψ hψ η hη hsupp
    have hrew : (fun z : ℂ ↦ (∑ α : Fin k, (c α : ℂ) * (Real.log (‖z - a α‖ ^ 2) : ℂ)) *
        realLaplacianC η z) = fun z ↦ ∑ α : Fin k, (2 * (c α : ℂ)) *
          ((Real.log ‖z - a α‖ : ℂ) * realLaplacianC η z) := funext fun z ↦ by
      rw [sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Real.log_pow]; push_cast; ring
    have hint_α (α : Fin k) :
        Integrable (fun z ↦ (2 * (c α : ℂ)) * ((Real.log ‖z - a α‖ : ℂ) * realLaplacianC η z))
          volume :=
      (integrable_log_norm_sub_mul_compact (a α) (continuous_realLaplacianC hη)
        (hasCompactSupport_realLaplacianC hsupp)).const_mul _
    have hint_ψ : Integrable (fun z ↦ (ψ z : ℂ) * realLaplacianC η z) volume :=
      ((Complex.continuous_ofReal.comp hψ.continuous).mul
        (continuous_realLaplacianC hη)).integrable_of_hasCompactSupport
          (hasCompactSupport_realLaplacianC hsupp).mul_left
    have hsplit : ddbarPairingC (fun z ↦ ψ z - ∑ α : Fin k, c α * Real.log (‖z - a α‖ ^ 2)) η =
        ddbarPairingC ψ η - ∑ α : Fin k, (2 * (c α : ℂ)) *
          ddbarPairingC (fun z ↦ Real.log ‖z - a α‖) η := by
      rw [ddbarPairingC, show (fun z : ℂ ↦ ((ψ z - ∑ α : Fin k, c α * Real.log (‖z - a α‖ ^ 2) :
        ℝ) : ℂ) * realLaplacianC η z) = fun z ↦ (ψ z : ℂ) * realLaplacianC η z -
          (∑ α : Fin k, (c α : ℂ) * (Real.log (‖z - a α‖ ^ 2) : ℂ)) * realLaplacianC η z from
        funext fun _ ↦ by push_cast; ring,
        integral_sub hint_ψ (hrew ▸ integrable_finsetSum _ fun α _ ↦ hint_α α), mul_sub]
      congr 1; rw [hrew, integral_finsetSum _ fun α _ ↦ hint_α α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [integral_const_mul, ddbarPairingC]; ring
    rw [hsplit, mul_sub, Finset.mul_sum, show ∑ α : Fin k, (2 : ℂ)⁻¹ * ((2 * (c α : ℂ)) *
        ddbarPairingC (fun z ↦ Real.log ‖z - a α‖) η) = ∑ α : Fin k, (c α : ℂ) * η (a α) from
      Finset.sum_congr rfl fun α _ ↦ by rw [poincareLelong_log_norm_sub (a α) hη hsupp]; ring,
      sub_add_cancel]
  · intro n g₁ g₂ hg₁ hg₂ hcd hpair
    exact lap_eq_zero_of_pair_eq realLaplacianCn continuous_realLaplacianCn
      hasCompactSupport_realLaplacianCn integral_mul_realLaplacianCn_eq hg₁ hg₂ hcd hpair
  · intro g₁ g₂ hg₁ hg₂ hcd hpair
    have hlap := lap_eq_zero_of_pair_eq realLaplacianC continuous_realLaplacianC
      hasCompactSupport_realLaplacianC integral_mul_realLaplacianC_eq hg₁ hg₂ hcd hpair
    exact ⟨hlap, fun U z₀ hUo hUc hz₀ hext ↦
      eq_const_of_realLaplacianC_eq_zero hcd hlap hUo hUc hz₀ hext⟩
end PoincareLelongGreen

/-! ### 2. Demailly Regularization and Hörmander–Demailly `L²` Nadel Vanishing -/
section NadelVanishing
/-- Data-only Hilbert complex step `H₀ --T--> H₁ --S--> H₂` with formal adjoint `T*` of `T`. -/
structure HilbertComplexStep (H₀ H₁ H₂ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] where
  /-- Domain submodule `dom(T) ⊆ H₀` of the differential `T`. -/
  domT : Submodule ℂ H₀
  /-- Complex-linear differential operator `T : dom(T) → H₁`. -/
  opT : domT →ₗ[ℂ] H₁
  /-- Domain submodule `dom(T*) ⊆ H₁` of the formal adjoint `T*`. -/
  domTAdj : Submodule ℂ H₁
  /-- Complex-linear formal adjoint operator `T* : dom(T*) → H₀`. -/
  opTAdj : domTAdj →ₗ[ℂ] H₀
  /-- Domain submodule `dom(S) ⊆ H₁` of the next differential `S`. -/
  domS : Submodule ℂ H₁
  /-- Complex-linear differential operator `S : dom(S) → H₂`. -/
  opS : domS →ₗ[ℂ] H₂

/-- The submodule of `S`-closed `L²` cocycles `ker S ⊆ H₁` of a Hilbert complex step. -/
@[expose] def l2CocycleSubmodule {H₀ H₁ H₂ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (C : HilbertComplexStep H₀ H₁ H₂) :
    Submodule ℂ H₁ := (LinearMap.ker C.opS).map C.domS.subtype

/-- The submodule of `L²` coboundaries `im T ∩ ker S ⊆ H₁` of a Hilbert complex step. -/
@[expose] def l2CoboundarySubmodule {H₀ H₁ H₂ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (C : HilbertComplexStep H₀ H₁ H₂) :
    Submodule ℂ H₁ := LinearMap.range C.opT ⊓ l2CocycleSubmodule C

/-- The `L²` Dolbeault cohomology quotient `ker S / (im T ∩ ker S)` of a Hilbert complex step. -/
@[expose] def L2DolbeaultCohomology {H₀ H₁ H₂ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (C : HilbertComplexStep H₀ H₁ H₂) : Type _ :=
  (l2CocycleSubmodule C) ⧸ (l2CoboundarySubmodule C).comap (l2CocycleSubmodule C).subtype

private lemma norm_sum_mul_sq_le_nadel {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ j : ι, a j * b j‖ ^ 2 ≤ (∑ j : ι, ‖a j‖ ^ 2) * (∑ j : ι, ‖b j‖ ^ 2) := by
  have h1 : ‖∑ j : ι, a j * b j‖ ≤ ∑ j : ι, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : ι ↦ ‖a j‖) (fun j : ι ↦ ‖b j‖)
  simpa only [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
    pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2

private lemma contDiffAt_sum_norm_sq {N : ℕ} (y : Fin N → ℂ) :
    ContDiffAt ℝ 2 (fun w : Fin N → ℂ ↦ ∑ r : Fin N, ‖w r‖ ^ 2) y := by
  rw [show (fun w : Fin N → ℂ ↦ ∑ r : Fin N, ‖w r‖ ^ 2) =
    fun w ↦ ∑ r : Fin N, ((w r).re ^ 2 + (w r).im ^ 2) from
    funext fun w ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  exact ContDiffAt.sum fun r _ ↦
    ((Complex.reCLM.contDiff.contDiffAt.comp y
      (contDiff_apply ℝ (fun _ ↦ ℂ) r).contDiffAt).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp y
        (contDiff_apply ℝ (fun _ ↦ ℂ) r).contDiffAt).pow 2)

private lemma fubiniStudy_re_leviForm_nonneg {N : ℕ} (y u : Fin N → ℂ)
    (hy : 0 < ∑ r : Fin N, ‖y r‖ ^ 2) :
    0 ≤ (TauCeti.leviForm (fun w : Fin N → ℂ ↦ Real.log (∑ r : Fin N, ‖w r‖ ^ 2)) y u u).re := by
  let S : (Fin N → ℂ) → ℝ := fun w ↦ ∑ r : Fin N, ‖w r‖ ^ 2
  let g : ℂ → Fin N → ℂ := fun t ↦ y + t • u
  have hg_cd : ContDiffAt ℂ 2 g 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hg_fd : fderiv ℂ g 0 1 = u := by
    have hfd : HasFDerivAt g ((ContinuousLinearMap.id ℂ ℂ).smulRight u) 0 :=
      ((hasFDerivAt_const y (0 : ℂ)).add
        ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const u)).congr_fderiv (by ext t; simp)
    rw [hfd.fderiv]; simp
  have hlogS_cd : ContDiffAt ℝ 2 (Real.log ∘ S) (g 0) := by
    rw [show g 0 = y by simp [g]]
    exact (Real.contDiffAt_log.2 hy.ne').comp y (contDiffAt_sum_norm_sq y)
  have hpull : TauCeti.leviForm (Real.log ∘ S) y u u =
      TauCeti.leviForm ((Real.log ∘ S) ∘ g) 0 1 1 := by
    rw [TauCeti.leviForm_comp_apply hlogS_cd hg_cd, show g 0 = y by simp [g], hg_fd]
  let A : ℝ := ∑ r : Fin N, ‖y r‖ ^ 2; let B : ℂ := ∑ r : Fin N, conj (y r) * u r
  let C : ℝ := ∑ r : Fin N, ‖u r‖ ^ 2
  let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ B 1))
  let q : ℂ → ℝ := fun t ↦ A + L t + C * ‖t‖ ^ 2
  have hq_eq : (S ∘ g) = q := funext fun t ↦ by
    have hterm (r : Fin N) : ‖y r + t * u r‖ ^ 2 =
        ‖y r‖ ^ 2 + 2 * (conj (y r) * u r * t).re + ‖u r‖ ^ 2 * ‖t‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    simp only [Function.comp_apply, S, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm,
      Finset.sum_add_distrib, ← Finset.mul_sum, q, L, A, B, C, Finset.sum_mul, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
      Complex.reCLM_apply, Complex.re_sum]
  have hnorm_cd : ContDiffAt ℝ 2 (fun t : ℂ ↦ ‖t‖ ^ 2) 0 := by
    rw [show (fun t : ℂ ↦ ‖t‖ ^ 2) = fun t ↦ t.re ^ 2 + t.im ^ 2 from funext fun t ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hq_cd : ContDiffAt ℝ 2 q 0 := (contDiffAt_const.add L.contDiff.contDiffAt).add
    (contDiffAt_const.mul hnorm_cd)
  have hq_fd0 : HasFDerivAt q L 0 := by
    have hsq0 : HasFDerivAt (fun t : ℂ ↦ C * ‖t‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 :=
      ((((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).pow 2).add
        ((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).pow 2)).const_mul C
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp only [Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)).congr_fderiv (by ext v; simp)
    exact ((((hasFDerivAt_const A (0 : ℂ)).add (L.hasFDerivAt (x := (0 : ℂ)))).add hsq0
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [q])).congr_fderiv
        (by ext v; simp)
  have hq0 : q 0 = A := by simp [q]
  have hlevi_q : (TauCeti.leviForm q 0 1 1).re = C := by
    have hlin : TauCeti.leviForm (fun t : ℂ ↦ A + L t) 0 = 0 := by
      rw [show (fun t : ℂ ↦ A + L t) = fun t : ℂ ↦ ((A : ℂ) + 2 * B * t).re from
        funext fun t ↦ by simp [L, mul_assoc]]
      exact TauCeti.leviForm_re_eq_zero (g := fun t : ℂ ↦ (A : ℂ) + 2 * B * t)
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    rw [show q = (fun t : ℂ ↦ A + L t) + (C • fun t : ℂ ↦ ‖t‖ ^ 2) from funext fun t ↦ by simp [q],
      TauCeti.leviForm_add (contDiffAt_const.add L.contDiff.contDiffAt)
        (show ContDiffAt ℝ 2 (C • fun t : ℂ ↦ ‖t‖ ^ 2) 0 from hnorm_cd.const_smul C),
      TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq, hlin]; simp
  have hext_q : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ q 0) 1 = 2 * B := by
    rw [hq_fd0.fderiv]; apply Complex.ext <;> simp [L, StrongDual.extendRCLike_apply]
  have hlog_d2 : iteratedDeriv 2 Real.log (q 0) = -(A ^ 2)⁻¹ := by
    have h1 : deriv Real.log =ᶠ[𝓝 A] fun t ↦ t⁻¹ :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hy.ne') fun t _ ↦ Real.deriv_log t
    rw [hq0, iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, (hasDerivAt_inv hy.ne').deriv]
  have hre := congrArg Complex.re (TauCeti.leviForm_scalar_comp_apply (f := q) (φ := Real.log)
    (Real.contDiffAt_log.2 (hq0 ▸ hy.ne')) hq_cd 1 1)
  rw [hq0, Real.deriv_log, ← hq0, hlog_d2, hext_q,
    show conj (2 * B) * (2 * B) = ((4 * ‖B‖ ^ 2 : ℝ) : ℂ) by
      rw [map_mul, map_ofNat, show (2 : ℂ) * conj B * (2 * B) = 4 * (B * conj B) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring] at hre
  have hsimpl : (TauCeti.leviForm (Real.log ∘ q) 0 1 1).re = A⁻¹ * C - (A ^ 2)⁻¹ * ‖B‖ ^ 2 := by
    rw [hre, hq0, show ((4 : ℂ)⁻¹ * ((4 * ‖B‖ ^ 2 : ℝ) : ℂ)) = ((‖B‖ ^ 2 : ℝ) : ℂ) by
      push_cast; field_simp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hlevi_q]; ring
  rw [show (fun w : Fin N → ℂ ↦ Real.log (∑ r : Fin N, ‖w r‖ ^ 2)) = Real.log ∘ S from rfl,
    hpull, show (Real.log ∘ S) ∘ g = Real.log ∘ q from by rw [Function.comp_assoc, hq_eq], hsimpl]
  have hcs := norm_sum_mul_sq_le_nadel (fun r : Fin N ↦ conj (y r)) u
  simp only [RCLike.norm_conj] at hcs
  rw [sub_nonneg, show A⁻¹ * C = (A ^ 2)⁻¹ * (A * C) by field_simp [hy.ne']]
  exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 (sq_nonneg A))

/-- **Strict-curvature Demailly regularization of analytic singularities**:
for `φ(z) = c log (∑_j ‖f_j(z)‖²) + ψ(z)` with `f_j` analytic on open `U ⊆ ℂⁿ`, `c ≥ 0`,
and `ψ ∈ C²(U, ℝ)` having Levi form `≥ ε ∑_r ‖v_r‖²`, the smooth approximants
`φ_k(z) = c log (∑_j ‖f_j(z)‖² + (k + 1)⁻²) + ψ(z)` are `C²`, antitone in `k`, converge
monotonically in exponential weight `⨆ k, e^{-φ_k} = e^{-φ}`, and preserve the uniform strict
Levi lower bound `ε ∑_r ‖v_r‖² ≤ Re(L_{φ_k}(z)(v, v))` on `U`. -/
theorem analyticSingularity_strictCurvature_regularization {n m : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : Fin m → (Fin n → ℂ) → ℂ} (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    {c ε : ℝ} (hc : 0 ≤ c) {ψ : (Fin n → ℂ) → ℝ} (hψ : ContDiffOn ℝ 2 ψ U)
    (hcurv : ∀ z ∈ U, ∀ v : Fin n → ℂ,
      ε * (∑ r : Fin n, ‖v r‖ ^ 2) ≤ (TauCeti.leviForm ψ z v v).re) :
    let φReg : ℕ → (Fin n → ℂ) → ℝ := fun k z ↦
      c * Real.log ((∑ j : Fin m, ‖f j z‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹) + ψ z
    let φSing : (Fin n → ℂ) → EReal := fun z ↦
      (c : EReal) * (ENNReal.log (ENNReal.ofReal (∑ j : Fin m, ‖f j z‖ ^ 2)) : EReal) +
        (ψ z : EReal)
    (∀ k : ℕ, ContDiffOn ℝ 2 (φReg k) U) ∧
    (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ z : Fin n → ℂ, φReg k₂ z ≤ φReg k₁ z) ∧
    (∀ z : Fin n → ℂ, (⨆ k : ℕ, ENNReal.ofReal (Real.exp (-φReg k z))) = erealExpNeg (φSing z)) ∧
    (∀ (k : ℕ) (z : Fin n → ℂ), z ∈ U → ∀ v : Fin n → ℂ,
      ε * (∑ r : Fin n, ‖v r‖ ^ 2) ≤ (TauCeti.leviForm (φReg k) z v v).re) := by
  intro φReg φSing
  have hpos (k : ℕ) (z : Fin n → ℂ) : 0 < (∑ j : Fin m, ‖f j z‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  refine ⟨fun k z hz ↦ ?_, fun k₁ k₂ hle z ↦ by dsimp only [φReg]; gcongr, fun z ↦ ?_,
    fun k z hz v ↦ ?_⟩
  · have hcd_sum : ContDiffAt ℝ 2 (fun w ↦ (∑ j : Fin m, ‖f j w‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹) z := by
      refine (ContDiffAt.sum fun j _ ↦ ?_).add contDiffAt_const
      have hj : ContDiffAt ℝ 2 (f j) z := ((hf j z hz).contDiffAt (n := 2)).restrict_scalars ℝ
      rw [show (fun w ↦ ‖f j w‖ ^ 2) = fun w ↦ (f j w).re ^ 2 + (f j w).im ^ 2 from
        funext fun w ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z hj).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z hj).pow 2)
    have hlog := ContDiffAt.comp (g := Real.log) z (Real.contDiffAt_log.2 (hpos k z).ne') hcd_sum
    exact ((contDiffAt_const.mul hlog).add (hψ.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  · set S : ℝ := ∑ j : Fin m, ‖f j z‖ ^ 2
    have hlim_arg : Tendsto (fun k : ℕ ↦ S + ((k + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 S) := by
      simpa using (tendsto_const_nhds (x := S)).add (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    have hmono : Monotone (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-φReg k z))) := fun _ _ hle ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by dsimp only [φReg]; gcongr)))
    by_cases hSpos : 0 < S
    · rw [show φSing z = ((c * Real.log S + ψ z : ℝ) : EReal) by
        simp only [φSing, S, ENNReal.log_ofReal_of_pos hSpos, ← EReal.coe_mul, ← EReal.coe_add],
        erealExpNeg_coe]
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
        ((ENNReal.continuous_ofReal.tendsto _).comp (Real.continuous_exp.continuousAt.tendsto.comp
          (((tendsto_const_nhds.mul ((Real.continuousAt_log hSpos.ne').tendsto.comp hlim_arg)).add
            tendsto_const_nhds).neg)))
    · have hS0' : S = 0 := le_antisymm (not_lt.1 hSpos) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      by_cases hc0 : c = 0
      · simp [φSing, φReg, hc0]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        rw [show φSing z = ⊥ by
          simp only [φSing, S, hS0', ENNReal.ofReal_zero, ENNReal.log_zero]
          rw [EReal.coe_mul_bot_of_pos hcpos, EReal.bot_add (ψ z : EReal)], erealExpNeg_bot]
        refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp ((Real.log ((B : ℝ) + 1) + ψ z) / (2 * c)))
        refine le_iSup_of_le k ?_
        rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 ((Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) (hk.le.trans (by linarith : (k : ℝ) ≤ (k : ℝ) + 1))))
        have h2 : φReg k z = -2 * c * Real.log (k + 1 : ℝ) + ψ z := by
          simp only [φReg, S, hS0', zero_add, Real.log_inv, Real.log_pow]; push_cast; ring
        calc (B : ℝ) ≤ (B : ℝ) + 1 := by linarith
          _ = Real.exp (Real.log ((B : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (-φReg k z) := Real.exp_le_exp.2 (by linarith)
  · let F : (Fin n → ℂ) → (Fin (m + 1) → ℂ) :=
      fun w ↦ Fin.snoc (fun j ↦ f j w) (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)
    let G : (Fin (m + 1) → ℂ) → ℝ := fun y ↦ Real.log (∑ r : Fin (m + 1), ‖y r‖ ^ 2)
    have hsumF (w : Fin n → ℂ) : (∑ r : Fin (m + 1), ‖F w r‖ ^ 2) =
        (∑ j : Fin m, ‖f j w‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹ := by
      simp only [F, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹), inv_pow]
    have hF_cd : ContDiffAt ℂ 2 F z := contDiffAt_pi.2 fun r ↦
      Fin.lastCases (by simpa [F] using contDiffAt_const)
        (fun j ↦ by simpa [F] using (hf j z hz).contDiffAt (n := 2)) r
    have hFy_pos : 0 < ∑ r : Fin (m + 1), ‖F z r‖ ^ 2 := (hsumF z).symm ▸ hpos k z
    have hG_cd : ContDiffAt ℝ 2 G (F z) :=
      ContDiffAt.comp (g := Real.log) (F z) (Real.contDiffAt_log.2 hFy_pos.ne')
        (contDiffAt_sum_norm_sq (F z))
    rw [show φReg k = (c • (G ∘ F)) + ψ from funext fun w ↦ by
        simp [φReg, G, hsumF w, Pi.add_apply, Pi.smul_apply, smul_eq_mul],
      TauCeti.leviForm_add (show ContDiffAt ℝ 2 (c • (G ∘ F)) z from
          (hG_cd.comp z (hF_cd.restrict_scalars ℝ)).const_smul c)
        (hψ.contDiffAt (hU.mem_nhds hz)), TauCeti.leviForm_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      TauCeti.leviForm_comp_apply hG_cd hF_cd]
    nlinarith [fubiniStudy_re_leviForm_nonneg (F z) (fderiv ℂ F z v) hFy_pos, hcurv z hz v]

/-- **Hörmander–Demailly `L²` solvability and vanishing for a strictly coercive Hilbert complex
step**: if `ker S` is closed, `(ker S)ᗮ ⊆ ker T*`, `T = (T*)*` via weak pairing, and
`ε ‖v‖² ≤ ‖T* v‖² + ‖S v‖²` (`ε > 0`) on `dom(T*) ∩ dom(S)`, then every `f ∈ ker S` admits
`u ∈ dom(T)` with `T u = f` and `‖u‖² ≤ ε⁻¹ ‖f‖²`, and `L2DolbeaultCohomology C` vanishes. -/
theorem hormanderDemailly_l2_solvability {H₀ H₁ H₂ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (C : HilbertComplexStep H₀ H₁ H₂) {ε : ℝ} (hε : 0 < ε)
    (hclosed : IsClosed (l2CocycleSubmodule C : Set H₁))
    (hker_orth : ∀ w ∈ (l2CocycleSubmodule C)ᗮ, ∃ hw : w ∈ C.domTAdj, C.opTAdj ⟨w, hw⟩ = 0)
    (hadj : ∀ u₀ : H₀, ∀ f : H₁,
      (∀ v : C.domTAdj, ⟪u₀, C.opTAdj v⟫_ℂ = ⟪f, (v : H₁)⟫_ℂ) →
      ∃ u : C.domT, (u : H₀) = u₀ ∧ C.opT u = f)
    (hcoerc : ∀ v : C.domTAdj, ∀ hvS : (v : H₁) ∈ C.domS,
      ε * ‖(v : H₁)‖ ^ 2 ≤ ‖C.opTAdj v‖ ^ 2 + ‖C.opS ⟨v.1, hvS⟩‖ ^ 2) :
    (∀ f ∈ l2CocycleSubmodule C, ∃ u : C.domT, C.opT u = f ∧ ‖(u : H₀)‖ ^ 2 ≤ ε⁻¹ * ‖f‖ ^ 2) ∧
    Subsingleton (L2DolbeaultCohomology C) := by
  have hsol : ∀ f ∈ l2CocycleSubmodule C,
      ∃ u : C.domT, C.opT u = f ∧ ‖(u : H₀)‖ ^ 2 ≤ ε⁻¹ * ‖f‖ ^ 2 := by
    intro f hf
    let _ : CompleteSpace (l2CocycleSubmodule C) := hclosed.completeSpace_coe
    let Vbar : Submodule ℂ H₀ := (LinearMap.range C.opTAdj).topologicalClosure
    let _ : CompleteSpace Vbar :=
      (LinearMap.range C.opTAdj).isClosed_topologicalClosure.completeSpace_coe
    let e : C.domTAdj →ₗ[ℂ] Vbar := C.opTAdj.codRestrict Vbar fun v ↦
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self C.opTAdj v)
    have he_dense : DenseRange e := by
      rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
      exact (Submodule.topologicalClosure_coe (LinearMap.range C.opTAdj)).subset
    let L : C.domTAdj →ₗ[ℂ] ℂ := (innerSL ℂ f).toLinearMap.comp C.domTAdj.subtype
    have hL_bound (v : C.domTAdj) : ‖L v‖ ≤ (Real.sqrt ε⁻¹ * ‖f‖) * ‖e v‖ := by
      let v₁ : l2CocycleSubmodule C := (l2CocycleSubmodule C).orthogonalProjectionOnto v.1
      let v₂ : H₁ := v.1 - v₁.1
      have hv₂ : v₂ ∈ (l2CocycleSubmodule C)ᗮ := Submodule.sub_starProjection_mem_orthogonal v.1
      obtain ⟨hv₂_dom, hv₂_zero⟩ := hker_orth v₂ hv₂
      have hv₁_dom : v₁.1 ∈ C.domTAdj := by simpa [v₂] using C.domTAdj.sub_mem v.2 hv₂_dom
      have hTv₁ : C.opTAdj ⟨v₁.1, hv₁_dom⟩ = C.opTAdj v := by
        rw [show (⟨v₁.1, hv₁_dom⟩ : C.domTAdj) = v - ⟨v₂, hv₂_dom⟩ by ext; simp [v₂],
          map_sub, hv₂_zero, sub_zero]
      obtain ⟨⟨w₁, hw₁S⟩, hw₁_ker, hw₁_eq⟩ := v₁.2
      have hco := hcoerc ⟨v₁.1, hv₁_dom⟩ (hw₁_eq ▸ hw₁S)
      rw [hTv₁, show C.opS ⟨v₁.1, hw₁_eq ▸ hw₁S⟩ = 0 from
        (congrArg C.opS (Subtype.ext hw₁_eq.symm)).trans hw₁_ker,
        norm_zero, zero_pow two_ne_zero, add_zero] at hco
      have hv₁_le : ‖v₁.1‖ ≤ Real.sqrt ε⁻¹ * ‖C.opTAdj v‖ :=
        le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hε.le), inv_mul_eq_div,
          le_div_iff₀' hε]; exact hco) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have hinner : L v = ⟪f, v₁.1⟫_ℂ := by
        change ⟪f, v.1⟫_ℂ = ⟪f, v₁.1⟫_ℂ
        rw [show v.1 = v₁.1 + v₂ by simp [v₂], inner_add_right, hv₂ f hf, add_zero]
      rw [hinner]; calc ‖⟪f, v₁.1⟫_ℂ‖ ≤ ‖f‖ * ‖v₁.1‖ := norm_inner_le_norm f v₁.1
        _ ≤ ‖f‖ * (Real.sqrt ε⁻¹ * ‖C.opTAdj v‖) := mul_le_mul_of_nonneg_left hv₁_le (norm_nonneg _)
        _ = (Real.sqrt ε⁻¹ * ‖f‖) * ‖e v‖ := by
            change ‖f‖ * (Real.sqrt ε⁻¹ * ‖C.opTAdj v‖) = (Real.sqrt ε⁻¹ * ‖f‖) * ‖C.opTAdj v‖; ring
    let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
    let u_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
    obtain ⟨u, hu_eq, hu_op⟩ := hadj u_sub.1 f fun v ↦ by
      change ⟪u_sub, e v⟫_ℂ = L v; rw [InnerProductSpace.toDual_symm_apply]
      exact LinearMap.extendOfNorm_eq he_dense ⟨Real.sqrt ε⁻¹ * ‖f‖, hL_bound⟩ v
    have hunorm : ‖(u : H₀)‖ ≤ Real.sqrt ε⁻¹ * ‖f‖ :=
      hu_eq ▸ ((InnerProductSpace.toDual ℂ Vbar).symm.norm_map ℓ).trans_le
        (LinearMap.opNorm_extendOfNorm_le he_dense (by positivity) hL_bound)
    exact ⟨u, hu_op, (pow_le_pow_left₀ (norm_nonneg _) hunorm 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hε.le)])⟩
  refine ⟨hsol, ⟨fun x y ↦ ?_⟩⟩
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  refine (Submodule.Quotient.eq _).2 ?_
  obtain ⟨u, hu, _⟩ := hsol (x - y).1 (x - y).2; exact ⟨⟨u, hu⟩, (x - y).2⟩

/-- **Graded Hilbert-Complex `L²` Nadel Vanishing, Regularization Bridge, and Non-Klt Extraction**:
(1) Positive-degree `L²` vanishing for a compatible `ℕ`-graded Hilbert cochain complex
`(C q)_{q ≥ 0}` (`C q : HilbertComplexStep (H q) (H (q + 1)) (H (q + 2))`, covering every positive
degree `q + 1 ≥ 1`): assuming adjacent differential matching (`(C q).domS = (C (q + 1)).domT`,
`S_q = T_{q+1}`), the complex condition `S_q ∘ T_q = 0`, closedness of `ker S_q`,
`(ker S_q)ᗮ ⊆ ker T_q*`, weak adjointness, and uniform strict coercivity `ε > 0`, every cocycle
`f ∈ ker S_q` admits `u ∈ dom T_q` with `T_q u = f` and `‖u‖² ≤ ε⁻¹ ‖f‖²`,
`L2DolbeaultCohomology (C q)` vanishes, and exactness holds in every degree
(`im T_q = ker S_q` and `im S_q = ker S_{q+1}`).
(2) Monotone Demailly regularization `L²(e^{-φ_k}) → L²(e^{-φ})` bridge into `PshMultiplierIdeal`:
for an analytic-singularity weight `φ = c log (∑_j ‖f_j‖²) + ψ` (`c ≥ 0`, `Re(L_ψ) ≥ ε ‖v‖²`) on
open `U ⊆ ℂⁿ`, the smooth `ε`-plurisubharmonic regularizations `φ_k` satisfy
`⨆ k, ∫_{B(x, r)} ‖g‖² e^{-φ_k} = ∫_{B(x, r)} ‖g‖² e^{-φ}` for holomorphic `g` on `U` with
`B(x, r) ⊆ U`, so uniform `L²(e^{-φ_k})` bounds place `g` in the multiplier ideal stalk `ℐ(φ)_x`.
(3) Closedness of the multiplier-ideal cosupport locus `V(ℐ(φ))` on `ℂⁿ`.
(4) Lelong-number non-klt extraction: if `φ` is locally psh around `x₀ ∈ ℂⁿ` (`n ≥ 1`) and
`ν(φ, x₀) ≥ n`, then `x₀ ∈ V(ℐ(φ))` and every germ in `ℐ(φ)_{x₀}` vanishes at `x₀`.
(5) Non-klt divisor component criterion: for `φ_D = ∑_j c_j log ‖z_j - a_j‖² + ψ` (`c_j ≥ 0`,
`ψ` locally bounded), `{z_j = a_j} ⊆ V(ℐ(φ_D))` iff `c_j ≥ 1`. -/
theorem nadel_vanishing_and_nonKlt_divisor :
    (∀ {H : ℕ → Type*} [∀ q, NormedAddCommGroup (H q)] [∀ q, InnerProductSpace ℂ (H q)]
      [∀ q, CompleteSpace (H q)] (C : ∀ q : ℕ, HilbertComplexStep (H q) (H (q + 1)) (H (q + 2)))
      {ε : ℝ}, 0 < ε →
      (∀ q : ℕ, (C q).domS = (C (q + 1)).domT) →
      (∀ q : ℕ, ∀ (v : H (q + 1)) (hvS : v ∈ (C q).domS) (hvT : v ∈ (C (q + 1)).domT),
        (C q).opS ⟨v, hvS⟩ = (C (q + 1)).opT ⟨v, hvT⟩) →
      (∀ q : ℕ, ∀ u : (C q).domT, ∃ hv : (C q).opT u ∈ (C q).domS,
        (C q).opS ⟨(C q).opT u, hv⟩ = 0) →
      (∀ q : ℕ, IsClosed (l2CocycleSubmodule (C q) : Set (H (q + 1)))) →
      (∀ q : ℕ, ∀ w ∈ (l2CocycleSubmodule (C q))ᗮ,
        ∃ hw : w ∈ (C q).domTAdj, (C q).opTAdj ⟨w, hw⟩ = 0) →
      (∀ q : ℕ, ∀ u₀ : H q, ∀ f : H (q + 1),
        (∀ v : (C q).domTAdj, ⟪u₀, (C q).opTAdj v⟫_ℂ = ⟪f, (v : H (q + 1))⟫_ℂ) →
        ∃ u : (C q).domT, (u : H q) = u₀ ∧ (C q).opT u = f) →
      (∀ q : ℕ, ∀ v : (C q).domTAdj, ∀ hvS : (v : H (q + 1)) ∈ (C q).domS,
        ε * ‖(v : H (q + 1))‖ ^ 2 ≤ ‖(C q).opTAdj v‖ ^ 2 + ‖(C q).opS ⟨v.1, hvS⟩‖ ^ 2) →
      ∀ q : ℕ, (∀ f ∈ l2CocycleSubmodule (C q),
        ∃ u : (C q).domT, (C q).opT u = f ∧ ‖(u : H q)‖ ^ 2 ≤ ε⁻¹ * ‖f‖ ^ 2) ∧
        Subsingleton (L2DolbeaultCohomology (C q)) ∧
        LinearMap.range (C q).opT = l2CocycleSubmodule (C q) ∧
        LinearMap.range (C q).opS = l2CocycleSubmodule (C (q + 1))) ∧
    (∀ {n m : ℕ} {U : Set (Fin n → ℂ)}, IsOpen U →
      ∀ {f : Fin m → (Fin n → ℂ) → ℂ}, (∀ j, AnalyticOnNhd ℂ (f j) U) →
      ∀ {c ε : ℝ}, 0 ≤ c → ∀ {ψ : (Fin n → ℂ) → ℝ}, ContDiffOn ℝ 2 ψ U →
      (∀ z ∈ U, ∀ v : Fin n → ℂ, ε * (∑ r : Fin n, ‖v r‖ ^ 2) ≤ (TauCeti.leviForm ψ z v v).re) →
      let φReg : ℕ → (Fin n → ℂ) → ℝ := fun k z ↦
        c * Real.log ((∑ j : Fin m, ‖f j z‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹) + ψ z
      let φSing : (Fin n → ℂ) → EReal := fun z ↦
        (c : EReal) * (ENNReal.log (ENNReal.ofReal (∑ j : Fin m, ‖f j z‖ ^ 2)) : EReal) +
          (ψ z : EReal)
      (∀ (k : ℕ) (z : Fin n → ℂ), z ∈ U → ∀ v : Fin n → ℂ,
        ε * (∑ r : Fin n, ‖v r‖ ^ 2) ≤ (TauCeti.leviForm (φReg k) z v v).re) ∧
      ∀ {x : Fin n → ℂ} {r : ℝ} {g : (Fin n → ℂ) → ℂ}, x ∈ U → 0 < r → Metric.ball x r ⊆ U →
        MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U →
        ((⨆ k : ℕ, ∫⁻ z in Metric.ball x r,
            ENNReal.ofReal (‖g z‖ ^ 2) * ENNReal.ofReal (Real.exp (-φReg k z)) ∂volume) =
          ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖g z‖ ^ 2) * erealExpNeg (φSing z) ∂volume) ∧
        ((∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ k : ℕ, ∫⁻ z in Metric.ball x r,
            ENNReal.ofReal (‖g z‖ ^ 2) * ENNReal.ofReal (Real.exp (-φReg k z)) ∂volume ≤ M) →
          g ∈ (pshMultiplierIdeal (n := n) φSing).stalk x)) ∧
    (∀ {n : ℕ} (φ : (Fin n → ℂ) → EReal), IsClosed (pshMultiplierIdeal (n := n) φ).cosupport) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (φ : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℂ),
      (∃ R > 0, Complex.IsPlurisubharmonicOn φ (Metric.ball x₀ R)) →
      (n : EReal) ≤ pshLelongNumber φ x₀ →
      x₀ ∈ (pshMultiplierIdeal (n := n) φ).cosupport ∧
        ∀ g ∈ (pshMultiplierIdeal (n := n) φ).stalk x₀, g x₀ = 0) ∧
    (∀ {n : ℕ} (c : Fin n → ℝ), (∀ j, 0 ≤ c j) → ∀ (a : Fin n → ℂ) (ψ : (Fin n → ℂ) → ℝ),
      IsLocallyBoundedWeight (fun z ↦ (ψ z : EReal)) →
      let φD : (Fin n → ℂ) → EReal := fun z ↦
        (∑ j : Fin n, (c j : EReal) * (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal)) +
          (ψ z : EReal)
      ∀ j : Fin n, {z : Fin n → ℂ | z j = a j} ⊆ (pshMultiplierIdeal (n := n) φD).cosupport ↔
        1 ≤ c j) := by
  refine ⟨fun C _ hε hdom hop hcomp hcl hko hadj hco q ↦ ?_,
    fun {n m U} hU {f} hf {c ε} hc {ψ} hψ hcurv ↦ ?_, fun {n} φ ↦ ?_,
    fun {n} hn φ x₀ ⟨R, hR, hpsh⟩ hlel ↦ ?_,
    fun c hc a ψ hψ j ↦ (nonKltDivisorComponent_criterion c hc a hψ).2.1 j⟩
  · have hstep (k : ℕ) := hormanderDemailly_l2_solvability (C k) hε (hcl k) (hko k) (hadj k) (hco k)
    have hrangeT (k : ℕ) : LinearMap.range (C k).opT = l2CocycleSubmodule (C k) :=
      le_antisymm (by rintro _ ⟨u, rfl⟩; obtain ⟨hv, h0⟩ := hcomp k u; exact ⟨⟨_, hv⟩, h0, rfl⟩)
        fun f hf ↦ by obtain ⟨u, hu, _⟩ := (hstep k).1 f hf; exact ⟨u, hu⟩
    have hrangeS : LinearMap.range (C q).opS = l2CocycleSubmodule (C (q + 1)) := by
      rw [← hrangeT (q + 1)]; ext y
      exact ⟨fun ⟨⟨v, hvS⟩, hy⟩ ↦ ⟨⟨v, hdom q ▸ hvS⟩, (hop q v hvS _).symm.trans hy⟩,
        fun ⟨⟨v, hvT⟩, hy⟩ ↦ ⟨⟨v, (hdom q).symm ▸ hvT⟩, (hop q v _ hvT).trans hy⟩⟩
    exact ⟨(hstep q).1, (hstep q).2, hrangeT q, hrangeS⟩
  · dsimp only
    have hreg := analyticSingularity_strictCurvature_regularization hU hf hc hψ hcurv
    refine ⟨hreg.2.2.2, fun {x r g} hx hr hsub hg ↦ ?_⟩
    have hsup : (⨆ k : ℕ, ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖g z‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(c * Real.log ((∑ j, ‖f j z‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹) +
          ψ z))) ∂volume) = ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖g z‖ ^ 2) *
        erealExpNeg ((c : EReal) * (ENNReal.log (ENNReal.ofReal (∑ j, ‖f j z‖ ^ 2)) : EReal) +
          (ψ z : EReal)) ∂volume := by
      have hmeas (k : ℕ) : AEMeasurable (fun z : Fin n → ℂ ↦ ENNReal.ofReal (‖g z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (-(c * Real.log ((∑ j, ‖f j z‖ ^ 2) + ((k + 1 : ℝ) ^ 2)⁻¹) +
            ψ z)))) (volume.restrict (Metric.ball x r)) :=
        ((ENNReal.continuous_ofReal.comp_continuousOn
          ((hg.continuousOn.mono hsub).norm.pow 2)).aemeasurable measurableSet_ball).mul
          ((ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
            ((hreg.1 k).continuousOn.mono hsub).neg)).aemeasurable measurableSet_ball)
      rw [← lintegral_iSup' hmeas (ae_of_all _ fun z k₁ k₂ hle ↦ mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hreg.2.1 k₁ k₂ hle z)))) _)]
      exact lintegral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [← ENNReal.mul_iSup, hreg.2.2.1 z])
    exact ⟨hsup, fun ⟨M, hM, hbd⟩ ↦ ⟨⟨U, hU, hx, hg⟩, (isManifoldWeightedL2At_model_iff _ x g).2
      ⟨r, hr, hsup ▸ (iSup_le hbd).trans_lt hM⟩⟩⟩
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
    obtain ⟨r, hr, hI⟩ := (isManifoldWeightedL2At_model_iff φ x (fun _ ↦ 1)).1 (not_not.1 hx)
    exact ⟨r, hr, fun y hy ↦ not_not.2 ((isManifoldWeightedL2At_model_iff φ y (fun _ ↦ 1)).2
      ⟨r - dist y x, sub_pos.2 (mem_ball.1 hy),
        (lintegral_mono_set (ball_subset_ball' (by linarith))).trans_lt hI⟩)⟩
  · let _ : NeZero n := ⟨hn.ne'⟩
    have h := skoda_lelong_nonintegrable_mem_maxIdeal hR hpsh hlel; exact ⟨h.2, h.1⟩
end NadelVanishing

/-! ### 3. Closed Ground Realizations and Sharpness Counterexamples -/
section GroundRealizations
private lemma eventually_two_mul_log_norm_sub_neg_local {V : Type*} [NormedAddCommGroup V]
    (x₀ : V) : ∀ᶠ z in 𝓝[≠] x₀, 2 * Real.log ‖z - x₀‖ < 0 := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ zero_lt_one), self_mem_nhdsWithin]
    with z hz hne
  linarith [Real.log_neg (norm_pos_iff.2 (sub_ne_zero.2 hne))
    (by simpa [Metric.mem_ball, dist_eq_norm] using hz)]

private lemma nhdsWithin_ne_neBot_fin1 : (𝓝[≠] (0 : Fin 1 → ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
  refine ⟨fun _ ↦ ((ε / 2 : ℝ) : ℂ), fun h ↦ (half_pos hε).ne' (by simpa using congrFun h 0), ?_⟩
  rw [dist_comm, dist_zero_right, pi_norm_lt_iff hε]; intro _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε

/-- Closed `0`-binder compact Kähler manifold realization on `ℂℙ¹ = Projectivization ℂ (Fin 2 → ℂ)`:
the global singular metric weight `φ_c([z₀ : z₁]) = c log (‖z₁‖² / (‖z₀‖² + ‖z₁‖²))` carries
analytic singularities `HasAnalyticSingularities`, has exact manifold Lelong number `c` at
`p₀ = [1 : 0]`, avoids `p₀` in `V(ℐ(φ_{1/2}))`, contains `p₀` with vanishing stalk in
`V(ℐ(φ₁))`, and avoids `p₁ = [0 : 1]` in `V(ℐ(φ₁))`. -/
theorem projectiveSpace_logPole_nadel_realization :
    let X := Projectivization ℂ (Fin 2 → ℂ)
    let p₀ : X := Projectivization.mk ℂ (Pi.single 0 1) (by simp)
    let p₁ : X := Projectivization.mk ℂ (Pi.single 1 1) (by simp)
    let φP : ℝ → X → EReal := fun c ↦
      Projectivization.lift (fun v : {v : Fin 2 → ℂ // v ≠ 0} ↦ (c : EReal) *
        (ENNReal.log (ENNReal.ofReal (‖v.1 1‖ ^ 2 / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2))) : EReal))
        (fun v w a ha ↦ by
          have ha0 : 0 < ‖a‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ v.2 (by rw [ha, h0, zero_smul]))
          rw [show ‖v.1 1‖ ^ 2 / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) =
            ‖w.1 1‖ ^ 2 / (‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2) by
            rw [ha]; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add]
            exact mul_div_mul_left _ _ ha0.ne'])
    (∃ W : AnalyticWeightCover 1 X, W.weight = φP 1 ∧ HasAnalyticSingularities W) ∧
    manifoldLelongNumber (n := 1) (φP (1 / 2)) p₀ = ((1 / 2 : ℝ) : EReal) ∧
    manifoldLelongNumber (n := 1) (φP 1) p₀ = (1 : EReal) ∧
    p₀ ∉ (pshMultiplierIdeal (n := 1) (φP (1 / 2))).cosupport ∧
    p₀ ∈ (pshMultiplierIdeal (n := 1) (φP 1)).cosupport ∧
    (∀ g ∈ (pshMultiplierIdeal (n := 1) (φP 1)).stalk p₀, g p₀ = 0) ∧
    p₁ ∉ (pshMultiplierIdeal (n := 1) (φP 1)).cosupport := by
  intro X p₀ p₁ φP
  have hchart0 (c : ℝ) (w : Fin 1 → ℂ) :
      φP c ((Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) 0).symm w) =
        (c : EReal) * (ENNReal.log (ENNReal.ofReal (‖w 0‖ ^ 2)) : EReal) +
          ((-c * Real.log (1 + ‖w 0‖ ^ 2) : ℝ) : EReal) := by
    rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
      Projectivization.affineChart_symm_apply]; dsimp only [φP]; rw [Projectivization.lift_mk]
    dsimp only; rw [Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 1 w,
      show Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w 1 = w 0 by simp, norm_one, one_pow]
    have hden : 0 < 1 + ‖w 0‖ ^ 2 := by positivity
    by_cases hw : w 0 = 0
    · simp [hw]
    · have hnum : 0 < ‖w 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
      rw [ENNReal.log_ofReal_of_pos (div_pos hnum hden), ENNReal.log_ofReal_of_pos hnum,
        Real.log_div hnum.ne' hden.ne', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
  have hchart1 (c : ℝ) (w : Fin 1 → ℂ) :
      φP c ((Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) 1).symm w) =
        ((-c * Real.log (‖w 0‖ ^ 2 + 1) : ℝ) : EReal) := by
    rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
      Projectivization.affineChart_symm_apply]; dsimp only [φP]; rw [Projectivization.lift_mk]
    dsimp only; rw [show Fin.insertNth (α := fun _ ↦ ℂ) 1 1 w 0 = w 0 by simp,
      Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 1 1 w, norm_one, one_pow]
    have hden : 0 < ‖w 0‖ ^ 2 + 1 := by positivity
    rw [ENNReal.log_ofReal_of_pos (div_pos zero_lt_one hden), Real.log_div one_ne_zero hden.ne',
      Real.log_one, zero_sub, ← EReal.coe_mul]; congr 1; ring
  have hhas : ∃ W : AnalyticWeightCover 1 X, W.weight = φP 1 ∧ HasAnalyticSingularities W := by
    let W : AnalyticWeightCover 1 X :=
      { weight := φP 1, exponent := 1, coverIndex := Fin 2, genCount := fun _ ↦ 1
        cover := fun i ↦ Projectivization.affineOpen (K := ℂ) i
        smoothPart := fun i x ↦ -Real.log (1 + ‖Projectivization.affineChart (K := ℂ) i x 0‖ ^ 2)
        generators := fun i _ x ↦
          if i = 0 then Projectivization.affineChart (K := ℂ) 0 x 0 else 1 }
    refine ⟨W, rfl, zero_le_one, Projectivization.exists_mem_affineOpen,
      Projectivization.isOpen_affineOpen, fun i ↦ ?_, fun i _ ↦ ?_, fun i x hx ↦ ?_⟩
    · exact (Real.continuousOn_log.comp (continuousOn_const.add
        (((continuous_apply 0).comp_continuousOn
          (Projectivization.continuousOn_affineChart (K := ℂ) (n := 1) i)).norm.pow 2))
        fun _ _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').neg
    · by_cases hi : i = 0
      · subst hi
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiable
          |>.mdifferentiable.mdifferentiableOn (s := Set.univ)).comp
          ((Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) (n := 1) 0 1).mdifferentiableOn
            (by norm_num)) (fun _ _ ↦ trivial)
      · simpa [W, hi] using mdifferentiableOn_const
    · fin_cases i
      · have h := hchart0 1 (Projectivization.affineChart (K := ℂ) 0 x)
        rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
          (Projectivization.affineChart (K := ℂ) 0).left_inv (by simpa using hx)] at h
        simpa [W] using h
      · have h := hchart1 1 (Projectivization.affineChart (K := ℂ) 1 x)
        rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
          (Projectivization.affineChart (K := ℂ) 1).left_inv (by simpa using hx)] at h
        simpa [W, add_comm] using h
  have hsingle_ext (j : Fin 2) : extChartAt 𝓘(ℂ, Fin 1 → ℂ)
      (Projectivization.mk ℂ (Pi.single j 1) (by simp)) =
      (Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1) j).extend
        𝓘(ℂ, Fin 1 → ℂ) := by
    let q : X := Projectivization.mk ℂ (Pi.single j 1) (by simp)
    have hidx : (Projectivization.exists_mem_affineOpen q).choose = j := by
      by_contra hne
      have h0 := (Projectivization.mk_mem_affineOpen_iff _ (Pi.single j 1) (by simp)).1
        (Projectivization.exists_mem_affineOpen q).choose_spec
      rw [Pi.single_eq_of_ne hne] at h0; exact h0 rfl
    rw [extChartAt, chartAt]; dsimp only [ChartedSpace.chartAt]; rw [hidx]
  have hp₀_ext := hsingle_ext 0; have hp₁_ext := hsingle_ext 1
  have hp₀_zero : extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀ p₀ = 0 := hp₀_ext ▸
    Projectivization.affineOpenPartialHomeomorph_extend_mk_single (𝕜 := ℂ) (𝕜' := ℂ) (n := 1) 0
  have hp₁_zero : extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₁ p₁ = 0 := hp₁_ext ▸
    Projectivization.affineOpenPartialHomeomorph_extend_mk_single (𝕜 := ℂ) (𝕜' := ℂ) (n := 1) 1
  have hnorm1 (w : Fin 1 → ℂ) : ‖w‖ = ‖w 0‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by rw [Fin.eq_zero i])
      (norm_le_pi_norm w 0)
  have hsym0_eq (c : ℝ) (w : Fin 1 → ℂ) : (φP c ∘ (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).symm) w =
      (c : EReal) * (ENNReal.log (ENNReal.ofReal (‖w‖ ^ 2)) : EReal) +
        ((-c * Real.log (1 + ‖w‖ ^ 2) : ℝ) : EReal) := by
    rw [comp_apply, hp₀_ext, hnorm1 w]; exact hchart0 c w
  have hlel (c : ℝ) : manifoldLelongNumber (n := 1) (φP c) p₀ = (c : EReal) := by
    have hnb : (𝓝[≠] (0 : Fin 1 → ℂ)).NeBot := nhdsWithin_ne_neBot_fin1
    have hev : (fun w : Fin 1 → ℂ ↦ (φP c ∘ (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).symm) w /
        ((2 * Real.log ‖w - 0‖ : ℝ) : EReal)) =ᶠ[𝓝[≠] 0] fun w : Fin 1 → ℂ ↦
          ((c + (-c * Real.log (1 + ‖w‖ ^ 2)) / (2 * Real.log ‖w‖) : ℝ) : EReal) := by
      filter_upwards [eventually_two_mul_log_norm_sub_neg_local (0 : Fin 1 → ℂ),
        self_mem_nhdsWithin] with w hlog hne
      rw [sub_zero] at hlog ⊢
      rw [hsym0_eq c w, ENNReal.log_ofReal_of_pos (sq_pos_of_pos (norm_pos_iff.2 hne)),
        Real.log_pow, show ((2 : ℕ) : ℝ) * Real.log ‖w‖ = 2 * Real.log ‖w‖ by norm_num,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_div, add_div, mul_div_cancel_right₀ c hlog.ne]
    have hlim_num : Tendsto (fun w : Fin 1 → ℂ ↦ -c * Real.log (1 + ‖w‖ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun w : Fin 1 → ℂ ↦ -c * Real.log (1 + ‖w‖ ^ 2)) :=
        continuous_const.mul (Real.continuousOn_log.comp_continuous (continuous_const.add
          (continuous_norm.pow 2)) fun w ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')
      simpa using (hc.continuousAt (x := (0 : Fin 1 → ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_den : Tendsto (fun w : Fin 1 → ℂ ↦ (2 * Real.log ‖w‖)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp (Filter.Tendsto.const_mul_atBot two_pos
        (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ (by simpa using (continuous_norm.tendsto (0 : Fin 1 → ℂ)).mono_left nhdsWithin_le_nhds)
          (eventually_of_mem self_mem_nhdsWithin fun _ hw ↦ norm_pos_iff.2 hw))))
    exact manifoldLelongNumber_eq_of_tendsto hp₀_zero
      (((EReal.continuous_coe_iff.2 continuous_id).tendsto c |>.comp (by
        simpa only [div_eq_mul_inv, mul_zero, add_zero] using
          tendsto_const_nhds.add (hlim_num.mul hlim_den))).congr' hev.symm)
  have hp₀_half : p₀ ∉ (pshMultiplierIdeal (n := 1) (φP (1 / 2))).cosupport := fun hnot ↦ hnot <| by
    have h1 := ((skoda_lelong_integrable_eq_top (n := 1)).1
      (φP (1 / 2) ∘ (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).symm) 0 (1 / 2) ((1 / 2) * Real.log 2) 1
      zero_lt_one (by norm_num) fun w hw ↦ by
        rw [hsym0_eq (1 / 2) w, sub_zero, sub_eq_add_neg, ← EReal.coe_neg]
        refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
        linarith [Real.log_le_log (by positivity)
          (by nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w] : 1 + ‖w‖ ^ 2 ≤ 2)]).2
    exact (isManifoldWeightedL2At_of_chart_eq hp₀_zero).2
      ((isManifoldWeightedL2At_model_iff _ 0 (fun _ ↦ 1)).1 (not_not.1 h1))
  have hvan_one : ∀ g ∈ (pshMultiplierIdeal (n := 1) (φP 1)).stalk p₀, g p₀ = 0 := by
    intro g ⟨⟨Ug, hUg, hp₀Ug, hgd⟩, hgl2⟩
    let φ1 : (Fin 1 → ℂ) → EReal := fun w ↦
      (1 : EReal) * (ENNReal.log (ENNReal.ofReal (‖w‖ ^ 2)) : EReal)
    have hg_loc_mem : (g ∘ (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).symm) ∈
        (pshMultiplierIdeal (n := 1) φ1).stalk 0 := by
      refine ⟨⟨(extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).target ∩ (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p₀).symm ⁻¹' Ug,
        (continuousOn_extChartAt_symm (I := 𝓘(ℂ, Fin 1 → ℂ)) p₀).isOpen_inter_preimage
          (isOpen_extChartAt_target p₀) hUg,
        ⟨hp₀_zero ▸ mem_extChartAt_target p₀, by
          rw [Set.mem_preimage, ← hp₀_zero, extChartAt_to_inv]; exact hp₀Ug⟩,
        hgd.comp (((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, Fin 1 → ℂ)) (x := p₀)
          (n := 1)).mdifferentiableOn (by norm_num)).mono inter_subset_left)
          inter_subset_right⟩, ?_⟩
      obtain ⟨r, hr, hI⟩ := (isManifoldWeightedL2At_of_chart_eq hp₀_zero).1 hgl2
      refine (isManifoldWeightedL2At_model_iff _ 0 _).2 ⟨r, hr,
        (setLIntegral_mono' measurableSet_ball fun w _ ↦
          mul_le_mul_right (erealExpNeg_anti ?_) _).trans_lt hI⟩
      rw [hsym0_eq 1 w]
      simpa [φ1] using add_le_add_right (EReal.coe_le_coe_iff.2 (by
        linarith [Real.log_nonneg (by linarith [sq_nonneg ‖w‖] : 1 ≤ 1 + ‖w‖ ^ 2)] :
          -1 * Real.log (1 + ‖w‖ ^ 2) ≤ 0)) _
    have h0 := (skoda_lelong_nonintegrable_mem_maxIdeal (n := 1) zero_lt_one
      (isPlurisubharmonicOn_const_mul_log_normSq zero_le_one _)
      (by simpa [φ1] using (pshLelongNumber_const_mul_log_normSq (V := Fin 1 → ℂ) 0 1).ge)).1
      _ hg_loc_mem
    simpa [← hp₀_zero, extChartAt_to_inv] using h0
  have hp₁_not : p₁ ∉ (pshMultiplierIdeal (n := 1) (φP 1)).cosupport := fun hnot ↦ hnot <| by
    refine (isManifoldWeightedL2At_of_chart_eq hp₁_zero).2 ⟨1, zero_lt_one, ?_⟩
    refine (setLIntegral_mono' measurableSet_ball
      (g := fun _ ↦ ENNReal.ofReal (Real.exp (Real.log 2))) fun w hw ↦ ?_).trans_lt ?_
    · simp only [comp_apply, norm_one, one_pow, ENNReal.ofReal_one, one_mul]; rw [hp₁_ext]
      change erealExpNeg (φP 1 ((Projectivization.affineOpenPartialHomeomorph (K := ℂ) (n := 1)
        1).symm w)) ≤ _; rw [hchart1 1 w, erealExpNeg_coe]
      have hwn : ‖w 0‖ < 1 := hnorm1 w ▸ mem_ball_zero_iff.1 hw
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
        linarith [Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (w 0)] :
          ‖w 0‖ ^ 2 + 1 ≤ 2)]))
    · rw [setLIntegral_const, ball_pi _ zero_lt_one,
        show (volume : Measure (Fin 1 → ℂ)) = Measure.pi (fun _ ↦ volume) from rfl, Measure.pi_pi]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top
          ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
  exact ⟨hhas, hlel (1 / 2), hlel 1, hp₀_half, fun h1 ↦ one_ne_zero (hvan_one (fun _ ↦ 1)
    ⟨⟨univ, isOpen_univ, mem_univ p₀, mdifferentiableOn_const⟩, h1⟩), hvan_one, hp₁_not⟩

/-- Closed `0`-binder realization of Poincaré–Lelong and sharpness of Green-inversion uniqueness:
for a radial bump `η` with `η(0) = 1`, `⟨(i/π)∂∂̄ log|z|, η⟩ = 1` and
`⟨(i/π)∂∂̄ log|z²|, η⟩ = 2`; meanwhile `g(z) = Re(z)` on `ℂ` solves the homogeneous Green equation
`ddbarPairingC g = ddbarPairingC 0` with `Δ g = 0`, yet is non-constant when the extremum
hypothesis is omitted. -/
theorem poincareLelong_dirac_and_green_realization :
    let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let η : ℂ → ℂ := fun z ↦ (χ z : ℂ)
    ddbarPairingC (fun z ↦ Real.log ‖z - 0‖) η = 1 ∧
    ddbarPairingC (fun z ↦ Real.log ‖z ^ 2‖) η = 2 ∧
    (∀ z : ℂ, realLaplacianC (fun w ↦ (w.re : ℂ)) z = 0) ∧
    (∀ ϕ : ℂ → ℂ, ContDiff ℝ 2 ϕ → HasCompactSupport ϕ →
      ddbarPairingC Complex.re ϕ = ddbarPairingC 0 ϕ) ∧
    (∃ z₁ z₂ : ℂ, z₁.re ≠ z₂.re) := by
  intro χ η
  have hη_cd : ContDiff ℝ 2 η := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hη_supp : HasCompactSupport η := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hη0 : η 0 = 1 := by simp [η, χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  have hdirac2 : ddbarPairingC (fun z ↦ Real.log ‖z ^ 2‖) η = 2 := by
    have hts : tsupport η ⊆ ball (0 : ℂ) (3 / 2) := (tsupport_comp_subset Complex.ofReal_zero
      _).trans (by rw [χ.tsupport_eq]; exact closedBall_subset_ball (by norm_num))
    have hpl := poincareLelong_green_inversion.1 (fun z : ℂ ↦ z ^ 2) 0 (3 / 2) 2 (by norm_num)
      (by norm_num) ((analyticOnNhd_id).pow 2) ⟨1, mem_closedBall_zero_iff.2 (by norm_num),
      by norm_num⟩ η hη_cd hη_supp hts
    dsimp only at hpl; set D := MeromorphicOn.divisor (fun z : ℂ ↦ z ^ 2) (closedBall 0 (3 / 2))
    have hmer : MeromorphicOn (fun z : ℂ ↦ z ^ 2) (closedBall 0 (3 / 2)) :=
      ((analyticOnNhd_id (𝕜 := ℂ)).pow 2).meromorphicOn
    have hD0 : D 0 = 2 := by
      rw [MeromorphicOn.divisor_apply hmer (mem_closedBall_self (by norm_num)),
        (meromorphicOrderAt_eq_int_iff (n := 2) (show MeromorphicAt (fun z : ℂ ↦ z ^ 2) 0 from
          (analyticAt_id.pow 2).meromorphicAt)).2
          ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩]; rfl
    have hDne (ρ : ℂ) (hρ : ρ ≠ 0) : D ρ = 0 := by
      by_cases hm : ρ ∈ closedBall (0 : ℂ) (3 / 2)
      · rw [MeromorphicOn.divisor_apply hmer hm, (meromorphicOrderAt_eq_int_iff (n := 0)
          (show MeromorphicAt (fun z : ℂ ↦ z ^ 2) ρ from (analyticAt_id.pow 2).meromorphicAt)).2
          ⟨fun z ↦ z ^ 2, analyticAt_id.pow 2, pow_ne_zero 2 hρ,
            Eventually.of_forall fun _ ↦ by simp⟩]; rfl
      · simp [D, MeromorphicOn.divisor, hm]
    have hS : (D.finiteSupport (isCompact_closedBall 0 (3 / 2))).toFinset = {0} := by
      ext ρ; simp only [Set.Finite.mem_toFinset, Function.mem_support, Finset.mem_singleton]
      exact ⟨fun h ↦ by by_contra hne; exact h (hDne ρ hne), fun h ↦ by subst h; rw [hD0]; norm_num⟩
    rw [hpl, hS, Finset.sum_singleton, hD0, hη0]; norm_num
  have hre_cd : ContDiff ℝ 2 (fun w : ℂ ↦ (w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have hlap0 (z : ℂ) : realLaplacianC (fun w ↦ (w.re : ℂ)) z = 0 := by
    have hfd : fderiv ℝ (fun w : ℂ ↦ (w.re : ℂ)) = fun _ ↦ Complex.ofRealCLM.comp Complex.reCLM :=
      funext fun _ ↦ (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.fderiv
    simp [realLaplacianC, hfd, fderiv_const_apply]
  exact ⟨by rw [poincareLelong_log_norm_sub 0 hη_cd hη_supp, hη0], hdirac2, hlap0,
    fun ϕ hϕ hs ↦ by
      rw [ddbarPairingC_zero, ddbarPairingC, integral_mul_realLaplacianC_eq hre_cd hϕ hs]
      simp [hlap0], ⟨1, 0, by simp⟩⟩

/-- Closed `0`-binder realization of `nadel_vanishing_and_nonKlt_divisor` and sharpness of strict
positivity `ε > 0`: the alternating compatible graded Hilbert cochain complex `Cpos` on `ℂ`
(`even q ↦ (id, 0)`, `odd q ↦ (0, id)`, satisfying `S_q = T_{q+1}` and `S_q ∘ T_q = 0`) is
uniformly `1`-coercive and achieves exact `L²` solvability (`‖u‖² ≤ 1⁻¹ ‖f‖²`), vanishing
`L2DolbeaultCohomology`, and exactness `im T_q = ker S_q`, `im S_q = ker S_{q+1}` in every degree;
whereas the constant flat (`ε = 0`) zero cochain complex `Cflat` satisfies cochain compatibility,
`IsClosed`, `(ker S)ᗮ ⊆ ker T*`, weak adjointness, and `ε = 0` coercivity yet has nontrivial
`L2DolbeaultCohomology`. -/
theorem hilbertComplexStep_nadel_vanishing_and_flat_sharpness :
    let Cpos : ∀ _q : ℕ, HilbertComplexStep ℂ ℂ ℂ := fun q ↦
      ⟨⊤, if q % 2 = 0 then Submodule.subtype ⊤ else 0,
       ⊤, if q % 2 = 0 then Submodule.subtype ⊤ else 0,
       ⊤, if q % 2 = 0 then 0 else Submodule.subtype ⊤⟩
    let Cflat : HilbertComplexStep ℂ ℂ ℂ := ⟨⊤, 0, ⊤, 0, ⊤, 0⟩
    (∀ q : ℕ, (∀ f ∈ l2CocycleSubmodule (Cpos q),
        ∃ u : (Cpos q).domT, (Cpos q).opT u = f ∧ ‖(u : ℂ)‖ ^ 2 ≤ (1 : ℝ)⁻¹ * ‖f‖ ^ 2) ∧
      Subsingleton (L2DolbeaultCohomology (Cpos q)) ∧
      LinearMap.range (Cpos q).opT = l2CocycleSubmodule (Cpos q) ∧
      LinearMap.range (Cpos q).opS = l2CocycleSubmodule (Cpos (q + 1))) ∧
    IsClosed (l2CocycleSubmodule Cflat : Set ℂ) ∧
    (∀ w ∈ (l2CocycleSubmodule Cflat)ᗮ, ∃ hw : w ∈ Cflat.domTAdj, Cflat.opTAdj ⟨w, hw⟩ = 0) ∧
    (∀ u₀ f : ℂ, (∀ v : Cflat.domTAdj, ⟪u₀, Cflat.opTAdj v⟫_ℂ = ⟪f, (v : ℂ)⟫_ℂ) →
      ∃ u : Cflat.domT, (u : ℂ) = u₀ ∧ Cflat.opT u = f) ∧
    (∀ v : Cflat.domTAdj, ∀ hvS : (v : ℂ) ∈ Cflat.domS,
      (0 : ℝ) * ‖(v : ℂ)‖ ^ 2 ≤ ‖Cflat.opTAdj v‖ ^ 2 + ‖Cflat.opS ⟨v.1, hvS⟩‖ ^ 2) ∧
    ¬ Subsingleton (L2DolbeaultCohomology Cflat) := by
  intro Cpos Cflat
  have hcoc_even {q : ℕ} (hq : q % 2 = 0) : l2CocycleSubmodule (Cpos q) = ⊤ :=
    eq_top_iff.2 fun x _ ↦ ⟨⟨x, trivial⟩, by simp [Cpos, hq], rfl⟩
  have hcoc_odd {q : ℕ} (hq : q % 2 ≠ 0) : l2CocycleSubmodule (Cpos q) = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ by obtain ⟨⟨y, _⟩, hy0, rfl⟩ := hx; simpa [Cpos, hq] using hy0
  have hcoc_flat : l2CocycleSubmodule Cflat = ⊤ := eq_top_iff.2 fun x _ ↦ ⟨⟨x, trivial⟩, rfl, rfl⟩
  have hpos := nadel_vanishing_and_nonKlt_divisor.{0}.1 (H := fun _ ↦ ℂ) Cpos zero_lt_one
    (fun _ ↦ rfl)
    (fun q v _ _ ↦ by by_cases hq : q % 2 = 0 <;>
      simp [Cpos, hq, show (q + 1) % 2 = 0 ↔ q % 2 ≠ 0 by omega])
    (fun q u ↦ ⟨trivial, by by_cases hq : q % 2 = 0 <;> simp [Cpos, hq]⟩)
    (fun q ↦ if hq : q % 2 = 0 then (hcoc_even hq).symm ▸ isClosed_univ
      else (hcoc_odd hq).symm ▸ isClosed_singleton)
    (fun q w hw ↦ ⟨trivial, if hq : q % 2 = 0 then by
        rw [hcoc_even hq] at hw
        simp [Cpos, hq, (by simpa using (Submodule.mem_orthogonal' _ _).1 hw 1 trivial : w = 0)]
      else by simp [Cpos, hq]⟩)
    (fun q u₀ f h ↦ ⟨⟨u₀, trivial⟩, rfl, if hq : q % 2 = 0 then by
        have hsub : ⟪u₀ - f, u₀ - f⟫_ℂ = 0 := by
          rw [inner_sub_left]; exact sub_eq_zero.2 (by simpa [Cpos, hq] using h ⟨u₀ - f, trivial⟩)
        simpa [Cpos, hq] using sub_eq_zero.1 (inner_self_eq_zero.1 hsub)
      else by simpa [Cpos, hq] using (inner_self_eq_zero.1 (by
        simpa [Cpos, hq] using (h ⟨f, trivial⟩).symm : ⟪f, f⟫_ℂ = 0)).symm⟩)
    (fun q v _ ↦ by by_cases hq : q % 2 = 0 <;> simp [Cpos, hq])
  refine ⟨hpos, by rw [hcoc_flat]; exact isClosed_univ, fun _ _ ↦ ⟨trivial, rfl⟩,
    fun u₀ f h ↦ ⟨⟨u₀, trivial⟩, rfl, by
      have h0 := h ⟨f, trivial⟩; simp only [Cflat, LinearMap.zero_apply, inner_zero_right] at h0
      exact (inner_self_eq_zero.1 h0.symm).symm⟩,
    fun _ _ ↦ by simp only [zero_mul]; positivity, fun hsub ↦ ?_⟩
  have hq : (Submodule.Quotient.mk ⟨(1 : ℂ), hcoc_flat ▸ trivial⟩ : L2DolbeaultCohomology Cflat) =
      Submodule.Quotient.mk ⟨0, hcoc_flat ▸ trivial⟩ := hsub.elim _ _
  obtain ⟨⟨⟨_, _⟩, h1⟩, _⟩ := (Submodule.Quotient.eq _).1 hq
  change (0 : ℂ) = 1 - 0 at h1; norm_num at h1
end GroundRealizations

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
