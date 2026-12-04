/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger

import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Drift Sobolev Form, Gårding Inequality, and Elliptic Regularity on Closed Manifolds

Develops `Manifold.driftFormH1` on `SobolevH1 I M` for a closed Riemannian manifold `(M, g)`,
proves Gårding inequalities (`exists_garding_dirichletForm_add_driftFormH1`,
`exists_garding_dirichletForm_add_driftFormH1_add_potentialForm`), and proves global `C^∞`
regularity for weak `H¹` solutions of `-Δ u + du(V) + c u = f` (`exists_smooth_of_weak_divDrift`)
and its formal adjoint `-Δ u - du(V) - (div V) u + c u = f` (`exists_smooth_of_weak_divAdjDrift`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix
  RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Drift bilinear form on `H¹(M)` and Gårding inequalities -/

private lemma exists_bound_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (f : M → ℝ) (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, |f x| ≤ C := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨0, le_rfl, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
    exact ⟨|f x₀|, abs_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩

section DriftForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def driftIntegrandC {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (u : C^∞⟮I, M; ℝ⟯) : C(M, ℝ) :=
  ⟨fun x ↦ mvfderiv I u x (V x),
    (u.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hV⟩

private def preDriftOpFun {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V)) :
    PreSobolevH1 I M →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
    (driftIntegrandC hV (PreSobolevH1.ofPreSobolevH1 u))
  map_add' u v := by
    apply Lp.ext
    have hcoe (g : C(M, ℝ)) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) g
    filter_upwards [hcoe _, Lp.coeFn_add (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
      (driftIntegrandC hV (PreSobolevH1.ofPreSobolevH1 u))) _, hcoe _, hcoe _] with x huv hadd hu hv
    rw [huv, hadd, Pi.add_apply, hu, hv]
    simp only [driftIntegrandC, ContinuousMap.coe_mk, map_add, ContMDiffMap.coe_add]
    rw [mvfderiv_add ((PreSobolevH1.ofPreSobolevH1 u).contMDiff.mdifferentiable (by simp) x)
      ((PreSobolevH1.ofPreSobolevH1 v).contMDiff.mdifferentiable (by simp) x), add_apply]
  map_smul' c u := by
    apply Lp.ext
    have hcoe (g : C(M, ℝ)) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) g
    filter_upwards [hcoe _, Lp.coeFn_smul c (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
      (driftIntegrandC hV (PreSobolevH1.ofPreSobolevH1 u))), hcoe _] with x hcu hsm hu
    rw [RingHom.id_apply, hcu, hsm, Pi.smul_apply, hu, smul_eq_mul]
    simp only [driftIntegrandC, ContinuousMap.coe_mk, map_smul, ContMDiffMap.coe_smul]
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

private lemma norm_toLp_driftIntegrandC_le {V : (x : M) → TangentSpace I x}
    (hV : Continuous (T% V)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : M, ‖V x‖ ≤ B)
    (u : C^∞⟮I, M; ℝ⟯) :
    ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (driftIntegrandC hV u)‖ ≤
      B * Real.sqrt (∫ x, ⟪mgradient I u x, mgradient I u x⟫_ℝ ∂riemannianVolume I M) := by
  let gradC : C(M, ℝ) :=
    ⟨fun x ↦ ‖mgradient I u x‖, continuous_norm_mgradient (u.contMDiff.of_le (by simp))⟩
  let gradLp := ContinuousMap.toLp 2 (riemannianVolume I M) ℝ gradC
  have hle_lp : ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (driftIntegrandC hV u)‖ ≤
      ‖B • gradLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hcoe (g : C(M, ℝ)) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) g
    filter_upwards [hcoe _, Lp.coeFn_smul B gradLp, hcoe _] with x hx hsm hg
    rw [hx, hsm, Pi.smul_apply, hg, smul_eq_mul]
    simp only [driftIntegrandC, gradC, ContinuousMap.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hB0 (norm_nonneg _)), ← inner_mgradient_right]
    exact (abs_real_inner_le_norm (V x) (mgradient I u x)).trans
      (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  refine hle_lp.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hB0]
  have hsq : ‖gradLp‖ ^ 2 = ∫ x, ⟪mgradient I u x, mgradient I u x⟫_ℝ ∂riemannianVolume I M := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
    simp only [gradC, ContinuousMap.coe_mk, conj_trivial, real_inner_self_eq_norm_sq, sq]
  exact mul_le_mul_of_nonneg_left (le_of_eq (by rw [← hsq, Real.sqrt_sq (norm_nonneg _)])) hB0

private lemma norm_preDriftOpFun_le {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : M, ‖V x‖ ≤ B) (u : PreSobolevH1 I M) :
    ‖preDriftOpFun hV u‖ ≤ B * ‖u‖ := by
  let u₀ := PreSobolevH1.ofPreSobolevH1 u
  have h2 : Real.sqrt (∫ x, ⟪mgradient I u₀ x, mgradient I u₀ x⟫_ℝ ∂riemannianVolume I M) ≤
      ‖SobolevH1.ofSmooth u₀‖ := by
    rw [← SobolevH1.dirichletForm_ofSmooth, Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, SobolevH1.norm_sq_eq_dirichletForm_add (SobolevH1.ofSmooth u₀) ▸
      le_add_of_nonneg_right (sq_nonneg _)⟩
  have hu_norm : ‖SobolevH1.ofSmooth u₀‖ = ‖u‖ := by
    rw [SobolevH1.ofSmooth_apply, UniformSpace.Completion.norm_coe]
    exact congrArg norm (PreSobolevH1.toPreSobolevH1_ofPreSobolevH1 u)
  exact (norm_toLp_driftIntegrandC_le hV hB0 hB u₀).trans
    (mul_le_mul_of_nonneg_left (h2.trans_eq hu_norm) hB0)

private def preDriftOp {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V)) :
    PreSobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  let hB := exists_bound_continuous (fun x ↦ ‖V x‖)
    ((TauCeti.continuous_norm_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)).comp hV)
  (preDriftOpFun hV).mkContinuous hB.choose
    (norm_preDriftOpFun_le hV hB.choose_spec.1 fun x ↦ by
      simpa only [abs_norm] using hB.choose_spec.2 x)

private def driftDirDerivL {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V)) :
    SobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (preDriftOp hV).fromCompletion

private lemma driftDirDerivL_ofSmooth {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (u : C^∞⟮I, M; ℝ⟯) :
    driftDirDerivL hV (SobolevH1.ofSmooth u) =
      ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (driftIntegrandC hV u) := by
  rw [driftDirDerivL, SobolevH1.ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  simp only [preDriftOp, LinearMap.mkContinuous_apply, preDriftOpFun, LinearMap.coe_mk,
    AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]

variable (I M) in
/-- The **first-order drift bilinear form** on `H¹(M)` along a continuous vector field `V`,
extending `(u, v) ↦ ∫_M du(V) v dV = ∫_M ⟪V, ∇u⟫ v dV` from smooth functions. -/
def driftFormH1 (V : (x : M) → TangentSpace I x) :
    SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  @dite _ (Continuous (T% V)) (Classical.propDecidable _)
    (fun hV ↦ (innerSL ℝ).bilinearComp (driftDirDerivL hV) SobolevH1.toLp) (fun _ ↦ 0)

private lemma driftFormH1_eq_inner {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (w v : SobolevH1 I M) : driftFormH1 I M V w v = ⟪driftDirDerivL hV w, SobolevH1.toLp v⟫_ℝ := by
  rw [driftFormH1]; split_ifs; simp [ContinuousLinearMap.bilinearComp_apply]

/-- Evaluation of `driftFormH1` when the left argument is smooth:
`driftFormH1 I M V (ofSmooth u) v = ∫ x, mvfderiv I u x (V x) * toLp v x dV`. -/
theorem driftFormH1_ofSmooth_left {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (u : C^∞⟮I, M; ℝ⟯) (v : SobolevH1 I M) :
    driftFormH1 I M V (SobolevH1.ofSmooth u) v =
      ∫ x, mvfderiv I u x (V x) * SobolevH1.toLp v x ∂riemannianVolume I M := by
  rw [driftFormH1_eq_inner hV, driftDirDerivL_ofSmooth hV u, real_inner_comm,
    MeasureTheory.L2.inner_toLp_continuousMap]
  simp only [driftIntegrandC, ContinuousMap.coe_mk, conj_trivial]

/-- Evaluation of `driftFormH1` on two smooth functions:
`driftFormH1 I M V (ofSmooth u) (ofSmooth v) = ∫ x, mvfderiv I u x (V x) * v x dV`. -/
@[simp]
theorem driftFormH1_ofSmooth {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (u v : C^∞⟮I, M; ℝ⟯) :
    driftFormH1 I M V (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v) =
      ∫ x, mvfderiv I u x (V x) * v x ∂riemannianVolume I M := by
  rw [driftFormH1_ofSmooth_left hV u (SobolevH1.ofSmooth v)]
  exact integral_congr_ae (by filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq v] with x hx; rw [hx])

/-- Quantitative Cauchy–Schwarz bound for `driftFormH1` in terms of `dirichletForm` and `toLp`. -/
theorem abs_driftFormH1_le {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    {B : ℝ} (hB : ∀ x : M, ‖V x‖ ≤ B) (w v : SobolevH1 I M) :
    |driftFormH1 I M V w v| ≤ B * Real.sqrt (SobolevH1.dirichletForm w w) * ‖SobolevH1.toLp v‖ := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have hv0 : SobolevH1.toLp v = 0 := Lp.ext <| by
      rw [Filter.EventuallyEq, ae_eq_bot.2 (Measure.eq_zero_of_isEmpty _)]
      exact Filter.eventually_bot
    rw [driftFormH1_eq_inner hV, hv0, inner_zero_right, abs_zero, norm_zero, mul_zero]
  · have hB0 : 0 ≤ B := (norm_nonneg (V x₀)).trans (hB x₀)
    have hnorm : ‖driftDirDerivL hV w‖ ≤ B * Real.sqrt (SobolevH1.dirichletForm w w) := by
      induction w using SobolevH1.induction_on with
      | hp =>
        exact isClosed_le (driftDirDerivL hV).continuous.norm (continuous_const.mul
          (Real.continuous_sqrt.comp (SobolevH1.dirichletForm.continuous₂.comp
            (continuous_id.prodMk continuous_id))))
      | h u =>
        rw [driftDirDerivL_ofSmooth hV u, SobolevH1.dirichletForm_ofSmooth]
        exact norm_toLp_driftIntegrandC_le hV hB0 hB u
    rw [driftFormH1_eq_inner hV]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- Weighted Young-type diagonal bound on `driftFormH1`:
`|driftFormH1 I M V w w| ≤ ε * dirichletForm w w + (B ^ 2 / (4 * ε)) * ‖toLp w‖ ^ 2`. -/
theorem abs_driftFormH1_self_le {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    {B : ℝ} (hB : ∀ x : M, ‖V x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) (w : SobolevH1 I M) :
    |driftFormH1 I M V w w| ≤
      ε * SobolevH1.dirichletForm w w + B ^ 2 / (4 * ε) * ‖SobolevH1.toLp w‖ ^ 2 := by
  have hcs := abs_driftFormH1_le hV hB w w
  set d := Real.sqrt (SobolevH1.dirichletForm w w); set l := ‖SobolevH1.toLp w‖
  have hd2 : d ^ 2 = SobolevH1.dirichletForm w w :=
    Real.sq_sqrt (SobolevH1.dirichletForm_self_nonneg w)
  have hyoung : B * d * l ≤ ε * d ^ 2 + B ^ 2 / (4 * ε) * l ^ 2 := by
    rw [← sub_nonneg, show ε * d ^ 2 + B ^ 2 / (4 * ε) * l ^ 2 - B * d * l =
      (2 * ε * d - B * l) ^ 2 / (4 * ε) by field_simp [hε.ne']; ring]
    exact div_nonneg (sq_nonneg _) (by positivity)
  rw [hd2] at hyoung; exact hcs.trans hyoung

/-- **Gårding's inequality for `dirichletForm + driftFormH1`**, matching
`IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding` and
`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`. -/
theorem exists_garding_dirichletForm_add_driftFormH1 {V : (x : M) → TangentSpace I x}
    (hV : Continuous (T% V)) :
    ∃ C₀ β : ℝ, 0 < C₀ ∧ ∀ w : SobolevH1 I M, C₀ * ‖w‖ ^ 2 ≤
      (SobolevH1.dirichletForm (I := I) (M := M) + driftFormH1 I M V) w w +
        β * ‖SobolevH1.toLp w‖ ^ 2 := by
  obtain ⟨B, -, hB⟩ := exists_bound_continuous (fun x ↦ ‖V x‖)
    ((TauCeti.continuous_norm_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)).comp hV)
  refine ⟨1 / 2, 1 / 2 + B ^ 2 / 2, by norm_num, fun w ↦ ?_⟩
  have hdrift := abs_driftFormH1_self_le hV (fun x ↦ by simpa only [abs_norm] using hB x)
    (ε := 1 / 2) (by norm_num) w
  rw [add_apply, add_apply, SobolevH1.norm_sq_eq_dirichletForm_add]
  linarith [neg_abs_le (driftFormH1 I M V w w),
    show B ^ 2 / (4 * (1 / 2 : ℝ)) = B ^ 2 / 2 by ring]

/-- **Gårding's inequality for `dirichletForm + driftFormH1 + potentialForm c`**. -/
theorem exists_garding_dirichletForm_add_driftFormH1_add_potentialForm
    {V : (x : M) → TangentSpace I x} (hV : Continuous (T% V))
    (c : Lp ℝ ∞ (riemannianVolume I M)) :
    ∃ C₀ β : ℝ, 0 < C₀ ∧ ∀ w : SobolevH1 I M, C₀ * ‖w‖ ^ 2 ≤
      (SobolevH1.dirichletForm (I := I) (M := M) + driftFormH1 I M V +
        SobolevH1.potentialForm c) w w + β * ‖SobolevH1.toLp w‖ ^ 2 := by
  obtain ⟨C₀, β, hC₀, hG⟩ := exists_garding_dirichletForm_add_driftFormH1 (I := I) (M := M) hV
  refine ⟨C₀, β + ‖c‖, hC₀, fun w ↦ ?_⟩
  have hneg_pot : -SobolevH1.potentialForm c w w = SobolevH1.potentialForm (-c) w w := by
    simp only [SobolevH1.potentialForm_apply]; rw [← integral_neg]
    exact integral_congr_ae
      (by filter_upwards [Lp.coeFn_neg c] with x hx; rw [hx, Pi.neg_apply]; ring)
  have hpot : -SobolevH1.potentialForm c w w ≤ ‖c‖ * ‖SobolevH1.toLp w‖ ^ 2 :=
    hneg_pot ▸ (SobolevH1.potentialForm_self_le (-c) w).trans_eq (by rw [norm_neg])
  have hw := hG w; simp only [add_apply] at hw ⊢; linarith

section AdjointSmooth

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma integral_mvfderiv_mul_eq_neg_adj {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (T% V)) (u φ : C^∞⟮I, M; ℝ⟯) :
    ∫ x, mvfderiv I u x (V x) * φ x ∂riemannianVolume I M =
      -∫ x, (mvfderiv I φ x (V x) + divergence I V x * φ x) * u x ∂riemannianVolume I M := by
  have hdiv_cont : Continuous (divergence I V) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hV)).continuous
  have hφ_mvf : Continuous (fun x ↦ mvfderiv I φ x (V x)) :=
    (φ.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hV.continuous
  have hibp := integral_mul_divergence (I := I) ((u.contMDiff.mul φ.contMDiff).of_le (by simp))
    (HasCompactSupport.of_compactSpace _) hV
  change ∫ x, u x * φ x * divergence I V x ∂riemannianVolume I M =
    -∫ x, mvfderiv I (fun y ↦ u y * φ y) x (V x) ∂riemannianVolume I M at hibp
  have hpt (x : M) : mvfderiv I (fun y ↦ u y * φ y) x (V x) =
      u x * mvfderiv I φ x (V x) + φ x * mvfderiv I u x (V x) := by
    change (d% (⇑u * ⇑φ) x) (V x) = _
    rw [mvfderiv_mul (u.contMDiff.mdifferentiable (by simp) x)
      (φ.contMDiff.mdifferentiable (by simp) x), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
  have hint1 : Integrable (fun x ↦ φ x * mvfderiv I u x (V x)) (riemannianVolume I M) :=
    ((map_continuous φ).mul (driftIntegrandC hV.continuous u).continuous).integrable_of_compactSpace
  have hint2 : Integrable (fun x ↦ u x * mvfderiv I φ x (V x)) (riemannianVolume I M) :=
    ((map_continuous u).mul hφ_mvf).integrable_of_compactSpace
  have hint3 : Integrable (fun x ↦ u x * φ x * divergence I V x) (riemannianVolume I M) :=
    (((map_continuous u).mul (map_continuous φ)).mul hdiv_cont).integrable_of_compactSpace
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hint2 hint1] at hibp
  have hcalc : -∫ x, (mvfderiv I φ x (V x) + divergence I V x * φ x) * u x ∂riemannianVolume I M =
      -(∫ x, u x * mvfderiv I φ x (V x) ∂riemannianVolume I M +
        ∫ x, (u x * φ x) * divergence I V x ∂riemannianVolume I M) := by
    rw [← integral_add hint2 hint3, ← integral_neg, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ (φ x)), hcalc, hibp]; ring

private lemma integral_mvfderiv_mul_eq_adj {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (T% V)) (φ u : C^∞⟮I, M; ℝ⟯) :
    ∫ x, mvfderiv I φ x (V x) * u x ∂riemannianVolume I M =
      ∫ x, (-mvfderiv I u x (V x) - divergence I V x * u x) * φ x ∂riemannianVolume I M := by
  rw [integral_mvfderiv_mul_eq_neg_adj hV φ u, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Integration by parts for `driftFormH1` against a smooth right argument when `V` is `C¹`:
`driftFormH1 I M V w (ofSmooth φ) =
  -∫ x, toLp w x * (mvfderiv I φ x (V x) + divergence I V x * φ x) dV`. -/
theorem driftFormH1_ofSmooth_right {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (T% V)) (w : SobolevH1 I M) (φ : C^∞⟮I, M; ℝ⟯) :
    driftFormH1 I M V w (SobolevH1.ofSmooth φ) =
      -∫ x, SobolevH1.toLp w x *
        (mvfderiv I φ x (V x) + divergence I V x * φ x) ∂riemannianVolume I M := by
  have hdiv_cont : Continuous (divergence I V) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hV)).continuous
  have hφ_mvf : Continuous (fun x ↦ mvfderiv I φ x (V x)) :=
    (φ.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hV.continuous
  let adjC : C(M, ℝ) := ⟨fun x ↦ mvfderiv I φ x (V x) + divergence I V x * φ x,
    hφ_mvf.add (hdiv_cont.mul (map_continuous φ))⟩
  have heq : driftFormH1 I M V w (SobolevH1.ofSmooth φ) =
      -⟪SobolevH1.toLp w, ContinuousMap.toLp 2 (riemannianVolume I M) ℝ adjC⟫_ℝ := by
    refine SobolevH1.induction_on
      (p := fun w' ↦ driftFormH1 I M V w' (SobolevH1.ofSmooth φ) =
        -⟪SobolevH1.toLp w', ContinuousMap.toLp 2 (riemannianVolume I M) ℝ adjC⟫_ℝ) w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    rw [driftFormH1_ofSmooth hV.continuous u φ, SobolevH1.toLp_ofSmooth, ContinuousMap.inner_toLp]
    simp only [adjC, ContinuousMap.coe_mk, conj_trivial]
    exact integral_mvfderiv_mul_eq_neg_adj hV u φ
  rw [heq, MeasureTheory.L2.inner_toLp_continuousMap]
  simp only [adjC, ContinuousMap.coe_mk, conj_trivial]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

end AdjointSmooth

end DriftForm

/-! ### 2. Coordinate chart reductions and global smooth gluing -/

section ChartDefs

private def modelToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma modelToEuclidean_symm_basisFun (i : Fin (Module.finrank ℝ E)) :
    (modelToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) =
      Module.finBasis ℝ E i := by
  simpa using (congrArg (modelToEuclidean E).symm
    (show modelToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i by simp [modelToEuclidean])).symm

private lemma map_addHaar_modelToEuclidean :
    let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
    (Module.finBasis ℝ E).addHaar.map (modelToEuclidean E) = volume := by
  dsimp only; let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume,
    (Module.finBasis ℝ E).map_addHaar (modelToEuclidean E)]
  congr 1; ext i; simp [modelToEuclidean]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def chartOpen (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ((modelToEuclidean E).symm '' (B : Set _))

private lemma chartOpen_props (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) :
    IsOpen (chartOpen (I := I) p B) ∧ chartOpen (I := I) p B ⊆ (chartAt H p).source ∧
      extChartAt I p '' chartOpen (I := I) p B = (modelToEuclidean E).symm '' (B : Set _) ∧
      modelToEuclidean E ⁻¹' (B : Set _) = (modelToEuclidean E).symm '' (B : Set _) := by
  have hLB : IsOpen ((modelToEuclidean E).symm '' (B : Set _)) :=
    (modelToEuclidean E).symm.toHomeomorph.isOpenMap _ B.isOpen
  have hU_sub : chartOpen (I := I) p B ⊆ (chartAt H p).source := by
    rw [chartOpen, ← extChartAt_source (I := I)]; exact inter_subset_left
  refine ⟨isOpen_extChartAt_preimage' p hLB, hU_sub, ?_, ?_⟩
  · rw [chartOpen, PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2]
    rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ hξ
  · ext y; exact ⟨fun hy ↦ ⟨modelToEuclidean E y, hy, (modelToEuclidean E).symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa using hξ⟩

private lemma chartOpen_mem_self (p : M) {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ₀ : ξ₀ = modelToEuclidean E (extChartAt I p p))
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hmem : ξ₀ ∈ (B : Set _)) :
    p ∈ chartOpen (I := I) p B :=
  ⟨mem_extChartAt_source p, ⟨ξ₀, hmem, by rw [hξ₀, (modelToEuclidean E).symm_apply_apply]⟩⟩

variable [IsManifold I ∞ M]

private lemma exists_chart_lifted_testFunction [T2Space M] (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (φ : 𝓓(B, ℝ)) :
    ∃ Φ : C^∞⟮I, M; ℝ⟯, tsupport Φ ⊆ chartOpen (I := I) p B ∧
      ∀ ξ ∈ (B : Set _), Φ ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) = φ ξ := by
  let L := modelToEuclidean E; let φE : E → ℝ := fun y ↦ φ (L y)
  have hφE_cd : ContDiff ℝ ∞ φE := φ.contDiff.comp L.contDiff
  have hφE_supp_eq : tsupport φE = L.symm '' tsupport (φ : EuclideanSpace ℝ _ → ℝ) := by
    rw [tsupport, show Function.support φE =
        L.toHomeomorph ⁻¹' Function.support (φ : EuclideanSpace ℝ _ → ℝ) from rfl,
      ← L.toHomeomorph.preimage_closure]
    exact Set.ext fun y ↦ ⟨fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa [tsupport] using hξ⟩
  have hφE_comp : HasCompactSupport φE := by
    rw [HasCompactSupport, hφE_supp_eq]; exact φ.hasCompactSupport.isCompact.image L.symm.continuous
  have hφE_sub : tsupport φE ⊆ (extChartAt I p).target := by
    rw [hφE_supp_eq]; rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ (φ.tsupport_subset hξ)
  obtain ⟨Φfun, hΦ_cd, _, hΦ_supp, hΦ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq hφE_cd hφE_comp hφE_sub
  refine ⟨⟨Φfun, hΦ_cd⟩, hΦ_supp.trans ?_,
    fun ξ hξ ↦ by simpa [φE] using hΦ_eq (L.symm ξ) (hB_target ξ hξ)⟩
  rw [hφE_supp_eq]; rintro _ ⟨y, ⟨ξ, hξ, rfl⟩, rfl⟩
  have ht : L.symm ξ ∈ (extChartAt I p).target := hB_target ξ (φ.tsupport_subset hξ)
  refine ⟨(extChartAt I p).map_target ht, ?_⟩
  rw [mem_preimage, (extChartAt I p).right_inv ht]; exact ⟨ξ, φ.tsupport_subset hξ, rfl⟩

private def chartPullbackFn (p : M) (f : M → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  f ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private def chartVectorField (p : M) (V : (x : M) → TangentSpace I x)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (modelToEuclidean E)
    (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V ((modelToEuclidean E).symm ξ))

private lemma chartSymm_contMDiffOn (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm ((modelToEuclidean E).symm ξ)) s :=
  (contMDiffOn_extChartAt_symm p).comp (modelToEuclidean E).symm.contDiff.contMDiff.contMDiffOn hs

private lemma chartVectorField_contDiffOn [I.Boundaryless] (p : M) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartVectorField (I := I) p V) s := by
  have hpull := (hV.contMDiffOn (s := Set.univ)).contDiffOn_mpullback_extChartAt_symm
    (n := (∞ : ℕ∞ω)) (x := p) (by simp)
  rw [preimage_univ, inter_univ, (isOpen_extChartAt_target p).interior_eq] at hpull
  exact (modelToEuclidean E).contDiff.comp_contDiffOn
    (hpull.comp (modelToEuclidean E).symm.contDiff.contDiffOn hs)

private lemma chartPullbackFn_contDiffOn (p : M) (f : C^∞⟮I, M; ℝ⟯)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartPullbackFn (I := I) p f) s :=
  contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn (chartSymm_contMDiffOn (I := I) p hs))

private lemma mvfderiv_inChart [I.Boundaryless] (p : M) (V : (x : M) → TangentSpace I x)
    {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (ht : (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) (u : C^∞⟮I, M; ℝ⟯) :
    mvfderiv I u ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))
        (V ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))) =
      ⟪chartVectorField (I := I) p V ξ, ∇ (chartPullbackFn (I := I) p u) ξ⟫_ℝ := by
  let L := modelToEuclidean E
  have hmv := TauCeti.fderivWithin_chart_apply_mpullbackWithin (I := I) (p := u) (U := V) ht
  rw [I.range_eq_univ, fderivWithin_univ, VectorField.mpullbackWithin_univ] at hmv
  have hwc : DifferentiableAt ℝ (u ∘ (extChartAt I p).symm) (L.symm ξ) :=
    ((contMDiffOn_iff_contDiffOn.1 ((u.contMDiff.of_le (by simp)).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p))).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ht)).differentiableAt one_ne_zero
  have hcomp := (hwc.hasFDerivAt.comp ξ L.symm.hasFDerivAt).fderiv
  rw [real_inner_comm, inner_gradient_left, show chartPullbackFn (I := I) p u =
    (u ∘ (extChartAt I p).symm) ∘ L.symm from rfl, hcomp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, show L.symm (chartVectorField (I := I) p V ξ) =
      VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (L.symm ξ) from
      L.symm_apply_apply _]
  exact hmv.symm

section RiemDefs

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def chartDensity (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private def chartDivCoeff (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartDensity (I := I) p ξ •
    chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private def chartDriftCoeff (p : M) (V : (x : M) → TangentSpace I x)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  chartDensity (I := I) p ξ • chartVectorField (I := I) p V ξ

private def chartDivDriftCoeff (p : M) (V : (x : M) → TangentSpace I x)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    fderiv ℝ (fun ξ' ↦ chartDriftCoeff (I := I) p V ξ' j) ξ
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)

private lemma chartDensity_contDiffOn
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartDensity (I := I) p) s := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  refine contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chartVolumeDensity (I := I) p).comp (chartSymm_contMDiffOn (I := I) p hs)
      fun ξ hξ ↦ ?_)
  simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt I p).map_target (hs hξ)

private lemma chartDriftCoeff_contDiffOn [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V))
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ∀ i, ContDiffOn ℝ ∞ (fun ξ ↦ chartDriftCoeff (I := I) p V ξ i) s := fun i ↦
  (chartDensity_contDiffOn (I := I) p hs).mul
    ((contDiffOn_piLp 2).1 (chartVectorField_contDiffOn (I := I) p hV hs) i)

private lemma chartDivDriftCoeff_contDiffOn [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V))
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hs_open : IsOpen s)
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartDivDriftCoeff (I := I) p V) s :=
  ContDiffOn.sum fun j _ ↦
    ((chartDriftCoeff_contDiffOn (I := I) p hV hs j).fderiv_of_isOpen hs_open
      (by simp)).clm_apply contDiffOn_const

private lemma inner_mgradient_inChart [I.Boundaryless] (p : M) {y : M}
    (hy : y ∈ (extChartAt I p).source) (u v : C^∞⟮I, M; ℝ⟯) :
    let ξ := modelToEuclidean E (extChartAt I p y)
    inner ℝ (mgradient I u y) (mgradient I v y) =
      (∇ (chartPullbackFn (I := I) p v) ξ).ofLp ⬝ᵥ
        ((chartInvGramMatrix (I := I) p y) *ᵥ (∇ (chartPullbackFn (I := I) p u) ξ).ofLp) := by
  intro ξ
  let L := modelToEuclidean E
  have hy_src : y ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  have hsymm_G : (chartInvGramMatrix (I := I) p y)ᵀ = chartInvGramMatrix (I := I) p y := by
    have hG : (chartGramMatrix (I := I) p y)ᵀ = chartGramMatrix (I := I) p y := by
      ext i j; simp only [Matrix.transpose_apply, chartGramMatrix_apply]; exact real_inner_comm _ _
    rw [chartInvGramMatrix_def, Matrix.transpose_nonsing_inv, hG]
  have hcoord (w : C^∞⟮I, M; ℝ⟯) (j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartLocalFrame (I := I) p j y) (mgradient I w y) =
        ∇ (chartPullbackFn (I := I) p w) ξ j := by
    rw [inner_mgradient_right,
      mvfderiv_chartLocalFrame p hy_src (w.contMDiff.mdifferentiable (by simp) y) j]
    have hwc : DifferentiableAt ℝ (w ∘ (extChartAt I p).symm) (extChartAt I p y) :=
      ((contMDiffOn_iff_contDiffOn.1 ((w.contMDiff.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm p))).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hy))).differentiableAt
        one_ne_zero
    have hξeq : L.symm ξ = extChartAt I p y := L.symm_apply_apply _
    have hcomp := ((hξeq ▸ hwc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
    have hgrad : ∇ (chartPullbackFn (I := I) p w) ξ j = fderiv ℝ (chartPullbackFn (I := I) p w) ξ
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) := by
      have h1 : ⟪∇ (chartPullbackFn (I := I) p w) ξ,
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j⟫_ℝ =
          ∇ (chartPullbackFn (I := I) p w) ξ j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad, show chartPullbackFn (I := I) p w = (w ∘ (extChartAt I p).symm) ∘ L.symm from rfl,
      hcomp, ContinuousLinearMap.comp_apply, hξeq]
    exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) j).symm
  conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) p hy_src (mgradient I u y)).2]
  rw [sum_inner]
  simp only [real_inner_smul_left, hcoord u, chartDualFrame_apply, sum_inner,
    real_inner_smul_left, hcoord v, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show chartInvGramMatrix (I := I) p y j k = chartInvGramMatrix (I := I) p y k j from by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm_G k) j]; ring

private lemma chartCoeff_smooth_and_elliptic
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hcl : closedBall ξ₀ r ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) (closedBall ξ₀ r)) ∧
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) (chartDivCoeff (I := I) p) lam Lam := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmem_base : ∀ ξ ∈ closedBall ξ₀ r,
      (extChartAt I p).symm (L.symm ξ) ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    fun ξ hξ ↦ by simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hcl hξ)
  have ha_cd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r) :=
    (chartDensity_contDiffOn (I := I) p hcl).mul (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) p i j).comp
        (chartSymm_contMDiffOn (I := I) p hcl) hmem_base))
  refine ⟨ha_cd, ?_⟩
  have ha_cont : ContinuousOn a (closedBall ξ₀ r) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn
  obtain ⟨M_up, hM_up⟩ := ((isCompact_closedBall ξ₀ r).image_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuous_abs.comp_continuousOn (ha_cd i j).continuousOn)).bddAbove
  have hM_bound (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hξ : ξ ∈ closedBall ξ₀ r)
      (η ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      |η.ofLp ⬝ᵥ (a ξ *ᵥ ζ.ofLp)| ≤ max M_up 1 * ‖η‖ * ‖ζ‖ := by
    have h2 := (matrixBilinearForm (a ξ)).le_opNorm₂ η ζ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((norm_matrixBilinearForm_le_sum_abs (a ξ)).trans ((hM_up ⟨ξ, hξ, rfl⟩).trans
        (le_max_left _ _))) (norm_nonneg η)) (norm_nonneg ζ))
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, max M_up 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_max_right _ _,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    simp [hv0]
  · have hpos_d : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let e0 := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ ⟨0, hpos_d⟩
    let K := closedBall ξ₀ r ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
    let Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
          fun p' ↦ (a p'.1).toQuadraticForm' p'.2.ofLp
    have hQ_cont : ContinuousOn Q K := by
      have hmat : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ matrixBilinearForm (a p'.1)) K :=
        continuous_matrixBilinearForm.comp_continuousOn
          (ha_cont.comp continuousOn_fst fun _ h ↦ h.1)
      exact ((hmat.clm_apply continuousOn_snd).clm_apply continuousOn_snd).congr fun p' _ ↦ by
        simp [Q, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]
    obtain ⟨⟨ξ_min, v_min⟩, hmin_mem, hmin⟩ := ((isCompact_closedBall ξ₀ r).prod
      (isCompact_sphere 0 1)).exists_isMinOn ⟨(ξ₀, e0), mem_closedBall_self hr.le, by simp [e0]⟩
      hQ_cont
    have hlam_pos : 0 < Q (ξ_min, v_min) := by
      let y_min := (extChartAt I p).symm (L.symm ξ_min)
      have hGinv_pd : (chartInvGramMatrix (I := I) p y_min).PosDef := by
        rw [chartInvGramMatrix_def]
        exact (posDef_chartGramMatrix p (hmem_base ξ_min hmin_mem.1)).inv
      have hv_ne' : v_min.ofLp ≠ 0 := fun h0 ↦ by
        have := hmin_mem.2; simp [WithLp.ofLp_injective 2 h0] at this
      have hquad : 0 < v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp) := by
        simpa [star_trivial] using hGinv_pd.dotProduct_mulVec_pos hv_ne'
      have hQeq : Q (ξ_min, v_min) = chartDensity (I := I) p ξ_min *
          (v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp)) := by
        simp [Q, a, chartDivCoeff, chartDensity, L, y_min, Matrix.toQuadraticForm'_apply]
      exact hQeq ▸ mul_pos (chartVolumeDensity_pos p (hmem_base ξ_min hmin_mem.1)) hquad
    refine ⟨min (Q (ξ_min, v_min)) 1, max M_up 1, uniformlyEllipticOn_iff.mpr
      ⟨lt_min hlam_pos one_pos, (min_le_right _ _).trans (le_max_right _ _),
        fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle_min : min (Q (ξ_min, v_min)) 1 ≤ Q (ξ, ‖v‖⁻¹ • v) :=
        (min_le_left _ _).trans (hmin ⟨ball_subset_closedBall hξ, by simp [norm_smul, hvn.ne']⟩)
      have hscale : Q (ξ, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp := by
        simp only [Q, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hvn.ne']
      rw [hscale] at hle_min
      have hmul := mul_le_mul_of_nonneg_right hle_min (sq_nonneg ‖v‖)
      have hcancel : (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp * ‖v‖ ^ 2 =
          (a ξ).toQuadraticForm' v.ofLp := by field_simp [hvn.ne']
      linarith

end RiemDefs

end ChartDefs

section EuclideanHelpers

private lemma energyFormH1_add_three {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hb_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b ξ) (c₁ ξ))
      ⊤ (volume.restrict (B : Set _)))
    (hc_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) 0 (c₂ ξ))
      ⊤ (volume.restrict (B : Set _)))
    (u v : W1p volume B 2) :
    energyFormH1 a b (fun ξ ↦ c₁ ξ + c₂ ξ) u v =
      energyFormH1 a 0 0 u v + energyFormH1 0 b c₁ u v + energyFormH1 0 0 c₂ u v := by
  have h1 := integrable_energyIntegrand_jetField ha_memLp u v
  have h2 := integrable_energyIntegrand_jetField hb_memLp u v
  have h3 := integrable_energyIntegrand_jetField hc_memLp u v
  have h12 : Integrable (fun ξ ↦ energyIntegrand (a ξ) 0 0 (jetField u ξ) (jetField v ξ) +
      energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b ξ) (c₁ ξ) (jetField u ξ) (jetField v ξ))
      (volume.restrict (B : Set _)) := h1.add h2
  rw [energyFormH1_def, energyFormH1_def, energyFormH1_def, energyFormH1_def]
  simp_rw [Pi.zero_apply]
  rw [← integral_add h1 h2, ← integral_add h12 h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply,
    Matrix.zero_mulVec, dotProduct_zero, driftForm_apply, inner_zero_left, zero_mul, massForm_apply]
  ring

private lemma mul_inner_gradient_mul_eq_sum {d : ℕ} (ρ : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) (hφ : DifferentiableAt ℝ φ ξ) (w : ℝ) :
    ρ * (⟪X, ∇ φ ξ⟫_ℝ * w) =
      ∑ j : Fin d, (ρ • X) j * lineDeriv ℝ φ ξ (EuclideanSpace.basisFun (Fin d) ℝ j) * w := by
  let eb := EuclideanSpace.basisFun (Fin d) ℝ
  have hX : X = ∑ j : Fin d, X j • eb j := by
    simpa [eb, EuclideanSpace.basisFun_repr] using (eb.sum_repr X).symm
  have hfd : ⟪X, ∇ φ ξ⟫_ℝ = ∑ j : Fin d, X j * lineDeriv ℝ φ ξ (eb j) := by
    conv_lhs => rw [hX, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_comm, inner_gradient_left, hφ.lineDeriv_eq_fderiv]
  rw [hfd, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [eb]; rw [PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_eq_sum_basisFun {d : ℕ} (b g : EuclideanSpace ℝ (Fin d)) :
    ⟪b, g⟫_ℝ = ∑ j : Fin d, b j * ⟪g, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ := by
  let eb := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : b = ∑ j : Fin d, b j • eb j := by
    simpa [eb, EuclideanSpace.basisFun_repr] using (eb.sum_repr b).symm
  conv_lhs => rw [hb, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_comm]

private lemma continuous_mul_testFunction {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g B) (φ : 𝓓(B, ℝ)) :
    Continuous (fun ξ ↦ g ξ * φ ξ) := by
  rw [continuous_iff_continuousAt]; intro ξ
  by_cases hξB : ξ ∈ (B : Set _)
  · exact (hg.continuousAt (B.isOpen.mem_nhds hξB)).mul φ.continuous.continuousAt
  · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
      ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξB (φ.tsupport_subset h))
      fun ξ' hξ' ↦ by simp [image_eq_zero_of_notMem_tsupport hξ']

private lemma continuous_mul_lineDeriv_testFunction {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g B) (φ : 𝓓(B, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ξ ↦ g ξ * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ v) := by
  have hld : Continuous (fun ξ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ v) :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun ξ ↦
      (φ.contDiff.differentiable (by simp) ξ).lineDeriv_eq_fderiv.symm
  rw [continuous_iff_continuousAt]; intro ξ
  by_cases hξB : ξ ∈ (B : Set _)
  · exact (hg.continuousAt (B.isOpen.mem_nhds hξB)).mul hld.continuousAt
  · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
      ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξB (φ.tsupport_subset h))
      fun ξ' hξ' ↦ by simp [lineDeriv_of_notMem_tsupport hξ']

private lemma chart_adjoint_drift_term_eq {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))} {b_c : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hb_cd : ∀ j : Fin d, ContDiffOn ℝ ∞ (fun ξ ↦ b_c ξ j) B)
    (v : W1p volume B 2) (φ : 𝓓(B, ℝ)) (j : Fin d) :
    ∫ ξ in B, b_c ξ j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ
        (EuclideanSpace.basisFun (Fin d) ℝ j) * W1p.value v ξ =
      ∫ ξ in B, (-(b_c ξ j) *
          ⟪W1p.gradient v ξ, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (EuclideanSpace.basisFun (Fin d) ℝ j) *
          W1p.value v ξ) * φ ξ := by
  let eb := EuclideanSpace.basisFun (Fin d) ℝ
  change ∫ ξ in B, b_c ξ j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
      W1p.value v ξ =
    ∫ ξ in B, (-(b_c ξ j) * ⟪W1p.gradient v ξ, eb j⟫_ℝ -
      fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (eb j) * W1p.value v ξ) * φ ξ
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ b_c ξ j * φ ξ
  have hψ_supp : tsupport ψ ⊆ B := tsupport_mul_subset_right.trans φ.tsupport_subset
  have hψ_comp : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun ξ ↦ by
    by_cases hξB : ξ ∈ (B : Set _)
    · exact ((hb_cd j).contDiffAt (B.isOpen.mem_nhds hξB) |>.of_le (by simp)).mul
        (φ.contDiff.contDiffAt.of_le (by simp))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| Filter.Eventually.mono
        ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξB (φ.tsupport_subset h))
        fun ξ' hξ' ↦ by simp [ψ, image_eq_zero_of_notMem_tsupport hξ']
  obtain ⟨_, hψ_lip⟩ := hψ_cd.lipschitzWith_of_hasCompactSupport hψ_comp one_ne_zero
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (mu := volume) (Omega := B)
    (by norm_num : (2 : ENNReal) ≠ ⊤) v hψ_lip hψ_comp hψ_supp (eb j)
  have hintA := W1p.integrable_lineDeriv_mul_value v hψ_lip hψ_comp (eb j)
  have hderiv_cont := continuous_mul_testFunction
    ((((hb_cd j).of_le (by simp)).continuousOn_fderiv_of_isOpen B.isOpen le_rfl).clm_apply
      (continuousOn_const (c := eb j))) φ
  have hintC : Integrable (fun ξ ↦ fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (eb j) * φ ξ *
      W1p.value v ξ) (volume.restrict (B : Set _)) :=
    (((hderiv_cont.memLp_of_hasCompactSupport (p := 2)
      φ.hasCompactSupport.mul_left).restrict _).integrable_mul (Lp.memLp (W1p.value v))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hneg_int : Integrable (fun ξ ↦ -(ψ ξ * ⟪W1p.gradient v ξ, eb j⟫_ℝ))
      (volume.restrict (B : Set _)) :=
    (W1p.integrable_mul_inner_gradient v hψ_cd.continuous hψ_comp (eb j)).neg
  have hae_eq : (fun ξ ↦ b_c ξ j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
        W1p.value v ξ) =ᵐ[volume.restrict (B : Set _)]
      fun ξ ↦ lineDeriv ℝ ψ ξ (eb j) * W1p.value v ξ -
        fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (eb j) * φ ξ * W1p.value v ξ := by
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with ξ hξ
    have hdb := ((hb_cd j).differentiableOn (by simp) ξ hξ).differentiableAt (B.isOpen.mem_nhds hξ)
    have hdφ := φ.contDiff.differentiable (by simp) ξ
    have hmul : ψ = (fun ξ' ↦ b_c ξ' j) * (φ : EuclideanSpace ℝ (Fin d) → ℝ) := rfl
    rw [hmul, (hdb.mul hdφ).lineDeriv_eq_fderiv, fderiv_mul hdb hdφ, hdφ.lineDeriv_eq_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae_eq, integral_sub hintA hintC, hibp, ← integral_neg,
    ← integral_sub hneg_int hintC]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [ψ]; ring)

private lemma chart_adjoint_drift_ptwise_eq {d : ℕ} (b g : EuclideanSpace ℝ (Fin d))
    (db : Fin d → ℝ) (w φ : ℝ) (gφ : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, (-(b j) * ⟪g, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ - db j * w) * φ) =
      energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (-b) (-∑ j : Fin d, db j)
        (w, g) (φ, gφ) := by
  simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.zero_mulVec, dotProduct_zero,
    driftForm_apply, massForm_apply, inner_neg_left, neg_mul, zero_add]
  rw [inner_eq_sum_basisFun b g, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma chart_adjoint_drift_euclidean_eq {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {b_c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_cd : ∀ j : Fin d, ContDiffOn ℝ ∞ (fun ξ ↦ b_c ξ j) B)
    (v : W1p volume B 2) (φ : 𝓓(B, ℝ)) :
    ∫ ξ in B, ∑ j : Fin d, b_c ξ j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ
          (EuclideanSpace.basisFun (Fin d) ℝ j) * W1p.value v ξ =
      energyFormH1 0 (-b_c) (fun ξ ↦ -∑ j : Fin d, fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ
          (EuclideanSpace.basisFun (Fin d) ℝ j)) v (W1p.ofTestFunctionₗ volume B 2 φ) := by
  let eb := EuclideanSpace.basisFun (Fin d) ℝ
  have hint_prod (j : Fin d) : Integrable (fun ξ ↦ b_c ξ j *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) * W1p.value v ξ)
      (volume.restrict (B : Set _)) := by
    have hcont := continuous_mul_lineDeriv_testFunction (hb_cd j).continuousOn φ (eb j)
    have hcomp : HasCompactSupport (fun ξ ↦ b_c ξ j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j)) :=
      φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun ξ hξ ↦ by
          by_contra hnot; exact hξ (by simp [lineDeriv_of_notMem_tsupport hnot]))
          (isClosed_tsupport _))
    exact ((hcont.memLp_of_hasCompactSupport (p := 2) hcomp).restrict _).integrable_mul
      (Lp.memLp (W1p.value v))
  have hint_rhs (j : Fin d) : Integrable (fun ξ ↦ (-(b_c ξ j) * ⟪W1p.gradient v ξ, eb j⟫_ℝ -
      fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (eb j) * W1p.value v ξ) * φ ξ)
      (volume.restrict (B : Set _)) := by
    have h1 := W1p.integrable_mul_inner_gradient v
      (continuous_mul_testFunction (hb_cd j).continuousOn.neg φ) φ.hasCompactSupport.mul_left (eb j)
    have hderiv_cont := continuous_mul_testFunction
      ((((hb_cd j).of_le (by simp)).continuousOn_fderiv_of_isOpen B.isOpen le_rfl).clm_apply
        (continuousOn_const (c := eb j))) φ
    have h2 := ((hderiv_cont.memLp_of_hasCompactSupport (p := 2)
      φ.hasCompactSupport.mul_left).restrict _).integrable_mul (Lp.memLp (W1p.value v))
    exact (h1.sub h2).congr (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring)
  rw [integral_finsetSum _ fun j _ ↦ hint_prod j,
    Finset.sum_congr rfl (fun j _ ↦ chart_adjoint_drift_term_eq hb_cd v φ j),
    ← integral_finsetSum _ fun j _ ↦ hint_rhs j, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with ξ hφv _
  simp only [jetField_apply, hφv]
  exact chart_adjoint_drift_ptwise_eq (b_c ξ) (W1p.gradient v ξ)
    (fun j ↦ fderiv ℝ (fun ξ' ↦ b_c ξ' j) ξ (eb j)) (W1p.value v ξ) (φ ξ) _

end EuclideanHelpers

section ChartReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private lemma setIntegral_chartOpen_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (g : M → ℝ) :
    ∫ x in chartOpen (I := I) p B, g x ∂riemannianVolume I M =
      ∫ ξ in B, chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  rw [setIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet g, hU_img, ← hL_preimg]
  have hmeasL : MeasurableEmbedding (modelToEuclidean E) :=
    (modelToEuclidean E).toHomeomorph.measurableEmbedding
  have hchg := hmeasL.setIntegral_map (μ := (Module.finBasis ℝ E).addHaar)
    (fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ) (B : Set _)
  rw [map_addHaar_modelToEuclidean (E := E)] at hchg; rw [hchg]
  exact setIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
    fun y _ ↦ by simp [chartDensity, chartPullbackFn, smul_eq_mul]

private lemma chart_dirichletForm_eq (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯,
      W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p u0))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
      energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hclosed : IsClosed {w' : SobolevH1 I M |
      SobolevH1.dirichletForm w' (SobolevH1.ofSmooth Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)} :=
    isClosed_eq ((SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth Φ)).continuous)
      (((energyFormH1L ha_memLp).flip (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous
  have hmain : SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
      energyFormH1L ha_memLp (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
    refine SobolevH1.induction_on
      (p := fun w' ↦ SobolevH1.dirichletForm w' (SobolevH1.ofSmooth Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)) w hclosed fun u0 ↦ ?_
    simp only [energyFormH1L_apply, SobolevH1.dirichletForm_ofSmooth]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B)
      fun x hx ↦ by
        rw [mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1
          fun h ↦ hx (hΦ_supp_U h)).mvfderiv_eq.trans mvfderiv_zero), inner_zero_right],
      setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
    have hφ_grad : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
      W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
    have hgrad_Φ : ∀ ξ ∈ (B : Set _), ∇ (chartPullbackFn (I := I) p Φ) ξ =
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ := fun ξ hξ ↦ by
      have hev : chartPullbackFn (I := I) p Φ =ᶠ[𝓝 ξ] (φ : EuclideanSpace ℝ _ → ℝ) :=
        Filter.eventually_of_mem (B.isOpen.mem_nhds hξ) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
      rw [gradient, gradient, hev.fderiv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hTB_grad u0, hφ_grad, ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hgφ hξB
    have ht : (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target := hB_target ξ hξB
    have hinner := inner_mgradient_inChart (I := I) p ((extChartAt I p).map_target ht) u0 Φ
    dsimp only at hinner
    rw [(extChartAt I p).right_inv ht, (modelToEuclidean E).apply_symm_apply] at hinner
    dsimp only [chartPullbackFn]; rw [hinner, hgrad_Φ ξ hξB]
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgu, hgφ]
    dsimp only [chartDivCoeff]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [energyFormH1L_apply] at hmain; exact hmain

private lemma chart_driftFormH1_ofSmooth_eq (V : (x : M) → TangentSpace I x)
    (hV : Continuous (T% V)) (u0 : C^∞⟮I, M; ℝ⟯) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u' : C^∞⟮I, M; ℝ⟯,
      W1p.gradient (TB (SobolevH1.ofSmooth u')) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p u'))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    driftFormH1 I M V (SobolevH1.ofSmooth u0) (SobolevH1.ofSmooth Φ) =
      energyFormH1 0 (chartDriftCoeff (I := I) p V) 0 (TB (SobolevH1.ofSmooth u0))
        (W1p.ofTestFunctionₗ volume B 2 φ) := by
  rw [driftFormH1_ofSmooth hV u0 Φ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B) fun x hx ↦
      by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp_U h), mul_zero],
    setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hTB_grad u0, W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
    ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hφv hξB
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply, Pi.zero_apply,
    Matrix.zero_mulVec, dotProduct_zero, driftForm_apply, massForm_apply, zero_mul, zero_add,
    add_zero, hgu, hφv, chartDriftCoeff, real_inner_smul_left]
  dsimp only [chartPullbackFn]
  rw [mvfderiv_inChart (I := I) p V (hB_target ξ hξB) u0, show Φ _ = _ from hΦ_on_B ξ hξB,
    mul_assoc]

private lemma chart_driftFormH1_eq (V : (x : M) → TangentSpace I x) (hV : Continuous (T% V))
    (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯,
      W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p u0))
    (hb_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix _ _ ℝ)
      (chartDriftCoeff (I := I) p V ξ) 0) ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    driftFormH1 I M V w (SobolevH1.ofSmooth Φ) =
      energyFormH1 0 (chartDriftCoeff (I := I) p V) 0 (TB w)
        (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hclosed : IsClosed {w' : SobolevH1 I M |
      driftFormH1 I M V w' (SobolevH1.ofSmooth Φ) =
        energyFormH1L hb_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)} :=
    isClosed_eq ((driftFormH1 I M V).flip (SobolevH1.ofSmooth Φ)).continuous
      (((energyFormH1L hb_memLp).flip (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous
  refine (SobolevH1.induction_on (p := fun w' ↦ driftFormH1 I M V w' (SobolevH1.ofSmooth Φ) =
      energyFormH1L hb_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)) w hclosed fun u0 ↦
    (chart_driftFormH1_ofSmooth_eq V hV u0 p B hB_target TB hTB_grad φ Φ hΦ_supp_U hΦ_on_B).trans
      (energyFormH1L_apply hb_memLp _ _).symm).trans (energyFormH1L_apply hb_memLp _ _)

omit [I.Boundaryless] in
private lemma chart_massForm_eq (c : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (SobolevH1.toLp w))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    ∫ x, c x * SobolevH1.toLp w x * Φ x ∂riemannianVolume I M =
      energyFormH1 0 0 (fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)
        (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B) fun x hx ↦
      by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp_U h), mul_zero],
    setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hTB_val, W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
    ae_restrict_mem B.isOpen.measurableSet] with ξ hval hφv hξB
  dsimp only [chartPullbackFn]
  rw [show Φ _ = _ from hΦ_on_B ξ hξB, show SobolevH1.toLp w _ = _ from hval.symm]
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply, Pi.zero_apply,
    Matrix.zero_mulVec, dotProduct_zero, driftForm_apply, inner_zero_left, zero_mul, massForm_apply,
    zero_add, hφv, mul_assoc]

omit [I.Boundaryless] in
private lemma chart_rhs_eq (f : C^∞⟮I, M; ℝ⟯) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    ∫ x, f x * Φ x ∂riemannianVolume I M =
      ∫ ξ in B, (chartDensity (I := I) p ξ * chartPullbackFn (I := I) p f ξ) * φ ξ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B) fun x hx ↦
      by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp_U h), mul_zero],
    setIntegral_chartOpen_eq (I := I) p B hB_target]
  exact integral_congr_ae <| Filter.Eventually.mono (ae_restrict_mem B.isOpen.measurableSet) fun ξ
    hξB ↦ by dsimp only [chartPullbackFn]; rw [show Φ _ = _ from hΦ_on_B ξ hξB, mul_assoc]

omit [I.Boundaryless] in
private lemma transport_local_ae_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2) (w : SobolevH1 I M)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (SobolevH1.toLp w))
    (gp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hgp_cd : ContDiffOn ℝ ∞ gp B)
    (hgp_ae : (W1p.value (TB w) : _ → ℝ) =ᵐ[volume.restrict (B : Set _)] gp) :
    ∃ up : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ up (chartOpen (I := I) p B) ∧
      SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (chartOpen (I := I) p B)] up := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  let L := modelToEuclidean E; let U : Set M := chartOpen (I := I) p B
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  let up : M → ℝ := fun x ↦ gp (L (extChartAt I p x))
  have hup_cd : ContMDiffOn I 𝓘(ℝ) ∞ up U :=
    hgp_cd.contMDiffOn.comp
      (L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I) (x := p)).mono
        hU_src))
      fun x hx ↦ by
        obtain ⟨ξ, hξ, hEq⟩ := hx.2
        change L (extChartAt I p x) ∈ (B : Set _); rw [← hEq, L.apply_symm_apply]; exact hξ
  refine ⟨up, hup_cd, ?_⟩
  have hae_B : ∀ᵐ ξ ∂volume.restrict (B : Set _),
      |SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) - gp ξ| = 0 := by
    filter_upwards [hTB_val, hgp_ae] with ξ h1 h2
    change |chartPullbackFn (I := I) p (SobolevH1.toLp w) ξ - gp ξ| = 0
    rw [← h1, h2, sub_self, abs_zero]
  let err : M → ℝ := fun x ↦ |SobolevH1.toLp w x - up x|
  have hlint_zero : ∫⁻ x in U, ENNReal.ofReal (err x) ∂riemannianVolume I M = 0 := by
    rw [setLIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet, hU_img, ← hL_preimg]
    have hmeasL : MeasurableEmbedding (L : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      L.toHomeomorph.measurableEmbedding
    have hchg : ∫⁻ ξ in (B : Set _), ENNReal.ofReal (chartDensity (I := I) p ξ) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm ξ))) ∂volume =
        ∫⁻ y in L ⁻¹' (B : Set _), ENNReal.ofReal (chartDensity (I := I) p (L y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm (L y))))
          ∂(Module.finBasis ℝ E).addHaar := by
      rw [← map_addHaar_modelToEuclidean (E := E),
        Measure.restrict_map hmeasL.measurable B.isOpen.measurableSet, hmeasL.lintegral_map]
    rw [setLIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
        (f := fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm y)))
        (g := fun y ↦ ENNReal.ofReal (chartDensity (I := I) p (L y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm (L y)))))
        fun y _ ↦ by simp [chartDensity, L], ← hchg,
      lintegral_congr_ae (f := fun ξ ↦ ENNReal.ofReal (chartDensity (I := I) p ξ) *
        ENNReal.ofReal (err ((extChartAt I p).symm (L.symm ξ)))) (g := fun _ ↦ 0) (by
        filter_upwards [hae_B, ae_restrict_mem B.isOpen.measurableSet] with ξ hξ hξB
        have hup_eq : up ((extChartAt I p).symm (L.symm ξ)) = gp ξ := by
          dsimp only [up]; rw [(extChartAt I p).right_inv (hB_target ξ hξB), L.apply_symm_apply]
        change ENNReal.ofReal (chartDensity (I := I) p ξ) *
          ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) -
            up ((extChartAt I p).symm (L.symm ξ))| = 0
        rw [hup_eq, hξ, ENNReal.ofReal_zero, mul_zero]), lintegral_zero]
  have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (err x))
      ((riemannianVolume I M).restrict U) :=
    (((Lp.aestronglyMeasurable (SobolevH1.toLp w)).aemeasurable.restrict.sub
      (hup_cd.continuousOn.aemeasurable hU_open.measurableSet)).norm).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' haemeas).mp hlint_zero] with x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hx))

private lemma exists_smooth_of_locally_smooth [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (w : SobolevH1 I M)
    (hloc : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ up : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ up U ∧
        SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] up) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      SobolevH1.ofSmooth u = w ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
  choose U hU_open hpU up hup_cd hup_ae using hloc
  have hagree : ∀ p q : M, ∀ x ∈ U p ∩ U q, up p x = up q x := by
    intro p q x hx
    have hae : up p =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] up q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hup_ae p),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hup_ae q)] with y hp hq
      exact hp.symm.trans hq
    by_contra hne
    let W0 := (U p ∩ U q) ∩ (fun y ↦ |up p y - up q y|) ⁻¹' Ioi 0
    have hW0_open : IsOpen W0 := (continuous_abs.comp_continuousOn
      (((hup_cd p).continuousOn.mono inter_subset_left).sub
        ((hup_cd q).continuousOn.mono inter_subset_right))).isOpen_inter_preimage
          ((hU_open p).inter (hU_open q)) isOpen_Ioi
    have hzero_W0 : riemannianVolume I M W0 = 0 := by
      have : ∀ᵐ y ∂(riemannianVolume I M).restrict W0, False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
          ae_restrict_mem hW0_open.measurableSet] with y hy hyW
        exact lt_irrefl (0 : ℝ) (by simpa [hy] using (hyW.2 : 0 < |up p y - up q y|))
      rw [ae_iff] at this
      rwa [show ({y : M | ¬False} : Set M) = univ from by ext y; simp,
        Measure.restrict_apply_univ] at this
    exact (hW0_open.measure_pos _ ⟨x, hx, abs_pos.mpr (sub_ne_zero.mpr hne)⟩).ne' hzero_W0
  let ufun : M → ℝ := fun x ↦ up x x
  have hufun_eq : ∀ p : M, ∀ x ∈ U p, ufun x = up p x := fun p x hx ↦ hagree x p x ⟨hpU x, hx⟩
  let u : C^∞⟮I, M; ℝ⟯ := ⟨ufun, fun x ↦ ((hup_cd x).contMDiffAt
    ((hU_open x).mem_nhds (hpU x))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU_open x).mem_nhds (hpU x)) (hufun_eq x))⟩
  have hu_ae : SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
    refine ae_iff.2 (le_antisymm ?_ bot_le)
    have hsub : {x | SobolevH1.toLp w x ≠ u x} ⊆
        ⋃ p ∈ t, (U p ∩ {x | SobolevH1.toLp w x ≠ u x}) := fun x hx ↦
      let ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x)); mem_iUnion₂.2 ⟨p, hp, hxp, hx⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (le_of_eq (Finset.sum_eq_zero fun p hp ↦ ?_)))
    have h0 := ae_iff.1 (by
      filter_upwards [hup_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
      rw [hx, ← hufun_eq p x hxU]; rfl :
        SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p)] u)
    rwa [Measure.restrict_apply' (hU_open p).measurableSet, inter_comm] at h0
  exact ⟨u, SobolevH1.toLp_injective <| Lp.ext <|
    (SobolevH1.toLp_ofSmooth_ae_eq u).trans hu_ae.symm, hu_ae⟩

private lemma chart_driftFormH1_lhs_eq {V : (x : M) → TangentSpace I x}
    (hV : Continuous (T% V)) (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (SobolevH1.toLp w))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    driftFormH1 I M V (SobolevH1.ofSmooth Φ) w =
      ∫ ξ in B, ∑ j : Fin (Module.finrank ℝ E), chartDriftCoeff (I := I) p V ξ j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) *
        W1p.value (TB w) ξ := by
  rw [driftFormH1_ofSmooth_left hV Φ w,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B) fun x hx ↦ by
      rw [(notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hΦ_supp_U h)).mvfderiv_eq.trans
        mvfderiv_zero, zero_apply, zero_mul],
    setIntegral_chartOpen_eq (I := I) p B hB_target]
  refine integral_congr_ae ?_
  filter_upwards [hTB_val, ae_restrict_mem B.isOpen.measurableSet] with ξ hval hξB
  have hgrad_Φ : ∇ (chartPullbackFn (I := I) p Φ) ξ =
      ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ := by
    have hev : chartPullbackFn (I := I) p Φ =ᶠ[𝓝 ξ] (φ : EuclideanSpace ℝ _ → ℝ) :=
      Filter.eventually_of_mem (B.isOpen.mem_nhds hξB) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
    rw [gradient, gradient, hev.fderiv_eq]
  dsimp only [chartPullbackFn]
  rw [mvfderiv_inChart (I := I) p V (hB_target ξ hξB) Φ, hgrad_Φ,
    show SobolevH1.toLp w _ = _ from hval.symm]
  exact mul_inner_gradient_mul_eq_sum (chartDensity (I := I) p ξ)
    (chartVectorField (I := I) p V ξ) ξ (φ.contDiff.differentiable (by simp) ξ)
    (W1p.value (TB w) ξ)

private lemma chart_adjoint_drift_eq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (V : (x : M) → TangentSpace I x) (hV : ContMDiff I I.tangent ∞ (T% V))
    (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (SobolevH1.toLp w))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    driftFormH1 I M V (SobolevH1.ofSmooth Φ) w =
      energyFormH1 0 (-chartDriftCoeff (I := I) p V) (-chartDivDriftCoeff (I := I) p V)
        (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  rw [chart_driftFormH1_lhs_eq hV.continuous w p B hB_target TB hTB_val φ Φ hΦ_supp_U hΦ_on_B]
  exact chart_adjoint_drift_euclidean_eq
    (chartDriftCoeff_contDiffOn (I := I) p hV (s := (B : Set _)) fun _ h ↦ hB_target _ h)
    (TB w) φ

end ChartReduction

/-! ### 3. Global smooth elliptic regularity for drift and adjoint-drift equations -/

section GlobalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma eq_zero_of_weak_residual (r₁ r₂ r₃ f : M → ℝ)
    (hc₁ : Continuous r₁) (hc₂ : Continuous r₂) (hc₃ : Continuous r₃) (hc₄ : Continuous f)
    (hr_cd : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ r₁ y + r₂ y + r₃ y - f y))
    (hint : ∀ φ : C^∞⟮I, M; ℝ⟯,
      ∫ y, r₁ y * φ y ∂riemannianVolume I M + ∫ y, r₂ y * φ y ∂riemannianVolume I M +
        ∫ y, r₃ y * φ y ∂riemannianVolume I M = ∫ y, f y * φ y ∂riemannianVolume I M)
    (x : M) : r₁ x + r₂ x + r₃ x = f x := by
  let rfun : M → ℝ := fun y ↦ r₁ y + r₂ y + r₃ y - f y; let rmap : C^∞⟮I, M; ℝ⟯ := ⟨rfun, hr_cd⟩
  have hint_zero : ∀ φ : C^∞⟮I, M; ℝ⟯, ∫ y, rfun y * φ y ∂riemannianVolume I M = 0 := fun φ ↦ by
    have hint' {g : M → ℝ} (hg : Continuous g) :
        Integrable (fun y ↦ g y * φ y) (riemannianVolume I M) :=
      (hg.mul (map_continuous φ)).integrable_of_compactSpace
    have h12 : Integrable (fun y ↦ r₁ y * φ y + r₂ y * φ y) (riemannianVolume I M) :=
      (hint' hc₁).add (hint' hc₂)
    have h123 : Integrable (fun y ↦ r₁ y * φ y + r₂ y * φ y + r₃ y * φ y)
        (riemannianVolume I M) := h12.add (hint' hc₃)
    rw [show (fun y ↦ rfun y * φ y) = fun y ↦ (r₁ y * φ y + r₂ y * φ y + r₃ y * φ y) - f y * φ y
        from funext fun y ↦ by dsimp only [rfun]; ring,
      integral_sub h123 (hint' hc₄), integral_add h12 (hint' hc₃),
      integral_add (hint' hc₁) (hint' hc₂), hint φ, sub_self]
  have hr_sq : ∫ y, rfun y ^ 2 ∂riemannianVolume I M = 0 := by
    simpa only [sq, rmap, ContMDiffMap.coeFn_mk] using hint_zero rmap
  have hr_ae : (fun y ↦ rfun y ^ 2) =ᵐ[riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _)
      ((hr_cd.continuous.pow 2).integrable_of_compactSpace)).mp hr_sq
  have h0 : rfun x = 0 := sq_eq_zero_iff.mp
    (congrFun (((hr_cd.continuous.pow 2).ae_eq_iff_eq _ continuous_zero).mp hr_ae) x)
  dsimp only [rfun] at h0; linarith

private lemma integral_mgradient_mul_eq_neg_laplaceBeltrami (u φ : C^∞⟮I, M; ℝ⟯) :
    ∫ y, ⟪mgradient I u y, mgradient I φ y⟫_ℝ ∂riemannianVolume I M =
      ∫ y, (-laplaceBeltrami I u y) * φ y ∂riemannianVolume I M := by
  have hgreen := integral_mul_laplaceBeltrami (φ.contMDiff.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (u.contMDiff.of_le (by simp))
  rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦ real_inner_comm _ _),
    neg_eq_iff_eq_neg.mp hgreen.symm, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)

private lemma energyFormH1_eq_integral_w1p0_of_testFunction {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c f : EuclideanSpace ℝ (Fin d) → ℝ} (u : W1p volume B 2)
    (habc : MemLp (fun ξ ↦ energyIntegrand (a ξ) (b ξ) (c ξ)) ⊤ (volume.restrict (B : Set _)))
    (hf : MemLp f 2 (volume.restrict (B : Set _)))
    (hφ : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a b c u (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, f ξ * φ ξ)
    (v : W1p0 volume B 2) :
    energyFormH1 a b c u (v : W1p volume B 2) =
      ∫ ξ in B, f ξ * W1p.value (v : W1p volume B 2) ξ := by
  let f_lp := hf.toLp f
  have hclosed : IsClosed {v : W1p volume B 2 | energyFormH1L habc u v = ⟪f_lp, W1p.valueL v⟫_ℝ} :=
    isClosed_eq (energyFormH1L habc u).continuous ((innerSL ℝ f_lp).comp W1p.valueL).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ by
    rw [Set.mem_ofPred_eq, energyFormH1L_apply, hφ φ, W1p.valueL_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with ξ h1 h2
    have h1' : f_lp ξ = f ξ := h1; rw [RCLike.inner_apply, conj_trivial, h1', h2, mul_comm]
  have hv : energyFormH1L habc u (v : W1p volume B 2) =
      ⟪f_lp, W1p.valueL (v : W1p volume B 2)⟫_ℝ := @hmem (v : W1p volume B 2) v.2
  rw [← energyFormH1L_apply habc, hv, W1p.valueL_apply, L2.inner_def]
  refine integral_congr_ae <| Filter.Eventually.mono hf.coeFn_toLp fun ξ (h1 : f_lp ξ = f ξ) ↦
    by dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, mul_comm]

private lemma exists_smooth_of_chart_weak (w : SobolevH1 I M) (c f : C^∞⟮I, M; ℝ⟯)
    (b : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (c₀ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hb_cd : ∀ p : M, ∀ s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen s → s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target →
      ∀ i, ContDiffOn ℝ ∞ (fun ξ ↦ b p ξ i) s)
    (hc₀_cd : ∀ p : M, ∀ s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen s → s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target →
      ContDiffOn ℝ ∞ (c₀ p) s)
    (hweak : ∀ (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (_hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
      (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
      (_hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯, W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[
        volume.restrict (B : Set _)] ∇ (chartPullbackFn (I := I) p u0))
      (_hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
        chartPullbackFn (I := I) p (SobolevH1.toLp w))
      (_ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0) ⊤
        (volume.restrict (B : Set _)))
      (_hb_memLp : MemLp (fun ξ ↦ energyIntegrand
        (0 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) (b p ξ) (c₀ p ξ))
        ⊤ (volume.restrict (B : Set _)))
      (_hc_memLp : MemLp (fun ξ ↦ energyIntegrand
        (0 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) 0
        (chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)) ⊤
        (volume.restrict (B : Set _)))
      (φ : 𝓓(B, ℝ)),
      energyFormH1 (chartDivCoeff (I := I) p) (b p)
          (fun ξ ↦ c₀ p ξ + chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)
          (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in B, (chartDensity (I := I) p ξ * chartPullbackFn (I := I) p f ξ) * φ ξ) :
    ∃ u : C^∞⟮I, M; ℝ⟯, SobolevH1.ofSmooth u = w ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
  refine exists_smooth_of_locally_smooth w fun p ↦ ?_
  let L := modelToEuclidean E
  obtain ⟨Ω, hpΩ, hΩt, T, hT_smooth, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨r, hr, hclΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let ξ₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ (r / 2), isOpen_ball⟩
  have hB_sub_r : (B : Set _) ⊆ ball ξ₀ r := ball_subset_ball (half_le_self hr.le)
  have hB_cl_ball : closure (B : Set _) ⊆ ball ξ₀ r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hBcl := hB_cl_ball.trans ball_subset_closedBall
  have hBΩ : B ≤ Ω := fun _ hξ ↦ hclΩ ((hB_sub_r.trans ball_subset_closedBall) hξ)
  have hcl_target : closedBall ξ₀ r ⊆ L.symm ⁻¹' (extChartAt I p).target := fun _ hξ ↦ hΩt (hclΩ hξ)
  have hball_target := ball_subset_closedBall.trans hcl_target
  have hB_target : ∀ ξ ∈ (B : Set _), L.symm ξ ∈ (extChartAt I p).target :=
    fun _ hξ ↦ hball_target (hB_sub_r hξ)
  let TB : SobolevH1 I M →L[ℝ] W1p volume B 2 := (W1p.restrictL hBΩ).comp T
  obtain ⟨ha_cd, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) p hr hcl_target
  have hρc_cd := chartDensity_contDiffOn (I := I) p hcl_target
  have hb_cd_ball := hb_cd p (ball ξ₀ r) isOpen_ball hball_target
  have hc₀_cd_ball := hc₀_cd p (ball ξ₀ r) isOpen_ball hball_target
  have hcc_cd := chartPullbackFn_contDiffOn (I := I) p c hcl_target
  have hfc_cd := chartPullbackFn_contDiffOn (I := I) p f hcl_target
  have hB_cpt : IsCompact (closure (B : Set _)) :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl
  have ha_cont : ContinuousOn (chartDivCoeff (I := I) p) (closure (B : Set _)) :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn).mono hBcl
  have hb_cont : ContinuousOn (b p) (closure (B : Set _)) :=
    ((contDiffOn_piLp 2).2 hb_cd_ball).continuousOn.mono hB_cl_ball
  have hc₀_cont : ContinuousOn (c₀ p) (closure (B : Set _)) :=
    hc₀_cd_ball.continuousOn.mono hB_cl_ball
  have hcc_cont : ContinuousOn (fun ξ ↦ chartDensity (I := I) p ξ *
      chartPullbackFn (I := I) p c ξ) (closure (B : Set _)) :=
    (hρc_cd.continuousOn.mul hcc_cd.continuousOn).mono hBcl
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont continuousOn_const continuousOn_const
  have hb_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix _ _ ℝ) (b p ξ) (c₀ p ξ)) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt continuousOn_const hb_cont hc₀_cont
  have hc_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix _ _ ℝ) 0
      (chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt continuousOn_const continuousOn_const hcc_cont
  have habc_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) (b p ξ)
      (c₀ p ξ + chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont hb_cont (hc₀_cont.add hcc_cont)
  have hTB_val := (W1p.value_restrictL_ae hBΩ (T w)).trans
    (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_val w))
  have hTB_grad (u0 : C^∞⟮I, M; ℝ⟯) := (W1p.gradient_restrictL_ae hBΩ
    (T (SobolevH1.ofSmooth u0))).trans (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_smooth u0).2)
  let fB := fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p f ξ
  have hfB_memLp : MemLp fB 2 (volume.restrict (B : Set _)) :=
    ((hρc_cd.continuousOn.mul hfc_cd.continuousOn).mono hBcl).memLp_restrict_of_subset_isCompact
      hB_cpt B.isOpen.measurableSet subset_closure 2
  have hweak_w1p0 := energyFormH1_eq_integral_w1p0_of_testFunction (TB w) habc_memLp hfB_memLp
    (hweak p B hB_target TB hTB_grad hTB_val ha_memLp hb_memLp hc_memLp)
  obtain ⟨gp, hgp_cd, hgp_ae⟩ := (ha_ell.mono_set hB_sub_r).exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ (ha_cd i j).mono (hB_sub_r.trans ball_subset_closedBall))
    (((contDiffOn_piLp 2).2 hb_cd_ball).mono hB_sub_r) ((hc₀_cd_ball.mono hB_sub_r).add
      ((hρc_cd.mul hcc_cd).mono (hB_sub_r.trans ball_subset_closedBall))) (fun x hx ↦ by
      obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (B.isOpen.mem_nhds hx)
      exact ⟨⟨ball x R, isOpen_ball⟩, mem_ball_self hR, fun k ↦
        Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k B.isOpen (((hρc_cd.mul hfc_cd).mono
          (hB_sub_r.trans ball_subset_closedBall)).of_le (WithTop.coe_le_coe.mpr le_top))
          (isCompact_closedBall x R) ball_subset_closedBall hRΩ⟩) hweak_w1p0
  obtain ⟨up, hup_cd, hup_ae⟩ := transport_local_ae_eq p B hB_target TB w hTB_val gp hgp_cd hgp_ae
  exact ⟨chartOpen (I := I) p B, (chartOpen_props (I := I) p B hB_target).1,
    chartOpen_mem_self p rfl (mem_ball_self (half_pos hr)), up, hup_cd, hup_ae⟩

/-- **Global smooth elliptic regularity for `-Δ u + du(V) + c u = f`.**
If `w ∈ H¹(M)` satisfies `D(w, v) + driftFormH1 V w v + ∫ c w v dV = ∫ f v dV` for all smooth
`v`, where `V` is smooth and `c, f` are smooth, then `w = ofSmooth u` for a smooth `u` solving
`-Δ u + du(V) + c u = f` everywhere on `M`. -/
theorem exists_smooth_of_weak_divDrift
    (V : (x : M) → TangentSpace I x) (hV : ContMDiff I I.tangent ∞ (T% V))
    (c f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : C^∞⟮I, M; ℝ⟯,
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth v) +
        driftFormH1 I M V w (SobolevH1.ofSmooth v) +
        ∫ x, c x * SobolevH1.toLp w x * v x ∂riemannianVolume I M =
      ∫ x, f x * v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, SobolevH1.ofSmooth u = w ∧
        ∀ x : M, -laplaceBeltrami I u x + mvfderiv I u x (V x) + c x * u x = f x := by
  obtain ⟨u, hu_eq_w, _⟩ := exists_smooth_of_chart_weak w c f
    (fun p ↦ chartDriftCoeff (I := I) p V) (fun _ _ ↦ 0)
    (fun p _ _ hs i ↦ chartDriftCoeff_contDiffOn (I := I) p hV hs i)
    (fun _ _ _ _ ↦ contDiffOn_const)
    fun p B hB_target TB hTB_grad hTB_val ha_memLp hb_memLp hc_memLp φ ↦ by
      obtain ⟨Φ, hΦ_supp, hΦ_on_B⟩ := exists_chart_lifted_testFunction p B hB_target φ
      have hsplit := energyFormH1_add_three (c₁ := (0 : EuclideanSpace ℝ _ → ℝ))
        ha_memLp hb_memLp hc_memLp (TB w) (W1p.ofTestFunctionₗ volume B 2 φ)
      simp only [Pi.zero_apply] at hsplit
      rw [hsplit, ← chart_dirichletForm_eq w p B hB_target TB hTB_grad ha_memLp φ Φ hΦ_supp hΦ_on_B,
        ← chart_driftFormH1_eq V hV.continuous w p B hB_target TB hTB_grad hb_memLp φ Φ hΦ_supp
          hΦ_on_B, ← chart_massForm_eq c w p B hB_target TB hTB_val φ Φ hΦ_supp hΦ_on_B, hw Φ,
        chart_rhs_eq f p B hB_target φ Φ hΦ_supp hΦ_on_B]
  have hΔu := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (u.contMDiff.of_le (by simp))
  have hVu := (u.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV
  refine ⟨u, hu_eq_w, fun x ↦ eq_zero_of_weak_residual (fun y ↦ -laplaceBeltrami I u y)
    (fun y ↦ mvfderiv I u y (V y)) (fun y ↦ c y * u y) f hΔu.continuous.neg hVu.continuous
    ((map_continuous c).mul (map_continuous u)) (map_continuous f)
    (((hΔu.neg.add hVu).add (c.contMDiff.mul u.contMDiff)).sub f.contMDiff) (fun φ ↦ ?_) x⟩
  have h1 := hw φ
  rw [← hu_eq_w, SobolevH1.dirichletForm_ofSmooth, driftFormH1_ofSmooth hV.continuous,
    integral_mgradient_mul_eq_neg_laplaceBeltrami] at h1
  have hmass_eq : ∫ y, c y * SobolevH1.toLp (SobolevH1.ofSmooth u) y * φ y ∂riemannianVolume I M =
      ∫ y, c y * u y * φ y ∂riemannianVolume I M :=
    integral_congr_ae (by filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with y hy; rw [hy])
  simpa only [hmass_eq] using h1

private lemma exists_smooth_of_weak_divAdjDrift_aux (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (T% V)) (c f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : C^∞⟮I, M; ℝ⟯,
      SobolevH1.dirichletForm (SobolevH1.ofSmooth v) w +
        driftFormH1 I M V (SobolevH1.ofSmooth v) w +
        ∫ x, c x * v x * SobolevH1.toLp w x ∂riemannianVolume I M =
      ∫ x, f x * v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, SobolevH1.ofSmooth u = w ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u :=
  exists_smooth_of_chart_weak w c f
    (fun p ↦ -chartDriftCoeff (I := I) p V) (fun p ↦ -chartDivDriftCoeff (I := I) p V)
    (fun p _ _ hs i ↦ (chartDriftCoeff_contDiffOn (I := I) p hV hs i).neg)
    (fun p _ hs_open hs ↦ (chartDivDriftCoeff_contDiffOn (I := I) p hV hs_open hs).neg)
    fun p B hB_target TB hTB_grad hTB_val ha_memLp hb_memLp hc_memLp φ ↦ by
      obtain ⟨Φ, hΦ_supp, hΦ_on_B⟩ := exists_chart_lifted_testFunction p B hB_target φ
      have hdir := (SobolevH1.dirichletForm_comm (SobolevH1.ofSmooth Φ) w).trans
        (chart_dirichletForm_eq w p B hB_target TB hTB_grad ha_memLp φ Φ hΦ_supp hΦ_on_B)
      have hmass : ∫ x, c x * Φ x * SobolevH1.toLp w x ∂riemannianVolume I M =
          energyFormH1 0 0 (fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p c ξ)
            (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) :=
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)).trans
          (chart_massForm_eq c w p B hB_target TB hTB_val φ Φ hΦ_supp hΦ_on_B)
      rw [energyFormH1_add_three ha_memLp hb_memLp hc_memLp (TB w)
          (W1p.ofTestFunctionₗ volume B 2 φ), ← hdir, ← chart_adjoint_drift_eq V hV w p B
          hB_target TB hTB_val φ Φ hΦ_supp hΦ_on_B, ← hmass, hw Φ,
        chart_rhs_eq f p B hB_target φ Φ hΦ_supp hΦ_on_B]

/-- **Global smooth elliptic regularity for `-Δ u - du(V) - (div V) u + c u = f`.**
If `w ∈ H¹(M)` satisfies `D(v, w) + driftFormH1 V v w + ∫ c v w dV = ∫ f v dV` for all smooth
`v`, where `V` is smooth and `c, f` are smooth, then `w = ofSmooth u` for a smooth `u` solving
`-Δ u - du(V) - (div V) u + c u = f` everywhere on `M`. -/
theorem exists_smooth_of_weak_divAdjDrift
    (V : (x : M) → TangentSpace I x) (hV : ContMDiff I I.tangent ∞ (T% V))
    (c f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : C^∞⟮I, M; ℝ⟯,
      SobolevH1.dirichletForm (SobolevH1.ofSmooth v) w +
        driftFormH1 I M V (SobolevH1.ofSmooth v) w +
        ∫ x, c x * v x * SobolevH1.toLp w x ∂riemannianVolume I M =
      ∫ x, f x * v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      SobolevH1.ofSmooth u = w ∧
        ∀ x : M,
          -laplaceBeltrami I u x - mvfderiv I u x (V x) - divergence I V x * u x + c x * u x =
            f x := by
  obtain ⟨u, hu_eq_w, _⟩ := exists_smooth_of_weak_divAdjDrift_aux V hV c f w hw
  have hΔu := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (u.contMDiff.of_le (by simp))
  have hVu := (u.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV
  have hdivV := contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (hV.of_le (by simp))
  have hres := eq_zero_of_weak_residual (fun y ↦ -laplaceBeltrami I u y)
    (fun y ↦ -mvfderiv I u y (V y) - divergence I V y * u y) (fun y ↦ c y * u y) f
    hΔu.continuous.neg (hVu.continuous.neg.sub (hdivV.continuous.mul (map_continuous u)))
    ((map_continuous c).mul (map_continuous u)) (map_continuous f)
    (((hΔu.neg.add (hVu.neg.sub (hdivV.mul u.contMDiff))).add
      (c.contMDiff.mul u.contMDiff)).sub f.contMDiff)
    fun φ ↦ by
      have h1 := hw φ
      rw [← hu_eq_w, SobolevH1.dirichletForm_ofSmooth, driftFormH1_ofSmooth hV.continuous] at h1
      have hdir_eq := (integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        real_inner_comm _ _)).trans (integral_mgradient_mul_eq_neg_laplaceBeltrami u φ)
      have hmass_eq : ∫ y, c y * φ y * SobolevH1.toLp (SobolevH1.ofSmooth u) y
            ∂riemannianVolume I M = ∫ y, c y * u y * φ y ∂riemannianVolume I M :=
        integral_congr_ae
          (by filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with y hy; rw [hy]; ring)
      rw [hdir_eq, integral_mvfderiv_mul_eq_adj (hV.of_le (by simp)) φ u, hmass_eq] at h1
      exact h1
  exact ⟨u, hu_eq_w, fun x ↦ by have hx := hres x; linarith⟩

end GlobalRegularity

end Manifold

end
