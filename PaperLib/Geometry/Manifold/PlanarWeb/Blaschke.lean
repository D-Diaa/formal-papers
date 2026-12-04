/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Geometry.Manifold.PlanarWeb.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Chern Connection, Blaschke Curvature, and Hexagonal Planar 3-Webs
Differential-geometric local invariant theory of analytic planar `3`-webs over an arbitrary
`[RCLike 𝕜]` (`ℝ` or `ℂ`): normalized zero-sum coframes, the Chern connection `1`-form, the
Blaschke curvature `2`-form and scalar coefficient, explicit slope and first-integral curvature
formulas, constant-cross-ratio `4`-web subweb curvature equality, the analytic planar Poincaré
lemma, Blaschke's hexagonal `3`-web characterization, and Pick's `3`-jet cubic web invariant with
concrete hexagonal and non-isomorphic non-hexagonal witnesses.

## Main declarations
* `PaperLib.PlanarWeb`: `normalizedTriple`, `normalizedTriple_sum_eq_zero`,
  `analyticAt_normalizedTriple`, `det2_normalizedTriple_ne_zero`, `chernConn`,
  `analyticAt_chernConn`, `chernConn_defining`, `chernConn_permute`, `chernConn_rescale`,
  `chernConn_pullback`, `blaschkeCurv`, `blaschkeCurvCoeff`, `blaschkeCurv_rescale`,
  `blaschkeCurv_permute`, `blaschkeCurv_pullback`, `blaschkeCurvCoeff_pullback`,
  `IsIso.blaschkeCurv_eq_zero_iff`, `threeWebOfSlope`, `chernConn_threeWebOfSlope`,
  `blaschkeCurvCoeff_threeWebOfSlope`, `constCrossRatioWeb3`, `blaschkeCurv_fourSubwebs_eq`,
  `blaschkeCurvCoeff_ofFirstIntegrals_coord`, `exists_analyticAt_diffForm_eq_of_extDeriv_eq_zero`,
  `IsHexagonal`, `blaschkeCurv_standardHexagonalWeb`, `isHexagonal_iff_blaschkeCurv_eq_zero`,
  `blaschkeDensity`, `pickOneForm`, `pickCoord`, `pickCubicInvariant`,
  `IsIso.pickCubicInvariant_eq`, `pickCubicInvariant_threeWebOfSlope`, `quadraticSlopeWeb`,
  `cubicSlopeWeb`, `not_isIso_quadraticSlopeWeb_cubicSlopeWeb`.

## References
* W. Blaschke and G. Bol, *Geometrie der Gewebe*, Springer, Berlin, 1938.
* A. Hénaut, *On planar web geometry through abelian relations and connections*,
  Ann. of Math. **159** (2004), 425–440, doi:10.4007/annals.2004.159.425.
* L. Pirio, *Abelian functional equations, planar web geometry and polylogarithms*,
  Selecta Math. (2006), doi:10.1007/s00029-005-0012-y.
* J. V. Pereira and L. Pirio, *An Invitation to Web Geometry*, IMPA Monographs 2,
  Springer, Cham, 2015, doi:10.1007/978-3-319-14562-4.
-/

public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval

namespace PaperLib.PlanarWeb

section Preliminaries
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Cramer's expansion of any planar `1`-form `ω` in terms of two planar `1`-forms `α` and `β`. -/
theorem det2_smul_eq_sub (α β ω : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α β • ω = det2 ω β • α - det2 ω α • β := by
  ext v; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    smul_eq_mul]
  rw [oneForm_eval_eq ω v, oneForm_eval_eq α v, oneForm_eval_eq β v, det2_def, det2_def, det2_def]
  ring
/-- A planar `2`-form vanishes iff its value on the standard basis `![(1, 0), (0, 1)]` vanishes. -/
theorem twoForm_eq_zero_iff_apply_basis (Ω : (𝕜 × 𝕜) [⋀^Fin 2]→L[𝕜] 𝕜) :
    Ω = 0 ↔ Ω ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = 0 := by
  have hvec : ⇑(Module.Basis.finTwoProd 𝕜) = ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := by
    ext i : 1; fin_cases i <;> simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  have hbasis : Ω.toAlternatingMap (Module.Basis.finTwoProd 𝕜) =
      Ω ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := congrArg Ω.toAlternatingMap hvec
  rw [← hbasis, AlternatingMap.map_basis_eq_zero_iff]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ContinuousAlternatingMap.toAlternatingMap_injective h⟩
/-- Pulling back a planar `2`-form along `T` multiplies its basis coefficient by `det T`. -/
theorem twoForm_compContinuousLinearMap_apply_basis
    (Ω : (𝕜 × 𝕜) [⋀^Fin 2]→L[𝕜] 𝕜) (T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) :
    (Ω.compContinuousLinearMap T) ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
      LinearMap.det (T : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) * Ω ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := by
  set e₀ : 𝕜 × 𝕜 := ((1 : 𝕜), 0); set e₁ : 𝕜 × 𝕜 := (0, (1 : 𝕜))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show T ∘ ![e₀, e₁] = ![T e₀, T e₁] from funext fun i ↦ by fin_cases i <;> rfl,
    linearMap_det_prod]
  have hu : T e₀ = (T e₀).1 • e₀ + (T e₀).2 • e₁ := by ext <;> simp [e₀, e₁]
  have hw : T e₁ = (T e₁).1 • e₀ + (T e₁).2 • e₁ := by ext <;> simp [e₀, e₁]
  have h0 (x : 𝕜 × 𝕜) : Ω ![x, x] = 0 :=
    Ω.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have hswap : Ω ![e₁, e₀] = -Ω ![e₀, e₁] :=
    (show ![e₀, e₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![e₁, e₀] by ext i : 1; fin_cases i <;> rfl) ▸
      Ω.map_swap ![e₀, e₁] (by decide : (0 : Fin 2) ≠ 1)
  have hslot0 (a b : 𝕜) (y : 𝕜 × 𝕜) :
      Ω ![a • e₀ + b • e₁, y] = a * Ω ![e₀, y] + b * Ω ![e₁, y] := by
    have hupd (z : 𝕜 × 𝕜) : Function.update ![e₀, y] 0 z = ![z, y] := by
      ext i : 1; fin_cases i <;> rfl
    rw [← hupd (a • e₀ + b • e₁), Ω.map_update_add, Ω.map_update_smul, Ω.map_update_smul,
      hupd e₀, hupd e₁, smul_eq_mul, smul_eq_mul]
  have hslot1 (x : 𝕜 × 𝕜) (a b : 𝕜) :
      Ω ![x, a • e₀ + b • e₁] = a * Ω ![x, e₀] + b * Ω ![x, e₁] := by
    have hupd (z : 𝕜 × 𝕜) : Function.update ![x, e₀] 1 z = ![x, z] := by
      ext i : 1; fin_cases i <;> rfl
    rw [← hupd (a • e₀ + b • e₁), Ω.map_update_add, Ω.map_update_smul, Ω.map_update_smul,
      hupd e₀, hupd e₁, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [hu, hw]
  rw [hslot0, hslot1 e₀, hslot1 e₁, h0 e₀, h0 e₁, hswap]; ring
private lemma extDeriv_neg_apply (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) :
    extDeriv (-ω) p = -extDeriv ω p := by
  rw [show -ω = (-1 : 𝕜) • ω from by ext q v; simp, extDeriv_smul, neg_one_smul]
private lemma diffForm_fst : diffForm (Prod.fst : 𝕜 × 𝕜 → 𝕜) = dxForm 𝕜 := by
  ext q v; rw [diffForm_apply, dxForm_apply, hasFDerivAt_fst.fderiv]; rfl
private lemma diffForm_snd : diffForm (Prod.snd : 𝕜 × 𝕜 → 𝕜) = dyForm 𝕜 := by
  ext q v; rw [diffForm_apply, dyForm_apply, hasFDerivAt_snd.fderiv]; rfl
private lemma analyticAt_det2 {ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (h1 : AnalyticAt 𝕜 ω₁ p) (h2 : AnalyticAt 𝕜 ω₂ p) :
    AnalyticAt 𝕜 (fun q ↦ det2 (ω₁ q) (ω₂ q)) p := by
  have heq : (fun q ↦ det2 (ω₁ q) (ω₂ q)) = coeffX ω₁ * coeffY ω₂ - coeffY ω₁ * coeffX ω₂ := by
    ext q; simp [det2_def, coeffX_def, coeffY_def]
  rw [heq]
  exact ((analyticAt_oneForm_iff.mp h1).1.mul (analyticAt_oneForm_iff.mp h2).2).sub
    ((analyticAt_oneForm_iff.mp h1).2.mul (analyticAt_oneForm_iff.mp h2).1)
private lemma analyticAt_linearMap_det_fderiv {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜} {p : 𝕜 × 𝕜}
    (hΦ : AnalyticAt 𝕜 Φ p) :
    AnalyticAt 𝕜 (fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))) p := by
  have hev (v : 𝕜 × 𝕜) : AnalyticAt 𝕜 (fun q ↦ fderiv 𝕜 Φ q v) p := by
    change AnalyticAt 𝕜 ((ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) v) ∘ fderiv 𝕜 Φ) p
    exact ((ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) v).analyticAt _).comp hΦ.fderiv
  rw [show (fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))) =
      fun q ↦ (fderiv 𝕜 Φ q (1, 0)).1 * (fderiv 𝕜 Φ q (0, 1)).2 -
        (fderiv 𝕜 Φ q (0, 1)).1 * (fderiv 𝕜 Φ q (1, 0)).2 from
    funext fun q ↦ linearMap_det_prod (fderiv 𝕜 Φ q)]
  exact (((ContinuousLinearMap.fst 𝕜 𝕜 𝕜).analyticAt _ |>.comp (hev (1, 0))).mul
    ((ContinuousLinearMap.snd 𝕜 𝕜 𝕜).analyticAt _ |>.comp (hev (0, 1)))).sub
    (((ContinuousLinearMap.fst 𝕜 𝕜 𝕜).analyticAt _ |>.comp (hev (0, 1))).mul
      ((ContinuousLinearMap.snd 𝕜 𝕜 𝕜).analyticAt _ |>.comp (hev (1, 0))))
private lemma analyticAt_partialX {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (partialX f) p := by
  have heq : partialX f =ᶠ[𝓝 p] (ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), 0)) ∘ fderiv 𝕜 f :=
    hf.eventually_analyticAt.mono fun _ hq ↦ partialX_eq_fderiv hq.differentiableAt
  exact (analyticAt_congr heq.symm).mp
    (((ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), 0)).analyticAt _).comp hf.fderiv)
private lemma analyticAt_partialY {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (partialY f) p := by
  have heq : partialY f =ᶠ[𝓝 p] (ContinuousLinearMap.apply 𝕜 𝕜 (0, (1 : 𝕜))) ∘ fderiv 𝕜 f :=
    hf.eventually_analyticAt.mono fun _ hq ↦ partialY_eq_fderiv hq.differentiableAt
  exact (analyticAt_congr heq.symm).mp
    (((ContinuousLinearMap.apply 𝕜 𝕜 (0, (1 : 𝕜))).analyticAt _).comp hf.fderiv)
private lemma partialX_congr {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (h : f =ᶠ[𝓝 p] g) :
    partialX f p = partialX g p := by
  have h1 : (fun x ↦ f (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ g (x, p.2) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h
  rw [partialX_def, partialX_def, h1.deriv_eq]
private lemma partialY_congr {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (h : f =ᶠ[𝓝 p] g) :
    partialY f p = partialY g p := by
  have h1 : (fun y ↦ f (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ g (p.1, y) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually h
  rw [partialY_def, partialY_def, h1.deriv_eq]
/-- Symmetry of mixed partial derivatives for analytic planar functions. -/
theorem partialX_partialY_eq_partialY_partialX {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : AnalyticAt 𝕜 f p) : partialX (partialY f) p = partialY (partialX f) p := by
  have h0 := (extDeriv_oneForm_eq_zero_iff (analyticAt_diffForm hf).differentiableAt).mp
    (extDeriv_diffForm_eq_zero hf)
  rw [← partialX_congr (hf.eventually_analyticAt.mono fun _ h ↦ coeffY_diffForm h.differentiableAt),
    ← partialY_congr (hf.eventually_analyticAt.mono fun _ h ↦ coeffX_diffForm h.differentiableAt),
    h0]
private lemma differentiableAt_sliceX {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    DifferentiableAt 𝕜 (fun x ↦ f (x, p.2)) p.1 :=
  hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
private lemma differentiableAt_sliceY {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    DifferentiableAt 𝕜 (fun y ↦ f (p.1, y)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
private lemma partialX_const (c : 𝕜) (p : 𝕜 × 𝕜) :
    partialX (fun _ ↦ c) p = 0 := by rw [partialX_def, deriv_const']
private lemma partialY_const (c : 𝕜) (p : 𝕜 × 𝕜) :
    partialY (fun _ ↦ c) p = 0 := by rw [partialY_def, deriv_const']
private lemma partialX_neg (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    partialX (fun q ↦ -f q) p = -partialX f p := by
  rw [partialX_def, partialX_def]; exact deriv.neg
private lemma partialY_neg (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    partialY (fun q ↦ -f q) p = -partialY f p := by
  rw [partialY_def, partialY_def]; exact deriv.neg
private lemma partialY_const_mul (c : 𝕜) (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    partialY (fun q ↦ c * f q) p = c * partialY f p := by
  rw [partialY_def, partialY_def, deriv_const_mul_field]
private lemma partialX_sub {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) :
    partialX (fun q ↦ f q - g q) p = partialX f p - partialX g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_sub (differentiableAt_sliceX hf) (differentiableAt_sliceX hg)
private lemma partialY_sub {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) :
    partialY (fun q ↦ f q - g q) p = partialY f p - partialY g p := by
  rw [partialY_def, partialY_def, partialY_def]
  exact deriv_sub (differentiableAt_sliceY hf) (differentiableAt_sliceY hg)
private lemma partialX_mul {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_mul (differentiableAt_sliceX hf) (differentiableAt_sliceX hg)
private lemma partialY_mul {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p := by
  rw [partialY_def, partialY_def, partialY_def]
  exact deriv_mul (differentiableAt_sliceY hf) (differentiableAt_sliceY hg)
private lemma partialX_div {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) (hg0 : g p ≠ 0) :
    partialX (fun q ↦ f q / g q) p = (partialX f p * g p - f p * partialX g p) / g p ^ 2 := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_div (differentiableAt_sliceX hf) (differentiableAt_sliceX hg) hg0
private lemma partialY_div {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hg : DifferentiableAt 𝕜 g p) (hg0 : g p ≠ 0) :
    partialY (fun q ↦ f q / g q) p = (partialY f p * g p - f p * partialY g p) / g p ^ 2 := by
  rw [partialY_def, partialY_def, partialY_def]
  exact deriv_div (differentiableAt_sliceY hf) (differentiableAt_sliceY hg) hg0
private lemma analyticAt_extDeriv_apply_basis
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜} (hω : AnalyticAt 𝕜 ω p) :
    AnalyticAt 𝕜 (fun q ↦ extDeriv ω q ![((1 : 𝕜), 0), (0, (1 : 𝕜))]) p :=
  (analyticAt_congr (hω.eventually_analyticAt.mono
    fun _ hq ↦ (extDeriv_oneForm_apply_basis hq.differentiableAt).symm)).mp
    ((analyticAt_partialX (analyticAt_oneForm_iff.mp hω).2).sub
      (analyticAt_partialY (analyticAt_oneForm_iff.mp hω).1))
/-- Leibniz formula for `extDeriv (u • ω)` evaluated on the standard planar basis. -/
theorem extDeriv_smul_oneForm_apply_basis {u : 𝕜 × 𝕜 → 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hu : DifferentiableAt 𝕜 u p) (hω : DifferentiableAt 𝕜 ω p) :
    extDeriv (fun q ↦ u q • ω q) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
      det2 (diffForm u p) (ω p) + u p * extDeriv ω p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := by
  have huω : DifferentiableAt 𝕜 (fun q ↦ u q • ω q) p := hu.smul hω
  rw [extDeriv_oneForm_apply_basis huω, extDeriv_oneForm_apply_basis hω]
  have hcy : coeffY (fun q ↦ u q • ω q) = fun q ↦ u q * coeffY ω q := by ext q; simp [coeffY_def]
  have hcx : coeffX (fun q ↦ u q • ω q) = fun q ↦ u q * coeffX ω q := by ext q; simp [coeffX_def]
  rw [hcy, hcx, partialX_mul hu (differentiableAt_oneForm_iff.mp hω).2,
    partialY_mul hu (differentiableAt_oneForm_iff.mp hω).1, det2_def, ← coeffX_def (diffForm u) p,
    coeffX_diffForm hu, ← coeffY_def (diffForm u) p, coeffY_diffForm hu, ← coeffX_def ω p,
    ← coeffY_def ω p]; ring
private lemma diffForm_mul {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p) :
    diffForm (fun q ↦ f q * g q) p = g p • diffForm f p + f p • diffForm g p := by
  rw [diffForm_eq_mkOneForm (hf.fun_mul hg), diffForm_eq_mkOneForm hf, diffForm_eq_mkOneForm hg]
  ext v; simp only [mkOneForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, partialX_mul hf hg, partialY_mul hf hg]; ring
private lemma diffForm_inv {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p)
    (hf0 : f p ≠ 0) : diffForm (fun q ↦ (f q)⁻¹) p = -(f p ^ 2)⁻¹ • diffForm f p := by
  rw [diffForm_comp_univariate (a := Inv.inv) (differentiableAt_inv hf0) hf, deriv_inv]
private lemma inv_smul_diffForm_const_mul {c : 𝕜} (hc : c ≠ 0) (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    (c * f p)⁻¹ • diffForm (fun q ↦ c * f q) p = (f p)⁻¹ • diffForm f p := by
  rw [diffForm_const_smul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
private lemma inv_smul_diffForm_mul {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p) (hf0 : f p ≠ 0) (hg0 : g p ≠ 0) :
    (f p * g p)⁻¹ • diffForm (fun q ↦ f q * g q) p =
      (f p)⁻¹ • diffForm f p + (g p)⁻¹ • diffForm g p := by
  rw [diffForm_mul hf hg, smul_add, smul_smul, smul_smul, mul_inv_rev]; congr 2
  · rw [mul_comm (g p)⁻¹, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
  · rw [mul_assoc, inv_mul_cancel₀ hf0, mul_one]
private lemma inv_smul_diffForm_inv {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hf0 : f p ≠ 0) :
    ((f p)⁻¹)⁻¹ • diffForm (fun q ↦ (f q)⁻¹) p = -((f p)⁻¹ • diffForm f p) := by
  rw [inv_inv, diffForm_inv hf hf0]
  ext v; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
    smul_eq_mul]; field_simp [hf0]
private lemma extDeriv_inv_smul_diffForm_eq_zero {u : 𝕜 × 𝕜 → 𝕜} {p₀ : 𝕜 × 𝕜}
    (hu : AnalyticAt 𝕜 u p₀) (hu0 : u p₀ ≠ 0) :
    extDeriv (fun q ↦ (u q)⁻¹ • diffForm u q) =ᶠ[𝓝 p₀] 0 := by
  filter_upwards [hu.eventually_analyticAt, hu.continuousAt.eventually_ne hu0] with q hq hq0
  rw [Pi.zero_apply, twoForm_eq_zero_iff_apply_basis,
    extDeriv_smul_oneForm_apply_basis (hq.differentiableAt.fun_inv hq0)
      (analyticAt_diffForm hq).differentiableAt,
    extDeriv_diffForm_eq_zero hq, diffForm_inv hq.differentiableAt hq0, det2_smul_left, det2_self]
  simp
end Preliminaries

section NormalizedTripleAndChernConn
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The canonical zero-sum normalized coframe triple `(θ₀, θ₁, θ₂)` of a planar `3`-web `W`,
defined by `θ₀ = det2(W₁, W₂) • W₀`, `θ₁ = det2(W₂, W₀) • W₁`, `θ₂ = det2(W₀, W₁) • W₂`. -/
def normalizedTriple (W : PlanarWeb 𝕜 3) : Fin 3 → (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  ![fun p ↦ det2 (W.form 1 p) (W.form 2 p) • W.form 0 p,
    fun p ↦ det2 (W.form 2 p) (W.form 0 p) • W.form 1 p,
    fun p ↦ det2 (W.form 0 p) (W.form 1 p) • W.form 2 p]
/-- Definitional unfolding of `normalizedTriple`. -/
theorem normalizedTriple_def (W : PlanarWeb 𝕜 3) : normalizedTriple W =
    ![fun p ↦ det2 (W.form 1 p) (W.form 2 p) • W.form 0 p,
      fun p ↦ det2 (W.form 2 p) (W.form 0 p) • W.form 1 p,
      fun p ↦ det2 (W.form 0 p) (W.form 1 p) • W.form 2 p] := by rfl
@[simp, grind =] theorem normalizedTriple_zero (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    normalizedTriple W 0 p = det2 (W.form 1 p) (W.form 2 p) • W.form 0 p := by rfl
@[simp, grind =] theorem normalizedTriple_one (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    normalizedTriple W 1 p = det2 (W.form 2 p) (W.form 0 p) • W.form 1 p := by rfl
@[simp, grind =] theorem normalizedTriple_two (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    normalizedTriple W 2 p = det2 (W.form 0 p) (W.form 1 p) • W.form 2 p := by rfl
/-- The three 1-forms in `normalizedTriple W` sum identically to zero at every point `p`. -/
theorem normalizedTriple_sum_eq_zero (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    ∑ i : Fin 3, normalizedTriple W i p = 0 := by
  rw [Fin.sum_univ_three, normalizedTriple_zero, normalizedTriple_one, normalizedTriple_two]
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul]
  rw [oneForm_eval_eq (W.form 0 p) v, oneForm_eval_eq (W.form 1 p) v,
    oneForm_eval_eq (W.form 2 p) v, det2_def, det2_def, det2_def]; ring
/-- Each 1-form in `normalizedTriple W` is analytic at `(0, 0)`. -/
theorem analyticAt_normalizedTriple (W : PlanarWeb 𝕜 3) (i : Fin 3) :
    AnalyticAt 𝕜 (normalizedTriple W i) (0, 0) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    exact (analyticAt_det2 (W.analyticAt _) (W.analyticAt _)).smul (W.analyticAt _)
/-- Each 1-form in `normalizedTriple W` is nonzero at `(0, 0)`. -/
theorem normalizedTriple_ne_zero (W : PlanarWeb 𝕜 3) (i : Fin 3) :
    normalizedTriple W i (0, 0) ≠ 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    exact smul_ne_zero (W.transverse (by decide)) (W.ne_zero _)
/-- Distinct 1-forms in `normalizedTriple W` have nonzero `det2` at `(0, 0)`. -/
theorem det2_normalizedTriple_ne_zero (W : PlanarWeb 𝕜 3) {i j : Fin 3} (hij : i ≠ j) :
    det2 (normalizedTriple W i (0, 0)) (normalizedTriple W j (0, 0)) ≠ 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;>
    simp only [normalizedTriple_zero, normalizedTriple_one, normalizedTriple_two,
      det2_smul_left, det2_smul_right] <;>
    exact mul_ne_zero (W.transverse (by decide))
      (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))
/-- The **Chern connection `1`-form** `γ` of a planar `3`-web `W`, characterized near `(0, 0)` by
`dθᵢ = γ ∧ θᵢ` for the normalized triple `θᵢ = normalizedTriple W i`. -/
def chernConn (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  let c₀ := extDeriv (normalizedTriple W 0) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))]
  let c₁ := extDeriv (normalizedTriple W 1) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))]
  let d := det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p)
  (c₁ / d) • normalizedTriple W 0 p - (c₀ / d) • normalizedTriple W 1 p
/-- Definitional unfolding of `chernConn`. -/
theorem chernConn_def (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : chernConn W p =
    (extDeriv (normalizedTriple W 1) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] /
        det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p)) • normalizedTriple W 0 p -
    (extDeriv (normalizedTriple W 0) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] /
        det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p)) •
      normalizedTriple W 1 p := by rfl
/-- The Chern connection `1`-form `chernConn W` is analytic at `(0, 0)`. -/
theorem analyticAt_chernConn (W : PlanarWeb 𝕜 3) : AnalyticAt 𝕜 (chernConn W) (0, 0) := by
  have hd := analyticAt_det2 (analyticAt_normalizedTriple W 0) (analyticAt_normalizedTriple W 1)
  have hd0 := det2_normalizedTriple_ne_zero W (i := 0) (j := 1) (by decide)
  exact (((analyticAt_extDeriv_apply_basis (analyticAt_normalizedTriple W 1)).div hd hd0).smul
    (analyticAt_normalizedTriple W 0)).sub
    (((analyticAt_extDeriv_apply_basis (analyticAt_normalizedTriple W 0)).div hd hd0).smul
      (analyticAt_normalizedTriple W 1))
/-- Structure equation `dθᵢ = γ ∧ θᵢ` of `chernConn W` near `(0, 0)` for all `i : Fin 3`. -/
theorem chernConn_defining (W : PlanarWeb 𝕜 3) :
    ∀ i : Fin 3, ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple W i) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (chernConn W p) (normalizedTriple W i p) := by
  have hd_ne := (analyticAt_det2 (analyticAt_normalizedTriple W 0)
    (analyticAt_normalizedTriple W 1)).continuousAt.eventually_ne
      (det2_normalizedTriple_ne_zero W (by decide))
  have hc0 : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple W 0) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (chernConn W p) (normalizedTriple W 0 p) := by
    filter_upwards [hd_ne] with p hdp
    rw [chernConn_def, sub_eq_add_neg, det2_add_left, det2_smul_left, det2_self, mul_zero,
      zero_add, det2_neg_left, det2_smul_left, det2_antisymm (normalizedTriple W 1 p),
      mul_neg, neg_neg, div_mul_cancel₀ _ hdp]
  have hc1 : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple W 1) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (chernConn W p) (normalizedTriple W 1 p) := by
    filter_upwards [hd_ne] with p hdp
    rw [chernConn_def, sub_eq_add_neg, det2_add_left, det2_smul_left, det2_neg_left,
      det2_smul_left, det2_self, mul_zero, neg_zero, add_zero, div_mul_cancel₀ _ hdp]
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · have hθ2 : normalizedTriple W 2 = -(normalizedTriple W 0 + normalizedTriple W 1) := by
      ext p v; have hs := DFunLike.congr_fun (normalizedTriple_sum_eq_zero W p) v
      rw [Fin.sum_univ_three] at hs
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, Pi.neg_apply, Pi.add_apply, ContinuousAlternatingMap.neg_apply] at hs ⊢
      linear_combination hs
    filter_upwards [(analyticAt_normalizedTriple W 0).eventually_analyticAt,
      (analyticAt_normalizedTriple W 1).eventually_analyticAt, hc0, hc1] with p hp0 hp1 h0 h1
    have hp2 : normalizedTriple W 2 p = -(normalizedTriple W 0 p + normalizedTriple W 1 p) :=
      congrFun hθ2 p
    rw [hθ2, extDeriv_neg_apply, extDeriv_add hp0.differentiableAt hp1.differentiableAt]
    simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply, h0, h1]
    rw [← hθ2, hp2, det2_neg_right, det2_add_right, neg_add]
private lemma chernConn_eq_eventually_of_defining {W : PlanarWeb 𝕜 3}
    {γ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜}
    (h0 : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple W 0) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (γ p) (normalizedTriple W 0 p))
    (h1 : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple W 1) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (γ p) (normalizedTriple W 1 p)) : chernConn W =ᶠ[𝓝 (0, 0)] γ := by
  have hd_ne := (analyticAt_det2 (analyticAt_normalizedTriple W 0)
    (analyticAt_normalizedTriple W 1)).continuousAt.eventually_ne
      (det2_normalizedTriple_ne_zero W (by decide))
  filter_upwards [hd_ne, chernConn_defining W 0, chernConn_defining W 1, h0, h1] with
    p hdp hc0 hc1 hg0 hg1
  exact (smul_right_injective _ hdp) <| by
    dsimp only; rw [det2_smul_eq_sub _ _ (chernConn W p), det2_smul_eq_sub _ _ (γ p),
      hc0.symm.trans hg0, hc1.symm.trans hg1]
private lemma normalizedTriple_congr {W₁ W₂ : PlanarWeb 𝕜 3}
    (h : ∀ i, W₁.form i =ᶠ[𝓝 (0, 0)] W₂.form i) (i : Fin 3) :
    normalizedTriple W₁ i =ᶠ[𝓝 (0, 0)] normalizedTriple W₂ i := by
  filter_upwards [h 0, h 1, h 2] with p h0 h1 h2
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    simp [h0, h1, h2]
private lemma chernConn_congr {W₁ W₂ : PlanarWeb 𝕜 3}
    (h : ∀ i, W₁.form i =ᶠ[𝓝 (0, 0)] W₂.form i) : chernConn W₁ =ᶠ[𝓝 (0, 0)] chernConn W₂ := by
  have hn0 := normalizedTriple_congr h 0; have hn1 := normalizedTriple_congr h 1
  filter_upwards [hn0, hn1, hn0.extDeriv, hn1.extDeriv] with p hp0 hp1 hd0 hd1
  rw [chernConn_def, chernConn_def, hp0, hp1, hd0, hd1]
private lemma normalizedTriple_swap_eq (W : PlanarWeb 𝕜 3) {a b : Fin 3} (hab : a ≠ b)
    (i : Fin 3) (p : 𝕜 × 𝕜) : normalizedTriple (W.permute (Equiv.swap a b)) i p =
      -normalizedTriple W (Equiv.swap a b i) p := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> decide) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> decide) with rfl | rfl | rfl <;>
    (try exact absurd rfl hab) <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    (ext v; simp [Equiv.swap_apply_def, det2_antisymm (W.form 0 p) (W.form 2 p),
      det2_antisymm (W.form 2 p) (W.form 1 p), det2_antisymm (W.form 1 p) (W.form 0 p)])
private lemma normalizedTriple_permute_eq (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) (p : 𝕜 × 𝕜) : normalizedTriple (W.permute σ) i p =
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) • normalizedTriple W (σ i) p := by
  induction σ using Equiv.Perm.swap_induction_on generalizing W i with
  | one => simp
  | swap_mul τ a b hab ih =>
    rw [← permute_mul, ih (W.permute (Equiv.swap a b)) i,
      normalizedTriple_swap_eq W hab (τ i) p, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
      neg_one_mul, Equiv.Perm.mul_apply]; ext v; simp
/-- Permuting the three foliations of `W` preserves `chernConn` as a germ at `(0, 0)`. -/
theorem chernConn_permute (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3)) :
    chernConn (W.permute σ) =ᶠ[𝓝 (0, 0)] chernConn W := by
  have hstep (i : Fin 3) : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple (W.permute σ) i) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (chernConn W p) (normalizedTriple (W.permute σ) i p) := by
    have hfn : normalizedTriple (W.permute σ) i =
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) • normalizedTriple W (σ i) :=
      funext (normalizedTriple_permute_eq W σ i)
    filter_upwards [chernConn_defining W (σ i)] with p hp
    rw [hfn, extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hp,
      Pi.smul_apply, det2_smul_right]
  exact chernConn_eq_eventually_of_defining (hstep 0) (hstep 1)
private lemma normalizedTriple_rescale_eq (W : PlanarWeb 𝕜 3) (lam : Fin 3 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0)
    (i : Fin 3) (p : 𝕜 × 𝕜) : normalizedTriple (W.rescale lam hlam hlam0) i p =
      (lam 0 p * lam 1 p * lam 2 p) • normalizedTriple W i p := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    simp only [normalizedTriple_zero, normalizedTriple_one, normalizedTriple_two,
      rescale_form, det2_smul_left, det2_smul_right, smul_smul] <;> congr 1 <;> ring
/-- Rescaling the defining `1`-forms of `W` by nonvanishing analytic multipliers shifts
`chernConn W` by `(λ₀ λ₁ λ₂)⁻¹ d(λ₀ λ₁ λ₂)`. -/
theorem chernConn_rescale (W : PlanarWeb 𝕜 3) (lam : Fin 3 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    chernConn (W.rescale lam hlam hlam0) =ᶠ[𝓝 (0, 0)] fun p ↦ chernConn W p +
      (lam 0 p * lam 1 p * lam 2 p)⁻¹ • diffForm (fun q ↦ lam 0 q * lam 1 q * lam 2 q) p := by
  set Λ : 𝕜 × 𝕜 → 𝕜 := fun q ↦ lam 0 q * lam 1 q * lam 2 q
  have hΛ_an : AnalyticAt 𝕜 Λ (0, 0) := ((hlam 0).mul (hlam 1)).mul (hlam 2)
  have hΛ0 : Λ (0, 0) ≠ 0 := mul_ne_zero (mul_ne_zero (hlam0 0) (hlam0 1)) (hlam0 2)
  have hstep (i : Fin 3) : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple (W.rescale lam hlam hlam0) i) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (chernConn W p + (Λ p)⁻¹ • diffForm Λ p)
          (normalizedTriple (W.rescale lam hlam hlam0) i p) := by
    have hfn := funext (normalizedTriple_rescale_eq W lam hlam hlam0 i)
    filter_upwards [hΛ_an.eventually_analyticAt, hΛ_an.continuousAt.eventually_ne hΛ0,
      (analyticAt_normalizedTriple W i).eventually_analyticAt, chernConn_defining W i] with
      p hΛp hΛne hθp hcp
    rw [hfn, extDeriv_smul_oneForm_apply_basis hΛp.differentiableAt hθp.differentiableAt, hcp,
      det2_add_left, det2_smul_right, det2_smul_left, det2_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hΛne, one_mul, add_comm]
  exact chernConn_eq_eventually_of_defining (hstep 0) (hstep 1)
private lemma normalizedTriple_pullback_eq (W : PlanarWeb 𝕜 3) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) (i : Fin 3) (p : 𝕜 × 𝕜) :
    normalizedTriple (W.pullback Φ hΦ0 hΦ hinv) i p =
      LinearMap.det (fderiv 𝕜 Φ p : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) •
        pullbackOneForm Φ (normalizedTriple W i) p := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
    (ext v; simp only [normalizedTriple_zero, normalizedTriple_one, normalizedTriple_two,
      pullback_form, pullbackOneForm_def, det2_compContinuousLinearMap,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]; ring)
/-- Pulling back `W` along an analytic local diffeomorphism `Φ` fixing `(0, 0)` transforms
`chernConn W` via `Φ* (chernConn W) + (det DΦ)⁻¹ d(det DΦ)`. -/
theorem chernConn_pullback (W : PlanarWeb 𝕜 3) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    chernConn (W.pullback Φ hΦ0 hΦ hinv) =ᶠ[𝓝 (0, 0)] fun p ↦ pullbackOneForm Φ (chernConn W) p +
      (LinearMap.det (fderiv 𝕜 Φ p : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)))⁻¹ •
        diffForm (fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))) p := by
  set J : 𝕜 × 𝕜 → 𝕜 := fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))
  have hJ_an : AnalyticAt 𝕜 J (0, 0) := analyticAt_linearMap_det_fderiv hΦ
  have hJ0 : J (0, 0) ≠ 0 := by
    dsimp [J]; rw [linearMap_det_prod]; exact (isInvertible_prod_iff_det_ne_zero _).mp hinv
  have hstep (i : Fin 3) : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      extDeriv (normalizedTriple (W.pullback Φ hΦ0 hΦ hinv) i) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
        det2 (pullbackOneForm Φ (chernConn W) p + (J p)⁻¹ • diffForm J p)
          (normalizedTriple (W.pullback Φ hΦ0 hΦ hinv) i p) := by
    have hfn : normalizedTriple (W.pullback Φ hΦ0 hΦ hinv) i =
        fun q ↦ J q • pullbackOneForm Φ (normalizedTriple W i) q :=
      funext (normalizedTriple_pullback_eq W Φ hΦ0 hΦ hinv i)
    have hpb_an : AnalyticAt 𝕜 (pullbackOneForm Φ (normalizedTriple W i)) (0, 0) :=
      analyticAt_pullbackOneForm hΦ (by rw [hΦ0]; exact analyticAt_normalizedTriple W i)
    have hθ_an_Φ := hΦ.continuousAt.tendsto.eventually
      (by rw [hΦ0]; exact (analyticAt_normalizedTriple W i).eventually_analyticAt)
    have hc_Φ := hΦ.continuousAt.tendsto.eventually (by rw [hΦ0]; exact chernConn_defining W i)
    filter_upwards [hΦ.eventually_analyticAt, hJ_an.eventually_analyticAt,
      hJ_an.continuousAt.eventually_ne hJ0, hpb_an.eventually_analyticAt, hθ_an_Φ, hc_Φ] with
      p hΦp hJp hJne hpbp hθΦp hcΦp
    rw [hfn, extDeriv_smul_oneForm_apply_basis hJp.differentiableAt hpbp.differentiableAt,
      extDeriv_pullbackOneForm hθΦp.differentiableAt hΦp,
      twoForm_compContinuousLinearMap_apply_basis, hcΦp,
      show J p * det2 (chernConn W (Φ p)) (normalizedTriple W i (Φ p)) =
        det2 (pullbackOneForm Φ (chernConn W) p) (pullbackOneForm Φ (normalizedTriple W i) p) from
          by rw [pullbackOneForm_def, pullbackOneForm_def, det2_compContinuousLinearMap],
      det2_add_left, det2_smul_right, det2_smul_left, det2_smul_right,
      ← mul_assoc, inv_mul_cancel₀ hJne, one_mul, add_comm]
  exact chernConn_eq_eventually_of_defining (hstep 0) (hstep 1)
end NormalizedTripleAndChernConn

section BlaschkeCurvature
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The **Blaschke curvature `2`-form** `d(chernConn W)` of a planar `3`-web `W`. -/
def blaschkeCurv (W : PlanarWeb 𝕜 3) : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 2]→L[𝕜] 𝕜 := extDeriv (chernConn W)
/-- Definitional unfolding of `blaschkeCurv`. -/
theorem blaschkeCurv_def (W : PlanarWeb 𝕜 3) : blaschkeCurv W = extDeriv (chernConn W) := by rfl
/-- The scalar **Blaschke curvature coefficient** `blaschkeCurv W p ![(1, 0), (0, 1)]`. -/
def blaschkeCurvCoeff (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : 𝕜 :=
  blaschkeCurv W p ![((1 : 𝕜), 0), (0, (1 : 𝕜))]
/-- Definitional unfolding of `blaschkeCurvCoeff`. -/
theorem blaschkeCurvCoeff_def (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    blaschkeCurvCoeff W p = blaschkeCurv W p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := by rfl
/-- The Blaschke curvature `2`-form vanishes at `p` iff its scalar coefficient vanishes at `p`. -/
theorem blaschkeCurv_eq_zero_iff_coeff (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) :
    blaschkeCurv W p = 0 ↔ blaschkeCurvCoeff W p = 0 :=
  twoForm_eq_zero_iff_apply_basis (blaschkeCurv W p)
/-- The Blaschke curvature `2`-form `blaschkeCurv W` is analytic at `(0, 0)`. -/
theorem analyticAt_blaschkeCurv (W : PlanarWeb 𝕜 3) : AnalyticAt 𝕜 (blaschkeCurv W) (0, 0) := by
  change AnalyticAt 𝕜 ((ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 (𝕜 × 𝕜) 𝕜 (n := 1)) ∘
    fderiv 𝕜 (chernConn W)) (0, 0)
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 (𝕜 × 𝕜) 𝕜 (n := 1)).analyticAt
    _).comp (analyticAt_chernConn W).fderiv
/-- The scalar Blaschke curvature coefficient `blaschkeCurvCoeff W` is analytic at `(0, 0)`. -/
theorem analyticAt_blaschkeCurvCoeff (W : PlanarWeb 𝕜 3) :
    AnalyticAt 𝕜 (blaschkeCurvCoeff W) (0, 0) :=
  analyticAt_extDeriv_apply_basis (analyticAt_chernConn W)
private lemma blaschkeCurvCoeff_congr {W₁ W₂ : PlanarWeb 𝕜 3}
    (h : ∀ i, W₁.form i =ᶠ[𝓝 (0, 0)] W₂.form i) :
    blaschkeCurvCoeff W₁ =ᶠ[𝓝 (0, 0)] blaschkeCurvCoeff W₂ :=
  (chernConn_congr h).extDeriv.mono fun _ hp ↦ by
    rw [blaschkeCurvCoeff_def, blaschkeCurvCoeff_def, blaschkeCurv_def, blaschkeCurv_def, hp]
/-- Rescaling the defining `1`-forms of `W` leaves `blaschkeCurv` invariant near `(0, 0)`. -/
theorem blaschkeCurv_rescale (W : PlanarWeb 𝕜 3) (lam : Fin 3 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    blaschkeCurv (W.rescale lam hlam hlam0) =ᶠ[𝓝 (0, 0)] blaschkeCurv W := by
  set Λ : 𝕜 × 𝕜 → 𝕜 := fun q ↦ lam 0 q * lam 1 q * lam 2 q
  have hΛ_an : AnalyticAt 𝕜 Λ (0, 0) := ((hlam 0).mul (hlam 1)).mul (hlam 2)
  have hΛ0 : Λ (0, 0) ≠ 0 := mul_ne_zero (mul_ne_zero (hlam0 0) (hlam0 1)) (hlam0 2)
  have hlog_an : AnalyticAt 𝕜 (fun q ↦ (Λ q)⁻¹ • diffForm Λ q) (0, 0) :=
    (hΛ_an.inv hΛ0).smul (analyticAt_diffForm hΛ_an)
  refine (chernConn_rescale W lam hlam hlam0).extDeriv.trans ?_
  filter_upwards [(analyticAt_chernConn W).eventually_analyticAt,
    hlog_an.eventually_analyticAt, extDeriv_inv_smul_diffForm_eq_zero hΛ_an hΛ0] with
    p hγp hlp hl0
  change extDeriv (chernConn W + fun q ↦ (Λ q)⁻¹ • diffForm Λ q) p = blaschkeCurv W p
  rw [extDeriv_add hγp.differentiableAt hlp.differentiableAt, hl0, Pi.zero_apply, add_zero,
    blaschkeCurv_def]
/-- Rescaling the defining `1`-forms of `W` leaves `blaschkeCurvCoeff` invariant near `(0, 0)`. -/
theorem blaschkeCurvCoeff_rescale (W : PlanarWeb 𝕜 3) (lam : Fin 3 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    blaschkeCurvCoeff (W.rescale lam hlam hlam0) =ᶠ[𝓝 (0, 0)] blaschkeCurvCoeff W :=
  (blaschkeCurv_rescale W lam hlam hlam0).mono fun _ hp ↦ by
    rw [blaschkeCurvCoeff_def, blaschkeCurvCoeff_def, hp]
/-- Permuting the foliations of `W` leaves `blaschkeCurv` invariant near `(0, 0)`. -/
theorem blaschkeCurv_permute (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3)) :
    blaschkeCurv (W.permute σ) =ᶠ[𝓝 (0, 0)] blaschkeCurv W := (chernConn_permute W σ).extDeriv
/-- Permuting the foliations of `W` leaves `blaschkeCurvCoeff` invariant near `(0, 0)`. -/
theorem blaschkeCurvCoeff_permute (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3)) :
    blaschkeCurvCoeff (W.permute σ) =ᶠ[𝓝 (0, 0)] blaschkeCurvCoeff W :=
  (blaschkeCurv_permute W σ).mono fun _ hp ↦ by
    rw [blaschkeCurvCoeff_def, blaschkeCurvCoeff_def, hp]
/-- Naturality of `blaschkeCurv` under analytic local diffeomorphism pullback. -/
theorem blaschkeCurv_pullback (W : PlanarWeb 𝕜 3) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    blaschkeCurv (W.pullback Φ hΦ0 hΦ hinv) =ᶠ[𝓝 (0, 0)]
      fun p ↦ (blaschkeCurv W (Φ p)).compContinuousLinearMap (fderiv 𝕜 Φ p) := by
  set J : 𝕜 × 𝕜 → 𝕜 := fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))
  have hJ_an : AnalyticAt 𝕜 J (0, 0) := analyticAt_linearMap_det_fderiv hΦ
  have hJ0 : J (0, 0) ≠ 0 := by
    dsimp [J]; rw [linearMap_det_prod]; exact (isInvertible_prod_iff_det_ne_zero _).mp hinv
  have hpb_an := analyticAt_pullbackOneForm hΦ (by rw [hΦ0]; exact analyticAt_chernConn W)
  have hlog_an : AnalyticAt 𝕜 (fun q ↦ (J q)⁻¹ • diffForm J q) (0, 0) :=
    (hJ_an.inv hJ0).smul (analyticAt_diffForm hJ_an)
  refine (chernConn_pullback W Φ hΦ0 hΦ hinv).extDeriv.trans ?_
  filter_upwards [hΦ.eventually_analyticAt, hpb_an.eventually_analyticAt,
    hlog_an.eventually_analyticAt, extDeriv_inv_smul_diffForm_eq_zero hJ_an hJ0,
    hΦ.continuousAt.tendsto.eventually
      (by rw [hΦ0]; exact (analyticAt_chernConn W).eventually_analyticAt)] with
    p hΦp hpbp hlp hl0 hγΦp
  change extDeriv (pullbackOneForm Φ (chernConn W) + fun q ↦ (J q)⁻¹ • diffForm J q) p = _
  rw [extDeriv_add hpbp.differentiableAt hlp.differentiableAt, hl0, Pi.zero_apply, add_zero,
    extDeriv_pullbackOneForm hγΦp.differentiableAt hΦp, blaschkeCurv_def]
/-- Under pullback along `Φ`, `blaschkeCurvCoeff` multiplies by `det DΦ`. -/
theorem blaschkeCurvCoeff_pullback (W : PlanarWeb 𝕜 3) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    blaschkeCurvCoeff (W.pullback Φ hΦ0 hΦ hinv) =ᶠ[𝓝 (0, 0)]
      fun p ↦ LinearMap.det (fderiv 𝕜 Φ p : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) * blaschkeCurvCoeff W (Φ p) :=
  (blaschkeCurv_pullback W Φ hΦ0 hΦ hinv).mono fun _ hp ↦ by
    rw [blaschkeCurvCoeff_def, hp, twoForm_compContinuousLinearMap_apply_basis]; rfl
private lemma blaschkeCurvCoeff_of_isIso {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂) :
    ∃ (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜), Φ (0, 0) = (0, 0) ∧ AnalyticAt 𝕜 Φ (0, 0) ∧
      (fderiv 𝕜 Φ (0, 0)).IsInvertible ∧ blaschkeCurvCoeff W₁ =ᶠ[𝓝 (0, 0)]
        fun p ↦ LinearMap.det (fderiv 𝕜 Φ p : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) *
          blaschkeCurvCoeff W₂ (Φ p) := by
  obtain ⟨σ, hσ⟩ := (isIso_def W₁ W₂).mp h
  obtain ⟨Φ, hΦ0, hΦ, hinv, u, hu, hu0, heq⟩ := (isOrderedIso_iff W₁ (W₂.permute σ)).mp hσ
  refine ⟨Φ, hΦ0, hΦ, hinv, ?_⟩
  filter_upwards [(blaschkeCurvCoeff_rescale W₁ u hu hu0).symm.trans
    (blaschkeCurvCoeff_congr (fun i ↦ (heq i).symm)),
    blaschkeCurvCoeff_pullback (W₂.permute σ) Φ hΦ0 hΦ hinv,
    hΦ.continuousAt.tendsto.eventually (by rw [hΦ0]; exact blaschkeCurvCoeff_permute W₂ σ)] with
    p hp1 hp2 hp3
  rw [hp1, hp2, hp3]
/-- Web-isomorphic planar `3`-webs have vanishing Blaschke curvature germ iff each other do. -/
theorem IsIso.blaschkeCurv_eq_zero_iff {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂) :
    blaschkeCurv W₁ =ᶠ[𝓝 (0, 0)] 0 ↔ blaschkeCurv W₂ =ᶠ[𝓝 (0, 0)] 0 := by
  have imp {A B : PlanarWeb 𝕜 3} (hab : A.IsIso B) (hB : blaschkeCurv B =ᶠ[𝓝 (0, 0)] 0) :
      blaschkeCurv A =ᶠ[𝓝 (0, 0)] 0 := by
    obtain ⟨Φ, hΦ0, hΦ, -, heq⟩ := blaschkeCurvCoeff_of_isIso hab
    have hBc := hB.mono fun p ↦ (blaschkeCurv_eq_zero_iff_coeff B p).mp
    filter_upwards [heq, hΦ.continuousAt.tendsto.eventually (by rw [hΦ0]; exact hBc)] with p hp hBp
    rw [Pi.zero_apply, blaschkeCurv_eq_zero_iff_coeff, hp, hBp, mul_zero]
  exact ⟨imp h.symm, imp h⟩
/-- Web-isomorphic planar `3`-webs have vanishing Blaschke curvature at `(0, 0)` iff each other
do. -/
theorem IsIso.blaschkeCurv_at_zero_eq_zero_iff {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂) :
    blaschkeCurv W₁ (0, 0) = 0 ↔ blaschkeCurv W₂ (0, 0) = 0 := by
  obtain ⟨Φ, hΦ0, -, hinv, heq⟩ := blaschkeCurvCoeff_of_isIso h
  have h0 := heq.self_of_nhds; dsimp only at h0; rw [hΦ0] at h0
  have hJ0 : LinearMap.det (fderiv 𝕜 Φ (0, 0) : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) ≠ 0 := by
    rw [linearMap_det_prod]; exact (isInvertible_prod_iff_det_ne_zero _).mp hinv
  rw [blaschkeCurv_eq_zero_iff_coeff, blaschkeCurv_eq_zero_iff_coeff, h0, mul_eq_zero,
    or_iff_right hJ0]
/-- Scalar-coefficient form of `IsIso.blaschkeCurv_at_zero_eq_zero_iff`. -/
theorem IsIso.blaschkeCurvCoeff_at_zero_eq_zero_iff {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂) :
    blaschkeCurvCoeff W₁ (0, 0) = 0 ↔ blaschkeCurvCoeff W₂ (0, 0) = 0 :=
  (blaschkeCurv_eq_zero_iff_coeff W₁ _).symm.trans <|
    h.blaschkeCurv_at_zero_eq_zero_iff.trans (blaschkeCurv_eq_zero_iff_coeff W₂ _)
end BlaschkeCurvature

section SlopeAndSubwebFormulas
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The planar `3`-web `(dx, dy, dy - p dx)` associated to an analytic nonvanishing slope function
`p : 𝕜 × 𝕜 → 𝕜` at `(0, 0)`. -/
def threeWebOfSlope (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) :
    PlanarWeb 𝕜 3 where
  form := ![dxForm 𝕜, dyForm 𝕜, mkOneForm (-p) (fun _ ↦ 1)]
  analyticAt' i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · rw [dxForm_def]; exact analyticAt_const
    · rw [dyForm_def]; exact analyticAt_const
    · exact analyticAt_mkOneForm hp.neg analyticAt_const
  ne_zero' i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · exact dxForm_ne_zero (0, 0)
    · exact dyForm_ne_zero (0, 0)
    · exact fun h ↦ (one_ne_zero (α := 𝕜)) <| by
        simpa [mkOneForm_apply] using DFunLike.congr_fun h ![(0, (1 : 𝕜))]
  transverse' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [det2_def]
@[simp, grind =] theorem threeWebOfSlope_form_zero (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) :
    (threeWebOfSlope p hp hp0).form 0 = dxForm 𝕜 := by rfl
@[simp, grind =] theorem threeWebOfSlope_form_one (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) :
    (threeWebOfSlope p hp hp0).form 1 = dyForm 𝕜 := by rfl
@[simp, grind =] theorem threeWebOfSlope_form_two (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) :
    (threeWebOfSlope p hp hp0).form 2 = mkOneForm (-p) (fun _ ↦ 1) := by rfl
/-- Explicit formula `chernConn (dx, dy, dy - p dx) = (p_y / p) dy` near `(0, 0)`. -/
theorem chernConn_threeWebOfSlope (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) : chernConn (threeWebOfSlope p hp hp0) =ᶠ[𝓝 (0, 0)]
      fun q ↦ (partialY p q / p q) • dyForm 𝕜 q := by
  let W := threeWebOfSlope p hp hp0
  have hθ0 : normalizedTriple W 0 = mkOneForm p (fun _ ↦ 0) := by ext q v; simp [W, det2_def]
  have hθ1 : normalizedTriple W 1 = -dyForm 𝕜 := by ext q v; simp [W, det2_def]
  refine chernConn_eq_eventually_of_defining ?_ ?_
  · filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0] with q hpq hpne
    have hd0 : DifferentiableAt 𝕜 (mkOneForm p (fun _ ↦ 0)) q :=
      differentiableAt_oneForm_iff.mpr ⟨by simpa using hpq.differentiableAt, by simp⟩
    rw [hθ0, extDeriv_oneForm_apply_basis hd0, coeffX_mkOneForm, coeffY_mkOneForm,
      partialX_const, zero_sub, det2_smul_left, mkOneForm_def, det2_add_right, det2_smul_right,
      det2_smul_right, det2_self, mul_zero, add_zero, det2_antisymm (dyForm 𝕜 q),
      det2_dxForm_dyForm, mul_neg, mul_one, mul_neg, div_mul_cancel₀ _ hpne]
  · refine .of_forall fun q ↦ ?_
    rw [show normalizedTriple (threeWebOfSlope p hp hp0) 1 = -dyForm 𝕜 from hθ1,
      extDeriv_neg_apply]; simp
/-- Explicit Blaschke curvature formula `(p p_{xy} - p_x p_y) / p^2` for `(dx, dy, dy - p dx)`. -/
theorem blaschkeCurvCoeff_threeWebOfSlope (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) : blaschkeCurvCoeff (threeWebOfSlope p hp hp0) =ᶠ[𝓝 (0, 0)]
      fun q ↦ (p q * partialX (partialY p) q - partialX p q * partialY p q) / p q ^ 2 := by
  set γ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 := mkOneForm (fun _ ↦ 0) (fun q ↦ partialY p q / p q)
  have hγ_eq : chernConn (threeWebOfSlope p hp hp0) =ᶠ[𝓝 (0, 0)] γ :=
    (chernConn_threeWebOfSlope p hp hp0).mono fun q hq ↦ by rw [hq]; ext v; simp [γ]
  have hpy_an : AnalyticAt 𝕜 (partialY p) (0, 0) := analyticAt_partialY hp
  have hγ_an : AnalyticAt 𝕜 γ (0, 0) := analyticAt_mkOneForm analyticAt_const (hpy_an.div hp hp0)
  filter_upwards [hγ_eq.extDeriv, hp.eventually_analyticAt, hpy_an.eventually_analyticAt,
    hp.continuousAt.eventually_ne hp0, hγ_an.eventually_analyticAt] with q hdq hpq hpyq hpne hγq
  rw [blaschkeCurvCoeff_def, blaschkeCurv_def, hdq,
    extDeriv_oneForm_apply_basis hγq.differentiableAt, coeffX_mkOneForm, coeffY_mkOneForm,
    partialY_const, sub_zero, partialX_div hpyq.differentiableAt hpq.differentiableAt hpne]; ring
/-- The constant-cross-ratio planar `4`-web `(dx, dy, dy - p dx, dy - C p dx)` associated to a
nonvanishing analytic slope `p` and cross-ratio parameter `C ∉ {0, 1}`. -/
def constCrossRatioWeb3 (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0)
    (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) : PlanarWeb 𝕜 4 where
  form := ![dxForm 𝕜, dyForm 𝕜, mkOneForm (-p) (fun _ ↦ 1),
    mkOneForm (fun q ↦ -(C * p q)) (fun _ ↦ 1)]
  analyticAt' i := by
    fin_cases i
    · rw [dxForm_def]; exact analyticAt_const
    · rw [dyForm_def]; exact analyticAt_const
    · exact analyticAt_mkOneForm hp.neg analyticAt_const
    · exact analyticAt_mkOneForm (analyticAt_const.mul hp).neg analyticAt_const
  ne_zero' i := by
    fin_cases i
    · exact dxForm_ne_zero (0, 0)
    · exact dyForm_ne_zero (0, 0)
    · exact fun h ↦ one_ne_zero (α := 𝕜) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))]
    · exact fun h ↦ one_ne_zero (α := 𝕜) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))]
  transverse' i j hij := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
      rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> decide) with
      rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;>
    first
    | (simp [det2_def]; done)
    | simpa [det2_def] using hp0
    | simpa [det2_def] using neg_ne_zero.mpr hp0
    | simpa [det2_def] using mul_ne_zero hC0 hp0
    | simpa [det2_def] using neg_ne_zero.mpr (mul_ne_zero hC0 hp0)
    | (intro h; apply mul_ne_zero (sub_ne_zero.mpr hC1) hp0;
        simp only [Matrix.cons_val, Matrix.cons_val_zero, det2_def, mkOneForm_apply,
          Pi.neg_apply] at h; linear_combination h)
    | (intro h; apply mul_ne_zero (sub_ne_zero.mpr hC1.symm) hp0;
        simp only [Matrix.cons_val, Matrix.cons_val_zero, det2_def, mkOneForm_apply,
          Pi.neg_apply] at h; linear_combination h)
@[simp, grind =] theorem constCrossRatioWeb3_form_zero (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb3 p hp hp0 C hC0 hC1).form 0 = dxForm 𝕜 := by rfl
@[simp, grind =] theorem constCrossRatioWeb3_form_one (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb3 p hp hp0 C hC0 hC1).form 1 = dyForm 𝕜 := by rfl
@[simp, grind =] theorem constCrossRatioWeb3_form_two (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb3 p hp hp0 C hC0 hC1).form 2 = mkOneForm (-p) (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem constCrossRatioWeb3_form_three (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb3 p hp hp0 C hC0 hC1).form 3 = mkOneForm (fun q ↦ -(C * p q)) (fun _ ↦ 1) :=
  by rfl
/-- All four `3`-subwebs of `(dx, dy, dy - p dx, dy - C p dx)` have identical Blaschke curvature
germ at `(0, 0)`. -/
theorem blaschkeCurv_fourSubwebs_eq (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1) (j : Fin 4) :
    blaschkeCurv ((constCrossRatioWeb3 p hp hp0 C hC0 hC1).subweb j) =ᶠ[𝓝 (0, 0)]
      blaschkeCurv (threeWebOfSlope p hp hp0) := by
  let W₄ := constCrossRatioWeb3 p hp hp0 C hC0 hC1
  have hγ_base := chernConn_threeWebOfSlope p hp hp0
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> decide) with
    rfl | rfl | rfl | rfl
  · let S₀ := W₄.subweb 0
    have hθ0 : normalizedTriple S₀ 0 = fun q ↦ p q • (((C - 1) • dyForm 𝕜) q) := by
      ext q v; rw [normalizedTriple_zero, subweb_form, subweb_form, subweb_form,
        show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
        show (0 : Fin 4).succAbove 2 = 3 from rfl]; simp [W₄, det2_def]; ring
    have hθ1 : normalizedTriple S₀ 1 =
        fun q ↦ p q • (((-C) • mkOneForm (-p) (fun _ ↦ 1)) q) := by
      ext q v; rw [normalizedTriple_one, subweb_form, subweb_form, subweb_form,
        show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
        show (0 : Fin 4).succAbove 2 = 3 from rfl]; simp [W₄, det2_def]; ring
    have hγ₀ : chernConn S₀ =ᶠ[𝓝 (0, 0)]
        fun q ↦ (partialY p q / p q) • dyForm 𝕜 q + (p q)⁻¹ • diffForm p q := by
      refine chernConn_eq_eventually_of_defining ?_ ?_
      · filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0] with q hpq hpne
        have hd_const : DifferentiableAt 𝕜 ((C - 1) • dyForm 𝕜) q := by
          rw [dyForm_def]; exact (differentiableAt_const _).const_smul (C - 1)
        rw [hθ0, extDeriv_smul_oneForm_apply_basis hpq.differentiableAt hd_const,
          extDeriv_smul, ContinuousAlternatingMap.smul_apply, extDeriv_dyForm,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, mul_zero, add_zero]
        simp only [Pi.smul_apply, det2_add_left, det2_smul_left, det2_smul_right, det2_self]
        field_simp [hpne]; ring
      · filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0] with q hpq hpne
        have hmk_d : DifferentiableAt 𝕜 (mkOneForm (-p) (fun _ ↦ 1)) q :=
          differentiableAt_oneForm_iff.mpr ⟨by simpa using hpq.neg.differentiableAt, by simp⟩
        rw [hθ1, extDeriv_smul_oneForm_apply_basis hpq.differentiableAt (hmk_d.const_smul (-C)),
          extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          extDeriv_oneForm_apply_basis hmk_d, coeffX_mkOneForm, coeffY_mkOneForm,
          partialX_const, Pi.neg_def, partialY_neg, zero_sub, neg_neg]
        simp only [Pi.smul_apply, mkOneForm_def, det2_add_left, det2_add_right, det2_smul_left,
          det2_smul_right, det2_self, det2_antisymm (dyForm 𝕜 q) (dxForm 𝕜 q), det2_dxForm_dyForm]
        field_simp [hpne]; ring
    have hlog_an : AnalyticAt 𝕜 (fun q ↦ (p q)⁻¹ • diffForm p q) (0, 0) :=
      (hp.inv hp0).smul (analyticAt_diffForm hp)
    have hdy_an : AnalyticAt 𝕜 (fun q ↦ (partialY p q / p q) • dyForm 𝕜 q) (0, 0) := by
      rw [dyForm_def]; exact ((analyticAt_partialY hp).div hp hp0).smul analyticAt_const
    refine hγ₀.extDeriv.trans (Filter.EventuallyEq.trans ?_ hγ_base.symm.extDeriv)
    filter_upwards [hdy_an.eventually_analyticAt, hlog_an.eventually_analyticAt,
      extDeriv_inv_smul_diffForm_eq_zero hp hp0] with q h1 h2 hl0
    change extDeriv ((fun x ↦ (partialY p x / p x) • dyForm 𝕜 x) +
      fun x ↦ (p x)⁻¹ • diffForm p x) q = _
    rw [extDeriv_add h1.differentiableAt h2.differentiableAt, hl0, Pi.zero_apply, add_zero]
  · let S₁ := W₄.subweb 1
    have hθ0 : normalizedTriple S₁ 0 = mkOneForm (fun q ↦ (C - 1) * p q) (fun _ ↦ 0) := by
      ext q v; rw [normalizedTriple_zero, subweb_form, subweb_form, subweb_form,
        show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
        show (1 : Fin 4).succAbove 2 = 3 from rfl]
      simp [W₄, det2_def, -mul_eq_mul_right_iff]; ring
    have hθ1 : normalizedTriple S₁ 1 = mkOneForm p (fun _ ↦ -1) := by
      ext q v; rw [normalizedTriple_one, subweb_form, subweb_form, subweb_form,
        show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
        show (1 : Fin 4).succAbove 2 = 3 from rfl]; simp [W₄, det2_def]; ring
    have hγ₁ : chernConn S₁ =ᶠ[𝓝 (0, 0)] fun q ↦ (partialY p q / p q) • dyForm 𝕜 q := by
      refine chernConn_eq_eventually_of_defining ?_ ?_
      · filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0] with q hpq hpne
        have hd0 : DifferentiableAt 𝕜 (mkOneForm (fun x ↦ (C - 1) * p x) (fun _ ↦ 0)) q :=
          differentiableAt_oneForm_iff.mpr
            ⟨by simpa using hpq.differentiableAt.const_mul (C - 1), by simp⟩
        rw [hθ0, extDeriv_oneForm_apply_basis hd0, coeffX_mkOneForm, coeffY_mkOneForm,
          partialX_const, partialY_const_mul, zero_sub]
        simp only [mkOneForm_def, det2_add_right, det2_smul_left, det2_smul_right, det2_self,
          det2_antisymm (dyForm 𝕜 q) (dxForm 𝕜 q), det2_dxForm_dyForm]
        field_simp [hpne]; ring
      · filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0] with q hpq hpne
        have hd1 : DifferentiableAt 𝕜 (mkOneForm p (fun _ ↦ -1)) q :=
          differentiableAt_oneForm_iff.mpr ⟨by simpa using hpq.differentiableAt, by simp⟩
        rw [hθ1, extDeriv_oneForm_apply_basis hd1, coeffX_mkOneForm, coeffY_mkOneForm,
          partialX_const, zero_sub]
        simp only [mkOneForm_def, det2_add_right, det2_smul_left, det2_smul_right, det2_self,
          det2_antisymm (dyForm 𝕜 q) (dxForm 𝕜 q), det2_dxForm_dyForm]
        field_simp [hpne]; ring
    exact (hγ₁.trans hγ_base.symm).extDeriv
  · have hCp_an : AnalyticAt 𝕜 (fun q ↦ C * p q) (0, 0) := analyticAt_const.mul hp
    have hCp0 : C * p (0, 0) ≠ 0 := mul_ne_zero hC0 hp0
    have hsub2 : W₄.subweb 2 = threeWebOfSlope (fun q ↦ C * p q) hCp_an hCp0 := by
      ext i q v; fin_cases i <;> simp [W₄, subweb_form, Fin.succAbove]
    rw [show (constCrossRatioWeb3 p hp hp0 C hC0 hC1).subweb 2 = W₄.subweb 2 from rfl, hsub2]
    refine (Filter.EventuallyEq.trans ?_ hγ_base.symm).extDeriv
    filter_upwards [chernConn_threeWebOfSlope (fun q ↦ C * p q) hCp_an hCp0] with q hq
    rw [hq, partialY_const_mul, mul_div_mul_left _ _ hC0]
  · have hsub3 : W₄.subweb 3 = threeWebOfSlope p hp hp0 := by
      ext i q v; fin_cases i <;> simp [W₄, subweb_form, Fin.succAbove]
    rw [show (constCrossRatioWeb3 p hp hp0 C hC0 hC1).subweb 3 = W₄.subweb 3 from rfl, hsub3]
/-- First-integral Blaschke curvature formula for a coordinate `3`-web `(x, y, f)`:
`blaschkeCurvCoeff` equals `(p p_{xy} - p_x p_y) / p^2` for `p = -f_x / f_y`. -/
theorem blaschkeCurvCoeff_ofFirstIntegrals_coord (f : 𝕜 × 𝕜 → 𝕜)
    (hf : ∀ i : Fin 3, AnalyticAt 𝕜 (![Prod.fst, Prod.snd, f] i) (0, 0))
    (hdf : ∀ i : Fin 3, fderiv 𝕜 (![Prod.fst, Prod.snd, f] i) (0, 0) ≠ 0)
    (htrans : ∀ i j : Fin 3, i ≠ j → det2 (diffForm (![Prod.fst, Prod.snd, f] i) (0, 0))
      (diffForm (![Prod.fst, Prod.snd, f] j) (0, 0)) ≠ 0) :
    blaschkeCurvCoeff (ofFirstIntegrals ![Prod.fst, Prod.snd, f] hf hdf htrans) =ᶠ[𝓝 (0, 0)]
      let p : 𝕜 × 𝕜 → 𝕜 := fun q ↦ -partialX f q / partialY f q
      fun q ↦ (p q * partialX (partialY p) q - partialX p q * partialY p q) / p q ^ 2 := by
  have hf_an : AnalyticAt 𝕜 f (0, 0) := hf 2
  have hfy0 : partialY f (0, 0) ≠ 0 := by
    have ht02 := htrans 0 2 (by decide); dsimp at ht02
    rwa [diffForm_fst, diffForm_eq_mkOneForm hf_an.differentiableAt, mkOneForm_def,
      det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
      det2_dxForm_dyForm, mul_one] at ht02
  have hfx0 : partialX f (0, 0) ≠ 0 := by
    have ht12 := htrans 1 2 (by decide); dsimp at ht12
    rw [diffForm_snd, diffForm_eq_mkOneForm hf_an.differentiableAt, mkOneForm_def,
      det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
      det2_antisymm (dyForm 𝕜 (0, 0)), det2_dxForm_dyForm, mul_neg, mul_one] at ht12
    exact neg_ne_zero.mp ht12
  let p : 𝕜 × 𝕜 → 𝕜 := fun q ↦ -partialX f q / partialY f q
  have hp_an : AnalyticAt 𝕜 p (0, 0) :=
    (analyticAt_partialX hf_an).neg.div (analyticAt_partialY hf_an) hfy0
  have hp0 : p (0, 0) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hfx0) hfy0
  let lam : Fin 3 → (𝕜 × 𝕜) → 𝕜 := ![fun _ ↦ 1, fun _ ↦ 1, partialY f]
  have hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0) := fun i ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
      first | exact analyticAt_const | exact analyticAt_partialY hf_an
  have hlam0 : ∀ i, lam i (0, 0) ≠ 0 := fun i ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
      first | exact one_ne_zero | exact hfy0
  have heq : ∀ i, (ofFirstIntegrals ![Prod.fst, Prod.snd, f] hf hdf htrans).form i =ᶠ[𝓝 (0, 0)]
      ((threeWebOfSlope p hp_an hp0).rescale lam hlam hlam0).form i := fun i ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · exact .of_forall fun q ↦ by simp [ofFirstIntegrals_form, diffForm_fst, lam]
    · exact .of_forall fun q ↦ by simp [ofFirstIntegrals_form, diffForm_snd, lam]
    · filter_upwards [hf_an.eventually_analyticAt,
        (analyticAt_partialY hf_an).continuousAt.eventually_ne hfy0] with q hfq hfyq
      rw [ofFirstIntegrals_form, rescale_form, threeWebOfSlope_form_two]; dsimp [lam]
      rw [diffForm_eq_mkOneForm hfq.differentiableAt]; ext v
      simp only [mkOneForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Pi.neg_apply, p]
      field_simp [hfyq]
  exact (blaschkeCurvCoeff_congr heq).trans
    ((blaschkeCurvCoeff_rescale (threeWebOfSlope p hp_an hp0) lam hlam hlam0).trans
      (blaschkeCurvCoeff_threeWebOfSlope p hp_an hp0))
end SlopeAndSubwebFormulas

section HexagonalCharacterization
variable {𝕜 : Type*} [RCLike 𝕜]
/-- **2D Analytic Poincaré Lemma**: every closed analytic planar `1`-form `ω` at `p₀` admits an
analytic primitive `g` vanishing at `p₀` with `diffForm g =ᶠ[𝓝 p₀] ω`. -/
theorem exists_analyticAt_diffForm_eq_of_extDeriv_eq_zero
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p₀ : 𝕜 × 𝕜}
    (hω : AnalyticAt 𝕜 ω p₀) (hcl : extDeriv ω =ᶠ[𝓝 p₀] 0) :
    ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g p₀ ∧ g p₀ = 0 ∧ diffForm g =ᶠ[𝓝 p₀] ω := by
  let e : ((𝕜 × 𝕜) →L[𝕜] 𝕜) ≃ₗᵢ[𝕜] ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let ωL : (𝕜 × 𝕜) → (𝕜 × 𝕜) →L[𝕜] 𝕜 := fun q ↦ e.symm (ω q)
  have hωL_apply (q v : 𝕜 × 𝕜) : ωL q v = ω q ![v] :=
    congrArg (ω q) (funext fun i ↦ by fin_cases i; rfl)
  have hωL_an : AnalyticAt 𝕜 ωL p₀ := (e.symm.toContinuousLinearEquiv.analyticAt _).comp hω
  obtain ⟨r₁, hr₁, hb_ω⟩ := hω.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hb_ωL⟩ := hωL_an.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hb_cl⟩ := Metric.eventually_nhds_iff_ball.mp hcl
  let R : ℝ := min (min r₁ r₂) r₃; have hR : 0 < R := lt_min (lt_min hr₁ hr₂) hr₃
  let s : Set (𝕜 × 𝕜) := Metric.ball p₀ R; have hso : IsOpen s := Metric.isOpen_ball
  have hp₀s : p₀ ∈ s := Metric.mem_ball_self hR
  have hω_s : AnalyticOnNhd 𝕜 ω s :=
    hb_ω.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have hωL_s : AnalyticOnNhd 𝕜 ωL s :=
    hb_ωL.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
  have hcl_s : ∀ q ∈ s, extDeriv ω q = 0 :=
    fun q hq ↦ hb_cl q (Metric.ball_subset_ball (min_le_right _ _) hq)
  let g : 𝕜 × 𝕜 → 𝕜 := fun p ↦ ∫ᶜ x in Path.segment p₀ p, ωL x
  have hg0 : g p₀ = 0 := by simp [g, Path.segment_same]
  set L : ℝ → (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜) := fun t ↦ (t : 𝕜) • ContinuousLinearMap.id 𝕜 (𝕜 × 𝕜)
  have hLc : Continuous L := by fun_prop
  have hL1 : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := .of_forall fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; refine (L t).opNorm_le_bound zero_le_one fun v ↦ ?_
    simpa [L, norm_smul, abs_of_nonneg (le_of_lt ht.1)] using
      mul_le_of_le_one_left (norm_nonneg v) ht.2
  have hIX_an : AnalyticAt 𝕜 (fun p ↦ ∫ t in (0 : ℝ)..1, coeffX ω (p₀ + L t (p - p₀))) p₀ :=
    (analyticAt_oneForm_iff.mp hω).1.intervalIntegral_comp hLc.aestronglyMeasurable hL1
  have hIY_an : AnalyticAt 𝕜 (fun p ↦ ∫ t in (0 : ℝ)..1, coeffY ω (p₀ + L t (p - p₀))) p₀ :=
    (analyticAt_oneForm_iff.mp hω).2.intervalIntegral_comp hLc.aestronglyMeasurable hL1
  have hg_formula : g =ᶠ[𝓝 p₀] fun p ↦
      (p.1 - p₀.1) * (∫ t in (0 : ℝ)..1, coeffX ω (p₀ + L t (p - p₀))) +
      (p.2 - p₀.2) * (∫ t in (0 : ℝ)..1, coeffY ω (p₀ + L t (p - p₀))) := by
    filter_upwards [hso.mem_nhds hp₀s] with p hp
    rw [show g p = ∫ t in (0 : ℝ)..1, ωL (AffineMap.lineMap p₀ p t) (p - p₀) from
      curveIntegral_segment ωL p₀ p]
    have hline (t : ℝ) : AffineMap.lineMap p₀ p t = p₀ + L t (p - p₀) := by
      rw [AffineMap.lineMap_apply_module', RCLike.real_smul_eq_coe_smul (K := 𝕜), add_comm]; rfl
    have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : p₀ + L t (p - p₀) ∈ s := by
      rw [← hline t]; exact (convex_ball p₀ R).lineMap_mem hp₀s hp ht
    have hcx_int : IntervalIntegrable (fun t : ℝ ↦ coeffX ω (p₀ + L t (p - p₀))) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht ↦
        ((analyticAt_oneForm_iff.mp (hω_s _ (hseg t ht))).1.continuousAt.comp
          (f := fun r : ℝ ↦ p₀ + L r (p - p₀)) (by fun_prop)).continuousWithinAt
    have hcy_int : IntervalIntegrable (fun t : ℝ ↦ coeffY ω (p₀ + L t (p - p₀))) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht ↦
        ((analyticAt_oneForm_iff.mp (hω_s _ (hseg t ht))).2.continuousAt.comp
          (f := fun r : ℝ ↦ p₀ + L r (p - p₀)) (by fun_prop)).continuousWithinAt
    have hcongr : ∫ t in (0 : ℝ)..1, ωL (AffineMap.lineMap p₀ p t) (p - p₀) =
        ∫ t in (0 : ℝ)..1, ((p.1 - p₀.1) • coeffX ω (p₀ + L t (p - p₀)) +
          (p.2 - p₀.2) • coeffY ω (p₀ + L t (p - p₀))) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [hline t, hωL_apply, oneForm_eval_eq]; simp [coeffX_def, coeffY_def, smul_eq_mul]
    have hadd := intervalIntegral.integral_add
      (f := fun t : ℝ ↦ (p.1 - p₀.1) • coeffX ω (p₀ + L t (p - p₀)))
      (g := fun t : ℝ ↦ (p.2 - p₀.2) • coeffY ω (p₀ + L t (p - p₀)))
      (hcx_int.smul (p.1 - p₀.1)) (hcy_int.smul (p.2 - p₀.2))
    rw [hcongr, hadd, intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      smul_eq_mul, smul_eq_mul]
  have hg_an : AnalyticAt 𝕜 g p₀ := (analyticAt_congr hg_formula.symm).mp <|
    (((analyticAt_fst.sub analyticAt_const).mul hIX_an).add
      ((analyticAt_snd.sub analyticAt_const).mul hIY_an))
  refine ⟨g, hg_an, hg0, ?_⟩
  filter_upwards [hso.mem_nhds hp₀s] with p hp
  let dω : (𝕜 × 𝕜) → (𝕜 × 𝕜) →L[ℝ] (𝕜 × 𝕜) →L[𝕜] 𝕜 := fun q ↦ (fderiv 𝕜 ωL q).restrictScalars ℝ
  have hdω_has : ∀ q ∈ s, HasFDerivWithinAt ωL (dω q) s q := fun q hq ↦
    ((hωL_s q hq).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdω_symm : ∀ q ∈ s, ∀ u ∈ tangentConeAt ℝ s q, ∀ v ∈ tangentConeAt ℝ s q,
      dω q u v = dω q v u := by
    intro q hq u _ v _; dsimp [dω]
    have hex := DFunLike.congr_fun (hcl_s q hq) ![u, v]
    rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      extDeriv_apply (hω_s q hq).differentiableAt, Fin.sum_univ_two] at hex
    have hrm0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by ext i : 1; fin_cases i; rfl
    have hrm1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by ext i : 1; fin_cases i; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1] at hex
    have hev (w z : 𝕜 × 𝕜) : fderiv 𝕜 (fun x ↦ ω x ![w]) q z = fderiv 𝕜 ωL q z w := by
      rw [show (fun x ↦ ω x ![w]) = (ContinuousLinearMap.apply 𝕜 𝕜 w) ∘ ωL from
        funext fun x ↦ (hωL_apply x w).symm]
      simpa using DFunLike.congr_fun ((ContinuousLinearMap.apply 𝕜 𝕜 w).hasFDerivAt.comp q
        (hωL_s q hq).differentiableAt.hasFDerivAt).fderiv z
    rw [hev v u, hev u v] at hex; exact eq_of_add_neg_eq_zero hex
  have hfd : fderiv 𝕜 g p = ωL p :=
    (((convex_ball p₀ R).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      hdω_has hdω_symm hp₀s hp).hasFDerivAt (hso.mem_nhds hp)).fderiv
  ext v; rw [diffForm_apply, hfd, hωL_apply]
  exact congrArg (ω p) (funext fun i ↦ by fin_cases i; rfl)
/-- A planar `3`-web `W` is **hexagonal** if it is web-isomorphic to `standardHexagonalWeb 𝕜`. -/
def IsHexagonal (W : PlanarWeb 𝕜 3) : Prop := W.IsIso (standardHexagonalWeb 𝕜)
/-- Definitional unfolding of `IsHexagonal`. -/
theorem isHexagonal_def (W : PlanarWeb 𝕜 3) :
    W.IsHexagonal ↔ W.IsIso (standardHexagonalWeb 𝕜) := Iff.rfl
/-- Web isomorphism preserves `IsHexagonal`. -/
theorem IsIso.isHexagonal_iff {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂) :
    W₁.IsHexagonal ↔ W₂.IsHexagonal := ⟨fun h1 ↦ h.symm.trans h1, fun h2 ↦ h.trans h2⟩
@[simp] theorem isHexagonal_standardHexagonalWeb : (standardHexagonalWeb 𝕜).IsHexagonal := .refl _
/-- The Chern connection of `standardHexagonalWeb 𝕜` vanishes identically. -/
@[simp] theorem chernConn_standardHexagonalWeb : chernConn (standardHexagonalWeb 𝕜) = 0 := by
  have h0 : normalizedTriple (standardHexagonalWeb 𝕜) 0 = dxForm 𝕜 := by ext p v; simp [det2_def]
  have h1 : normalizedTriple (standardHexagonalWeb 𝕜) 1 = -dyForm 𝕜 := by ext p v; simp [det2_def]
  ext p v; rw [chernConn_def, h0, h1, extDeriv_neg_apply, extDeriv_dxForm, extDeriv_dyForm]; simp
/-- The Blaschke curvature `2`-form of `standardHexagonalWeb 𝕜` vanishes identically. -/
@[simp] theorem blaschkeCurv_standardHexagonalWeb : blaschkeCurv (standardHexagonalWeb 𝕜) = 0 := by
  rw [blaschkeCurv_def, chernConn_standardHexagonalWeb]
  ext p v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
@[simp] theorem blaschkeCurvCoeff_standardHexagonalWeb (p : 𝕜 × 𝕜) :
    blaschkeCurvCoeff (standardHexagonalWeb 𝕜) p = 0 := by simp [blaschkeCurvCoeff_def]
/-- **Blaschke's Hexagonal Characterization**: a planar `3`-web germ `W` over `[RCLike 𝕜]` is
hexagonal (`W.IsIso (standardHexagonalWeb 𝕜)`) iff its Blaschke curvature vanishes near `(0, 0)`. -/
theorem isHexagonal_iff_blaschkeCurv_eq_zero (W : PlanarWeb 𝕜 3) :
    W.IsHexagonal ↔ blaschkeCurv W =ᶠ[𝓝 (0, 0)] 0 := by
  refine ⟨fun h ↦ h.blaschkeCurv_eq_zero_iff.mpr (by simp [blaschkeCurv_standardHexagonalWeb]),
    fun hcurv ↦ ?_⟩
  obtain ⟨h, hh_an, hh0, hdh⟩ :=
    exists_analyticAt_diffForm_eq_of_extDeriv_eq_zero (analyticAt_chernConn W) hcurv
  let expNeg : 𝕜 → 𝕜 := fun z ↦ NormedSpace.exp (-z)
  have hexp_an (z : 𝕜) : AnalyticAt 𝕜 expNeg z :=
    (NormedSpace.exp_analytic (-z)).comp analyticAt_id.neg
  have hexp_deriv (z : 𝕜) : deriv expNeg z = -expNeg z := by
    simpa [expNeg, smul_eq_mul] using (hasDerivAt_exp_smul_const (-1 : 𝕜) z).deriv
  let u : 𝕜 × 𝕜 → 𝕜 := fun p ↦ expNeg (h p)
  have hu_an : AnalyticAt 𝕜 u (0, 0) := (hexp_an (h (0, 0))).comp hh_an
  have hu0 : u (0, 0) = 1 := by simp [u, expNeg, hh0]
  have hdu : diffForm u =ᶠ[𝓝 (0, 0)] fun p ↦ (-u p) • chernConn W p := by
    filter_upwards [hh_an.eventually_analyticAt, hdh] with p hhp hdhp
    change diffForm (fun q ↦ expNeg (h q)) p = (-u p) • chernConn W p
    rw [diffForm_comp_univariate (hexp_an (h p)).differentiableAt hhp.differentiableAt,
      hexp_deriv (h p), hdhp]
  let η : Fin 3 → (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 := fun i p ↦ u p • normalizedTriple W i p
  have hη_an (i : Fin 3) : AnalyticAt 𝕜 (η i) (0, 0) := hu_an.smul (analyticAt_normalizedTriple W i)
  have hη_closed (i : Fin 3) : extDeriv (η i) =ᶠ[𝓝 (0, 0)] 0 := by
    filter_upwards [hu_an.eventually_analyticAt,
      (analyticAt_normalizedTriple W i).eventually_analyticAt, hdu, chernConn_defining W i] with
      p hup hθp hdup hcp
    rw [Pi.zero_apply, twoForm_eq_zero_iff_apply_basis,
      extDeriv_smul_oneForm_apply_basis hup.differentiableAt hθp.differentiableAt,
      hdup, hcp, det2_smul_left, neg_mul, neg_add_cancel]
  obtain ⟨X, hX_an, hX0, hdX⟩ :=
    exists_analyticAt_diffForm_eq_of_extDeriv_eq_zero (hη_an 0) (hη_closed 0)
  obtain ⟨Y, hY_an, hY0, hdY⟩ := exists_analyticAt_diffForm_eq_of_extDeriv_eq_zero (hη_an 1).neg
      ((hη_closed 1).mono fun p hp ↦ by rw [extDeriv_neg_apply, hp, Pi.zero_apply, neg_zero])
  let Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun p ↦ (X p, Y p)
  have hΦ0 : Φ (0, 0) = (0, 0) := by simp [Φ, hX0, hY0]
  have hΦ_an : AnalyticAt 𝕜 Φ (0, 0) := hX_an.prod hY_an
  have hpb_dx : pullbackOneForm Φ (dxForm 𝕜) =ᶠ[𝓝 (0, 0)] diffForm X :=
    hΦ_an.eventually_analyticAt.mono fun _ hΦp ↦ by
      rw [← diffForm_fst]; exact pullbackOneForm_diffForm hΦp.differentiableAt differentiableAt_fst
  have hpb_dy : pullbackOneForm Φ (dyForm 𝕜) =ᶠ[𝓝 (0, 0)] diffForm Y :=
    hΦ_an.eventually_analyticAt.mono fun _ hΦp ↦ by
      rw [← diffForm_snd]; exact pullbackOneForm_diffForm hΦp.differentiableAt differentiableAt_snd
  have hΦ_inv : (fderiv 𝕜 Φ (0, 0)).IsInvertible := by
    rw [isInvertible_prod_iff_det_ne_zero, ← linearMap_det_prod]
    have hd_det := det2_compContinuousLinearMap (fderiv 𝕜 Φ (0, 0))
      (dxForm 𝕜 (Φ (0, 0))) (dyForm 𝕜 (Φ (0, 0)))
    rw [det2_dxForm_dyForm, mul_one] at hd_det
    rw [← hd_det, ← pullbackOneForm_def, ← pullbackOneForm_def, hpb_dx.self_of_nhds,
      hpb_dy.self_of_nhds, hdX.self_of_nhds, hdY.self_of_nhds, Pi.neg_apply, det2_neg_right]
    dsimp only [η]; rw [hu0, one_smul, one_smul]
    exact neg_ne_zero.mpr (det2_normalizedTriple_ne_zero W (by decide))
  refine IsIso.of_isOrderedIso ((isOrderedIso_def W (standardHexagonalWeb 𝕜)).mpr
    ⟨Φ, ![fun p ↦ u p * det2 (W.form 1 p) (W.form 2 p),
      fun p ↦ -(u p * det2 (W.form 2 p) (W.form 0 p)),
      fun p ↦ u p * det2 (W.form 0 p) (W.form 1 p)],
      hΦ0, hΦ_an, hΦ_inv, ?_, ?_, ?_⟩)
  · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · exact hu_an.mul (analyticAt_det2 (W.analyticAt 1) (W.analyticAt 2))
    · exact (hu_an.mul (analyticAt_det2 (W.analyticAt 2) (W.analyticAt 0))).neg
    · exact hu_an.mul (analyticAt_det2 (W.analyticAt 0) (W.analyticAt 1))
  · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · dsimp; rw [hu0, one_mul]; exact W.transverse (by decide)
    · dsimp; rw [hu0, one_mul]; exact neg_ne_zero.mpr (W.transverse (by decide))
    · dsimp; rw [hu0, one_mul]; exact W.transverse (by decide)
  · intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · exact (hpb_dx.trans hdX).mono fun p hp ↦ by
        rw [standardHexagonalWeb_form_zero, hp]; simp [η, smul_smul]
    · exact (hpb_dy.trans hdY).mono fun p hp ↦ by
        rw [standardHexagonalWeb_form_one, hp]; ext v; simp [η]; ring
    · filter_upwards [hpb_dx, hpb_dy, hdX, hdY] with p hdxp hdyp hx hy
      rw [standardHexagonalWeb_form_two,
        show (fun q ↦ dyForm 𝕜 q - dxForm 𝕜 q) = dyForm 𝕜 + (-dxForm 𝕜) from by
          ext q v; simp [sub_eq_add_neg],
        pullbackOneForm_add, pullbackOneForm_neg, Pi.neg_apply, hdxp, hdyp, hx, hy]
      have hη2 : (-η 1) p + -η 0 p = η 2 p := by
        ext v; have hv := DFunLike.congr_fun (normalizedTriple_sum_eq_zero W p) v
        rw [Fin.sum_univ_three] at hv
        simp only [η, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul] at hv ⊢
        linear_combination -u p * hv
      rw [hη2]; simp [η, smul_smul]
/-- Scalar-coefficient version of `isHexagonal_iff_blaschkeCurv_eq_zero`. -/
theorem isHexagonal_iff_blaschkeCurvCoeff_eq_zero (W : PlanarWeb 𝕜 3) :
    W.IsHexagonal ↔ blaschkeCurvCoeff W =ᶠ[𝓝 (0, 0)] 0 :=
  (isHexagonal_iff_blaschkeCurv_eq_zero W).trans
    ⟨fun h ↦ h.mono fun p ↦ (blaschkeCurv_eq_zero_iff_coeff W p).mp,
      fun h ↦ h.mono fun p ↦ (blaschkeCurv_eq_zero_iff_coeff W p).mpr⟩
end HexagonalCharacterization

section PickCubicInvariant
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The relative Blaschke curvature density `blaschkeCurvCoeff W p / det2 (θ₀ p) (θ₁ p)`. -/
def blaschkeDensity (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : 𝕜 :=
  blaschkeCurvCoeff W p / det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p)
/-- Definitional unfolding of `blaschkeDensity`. -/
theorem blaschkeDensity_def (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : blaschkeDensity W p =
    blaschkeCurvCoeff W p / det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p) := by rfl
/-- Pick's gauge-invariant `1`-form `k⁻¹ dk + 2 γ` of a non-hexagonal planar `3`-web `W`. -/
def pickOneForm (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  (blaschkeDensity W p)⁻¹ • diffForm (blaschkeDensity W) p + (2 : 𝕜) • chernConn W p
/-- Definitional unfolding of `pickOneForm`. -/
theorem pickOneForm_def (W : PlanarWeb 𝕜 3) (p : 𝕜 × 𝕜) : pickOneForm W p =
    (blaschkeDensity W p)⁻¹ • diffForm (blaschkeDensity W) p + (2 : 𝕜) • chernConn W p := by rfl
/-- The `i`-th normalized coframe component of `pickOneForm W` at `(0, 0)`. -/
def pickCoord (W : PlanarWeb 𝕜 3) (i : Fin 3) : 𝕜 :=
  det2 (pickOneForm W (0, 0)) (normalizedTriple W i (0, 0)) /
    det2 (normalizedTriple W 0 (0, 0)) (normalizedTriple W 1 (0, 0))
/-- Definitional unfolding of `pickCoord`. -/
theorem pickCoord_def (W : PlanarWeb 𝕜 3) (i : Fin 3) : pickCoord W i =
    det2 (pickOneForm W (0, 0)) (normalizedTriple W i (0, 0)) /
      det2 (normalizedTriple W 0 (0, 0)) (normalizedTriple W 1 (0, 0)) := by rfl
/-- **Pick's cubic invariant** `((u₀² + u₁² + u₂²) / k(0, 0))²` at `(0, 0)`. -/
def pickCubicInvariant (W : PlanarWeb 𝕜 3) : 𝕜 :=
  ((pickCoord W 0 ^ 2 + pickCoord W 1 ^ 2 + pickCoord W 2 ^ 2) / blaschkeDensity W (0, 0)) ^ 2
/-- Definitional unfolding of `pickCubicInvariant`. -/
theorem pickCubicInvariant_def (W : PlanarWeb 𝕜 3) :
    pickCubicInvariant W = ((pickCoord W 0 ^ 2 + pickCoord W 1 ^ 2 + pickCoord W 2 ^ 2) /
      blaschkeDensity W (0, 0)) ^ 2 := by rfl
private lemma analyticAt_blaschkeDensity (W : PlanarWeb 𝕜 3) :
    AnalyticAt 𝕜 (blaschkeDensity W) (0, 0) :=
  (analyticAt_blaschkeCurvCoeff W).div (analyticAt_det2 (analyticAt_normalizedTriple W 0)
    (analyticAt_normalizedTriple W 1)) (det2_normalizedTriple_ne_zero W (by decide))
private lemma pickCubicInvariant_congr {W₁ W₂ : PlanarWeb 𝕜 3}
    (h : ∀ i, W₁.form i =ᶠ[𝓝 (0, 0)] W₂.form i) :
    pickCubicInvariant W₁ = pickCubicInvariant W₂ := by
  have hn (i : Fin 3) := normalizedTriple_congr h i
  have hk : blaschkeDensity W₁ =ᶠ[𝓝 (0, 0)] blaschkeDensity W₂ := by
    filter_upwards [blaschkeCurvCoeff_congr h, hn 0, hn 1] with p hpK hp0 hp1
    rw [blaschkeDensity_def, blaschkeDensity_def, hpK, hp0, hp1]
  have hdf : diffForm (blaschkeDensity W₁) (0, 0) = diffForm (blaschkeDensity W₂) (0, 0) := by
    ext v; rw [diffForm_apply, diffForm_apply, hk.fderiv_eq]
  have hπ : pickOneForm W₁ (0, 0) = pickOneForm W₂ (0, 0) := by
    rw [pickOneForm_def, pickOneForm_def, hk.self_of_nhds, hdf, (chernConn_congr h).self_of_nhds]
  have hu (i : Fin 3) : pickCoord W₁ i = pickCoord W₂ i := by
    rw [pickCoord_def, pickCoord_def, hπ, (hn i).self_of_nhds, (hn 0).self_of_nhds,
      (hn 1).self_of_nhds]
  rw [pickCubicInvariant_def, pickCubicInvariant_def, hu 0, hu 1, hu 2, hk.self_of_nhds]
private lemma det2_normalizedTriple_swap (W : PlanarWeb 𝕜 3) {a b : Fin 3} (hab : a ≠ b)
    (p : 𝕜 × 𝕜) : det2 (normalizedTriple (W.permute (Equiv.swap a b)) 0 p)
      (normalizedTriple (W.permute (Equiv.swap a b)) 1 p) =
      -det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p) := by
  have h2 : normalizedTriple W 2 p = -normalizedTriple W 0 p - normalizedTriple W 1 p := by
    ext v; have hs := DFunLike.congr_fun (normalizedTriple_sum_eq_zero W p) v
    rw [Fin.sum_univ_three] at hs
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hs ⊢
    linear_combination hs
  rw [normalizedTriple_swap_eq W hab 0 p, normalizedTriple_swap_eq W hab 1 p,
    det2_neg_left, det2_neg_right, neg_neg]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> decide) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> decide) with rfl | rfl | rfl <;>
    (try exact absurd rfl hab)
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, det2_antisymm]
  · simp [Equiv.swap_apply_def, h2, sub_eq_add_neg, det2_add_left]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_left, det2_antisymm]
  · simp [Equiv.swap_apply_def, h2, sub_eq_add_neg, det2_add_right]
  · simp [Equiv.swap_apply_def, h2, sub_eq_add_neg, det2_add_left]
  · simp [Equiv.swap_apply_def, h2, sub_eq_add_neg, det2_add_right]
private lemma det2_normalizedTriple_permute (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3))
    (p : 𝕜 × 𝕜) : det2 (normalizedTriple (W.permute σ) 0 p) (normalizedTriple (W.permute σ) 1 p) =
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) * det2 (normalizedTriple W 0 p) (normalizedTriple W 1 p) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing W with
  | one => simp
  | swap_mul τ a b hab ih =>
    rw [← permute_mul, ih (W.permute (Equiv.swap a b)),
      det2_normalizedTriple_swap W hab p, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
      neg_one_mul, mul_neg, neg_mul]
private lemma pickCubicInvariant_permute (W : PlanarWeb 𝕜 3) (σ : Equiv.Perm (Fin 3)) :
    pickCubicInvariant (W.permute σ) = pickCubicInvariant W := by
  set ε : 𝕜 := ((Equiv.Perm.sign σ : ℤ) : 𝕜)
  have hε_sq : ε ^ 2 = 1 := by
    dsimp [ε]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hε_ne : ε ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hε_sq, h0, zero_pow two_ne_zero])
  have hε_inv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hk_eq : blaschkeDensity (W.permute σ) =ᶠ[𝓝 (0, 0)] fun p ↦ ε * blaschkeDensity W p := by
    filter_upwards [blaschkeCurvCoeff_permute W σ] with p hp
    rw [blaschkeDensity_def, hp, det2_normalizedTriple_permute W σ p,
      div_mul_eq_div_div_swap, ← blaschkeDensity_def, div_eq_mul_inv _ ε, hε_inv, mul_comm]
  have hdf : diffForm (blaschkeDensity (W.permute σ)) (0, 0) =
      diffForm (fun p ↦ ε * blaschkeDensity W p) (0, 0) := by
    ext v; rw [diffForm_apply, diffForm_apply, hk_eq.fderiv_eq]
  have hπ : pickOneForm (W.permute σ) (0, 0) = pickOneForm W (0, 0) := by
    rw [pickOneForm_def, pickOneForm_def, hk_eq.self_of_nhds, hdf,
      inv_smul_diffForm_const_mul hε_ne, (chernConn_permute W σ).self_of_nhds]
  have hu (i : Fin 3) : pickCoord (W.permute σ) i = pickCoord W (σ i) := by
    rw [pickCoord_def, hπ, normalizedTriple_permute_eq W σ i,
      det2_normalizedTriple_permute W σ, det2_smul_right, mul_div_mul_left _ _ hε_ne,
      pickCoord_def]
  have hsum : pickCoord (W.permute σ) 0 ^ 2 + pickCoord (W.permute σ) 1 ^ 2 +
      pickCoord (W.permute σ) 2 ^ 2 =
      pickCoord W 0 ^ 2 + pickCoord W 1 ^ 2 + pickCoord W 2 ^ 2 := by
    simp only [hu]
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ (fun i : Fin 3 ↦ pickCoord W i ^ 2)
  rw [pickCubicInvariant_def, hsum, hk_eq.self_of_nhds]; dsimp only
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ ε, hε_inv, mul_pow, hε_sq, mul_one,
    ← pickCubicInvariant_def]
private lemma pickCubicInvariant_of_pullback_smul {A B : PlanarWeb 𝕜 3}
    {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜} {M : 𝕜 × 𝕜 → 𝕜} (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hD0 : LinearMap.det (fderiv 𝕜 Φ (0, 0) :
      (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) ≠ 0)
    (hM_an : AnalyticAt 𝕜 M (0, 0)) (hM0 : M (0, 0) ≠ 0) (hk : blaschkeCurvCoeff B (0, 0) ≠ 0)
    (hθ : ∀ i, normalizedTriple A i (0, 0) = M (0, 0) • pullbackOneForm Φ (normalizedTriple B i)
      (0, 0))
    (hk_eq : blaschkeDensity A =ᶠ[𝓝 (0, 0)] fun p ↦ ((M p)⁻¹ * (M p)⁻¹) * blaschkeDensity B (Φ p))
    (hγ0 : chernConn A (0, 0) = pullbackOneForm Φ (chernConn B) (0, 0) +
      (M (0, 0))⁻¹ • diffForm M (0, 0)) :
    pickCubicInvariant A = pickCubicInvariant B := by
  have hd_ne := det2_normalizedTriple_ne_zero B (i := 0) (j := 1) (by decide)
  have hk0 : blaschkeDensity B (0, 0) ≠ 0 := div_ne_zero hk hd_ne
  have hdf : diffForm (blaschkeDensity A) (0, 0) =
      diffForm (fun p ↦ ((M p)⁻¹ * (M p)⁻¹) * blaschkeDensity B (Φ p)) (0, 0) := by
    ext v; rw [diffForm_apply, diffForm_apply, hk_eq.fderiv_eq]
  have hMinv_d : DifferentiableAt 𝕜 (fun p ↦ (M p)⁻¹) (0, 0) := hM_an.differentiableAt.fun_inv hM0
  have hkΦ_an : AnalyticAt 𝕜 (fun p ↦ blaschkeDensity B (Φ p)) (0, 0) :=
    (analyticAt_blaschkeDensity B).comp_of_eq hΦ hΦ0
  have hkΦ_df : diffForm (fun p ↦ blaschkeDensity B (Φ p)) (0, 0) =
      pullbackOneForm Φ (diffForm (blaschkeDensity B)) (0, 0) := by
    change diffForm (blaschkeDensity B ∘ Φ) (0, 0) = _
    exact (pullbackOneForm_diffForm hΦ.differentiableAt
      (by rw [hΦ0]; exact (analyticAt_blaschkeDensity B).differentiableAt)).symm
  have hπ : pickOneForm A (0, 0) = pullbackOneForm Φ (pickOneForm B) (0, 0) := by
    rw [pickOneForm_def, hk_eq.self_of_nhds, hdf]; dsimp only
    rw [inv_smul_diffForm_mul (hMinv_d.fun_mul hMinv_d) hkΦ_an.differentiableAt
        (mul_ne_zero (inv_ne_zero hM0) (inv_ne_zero hM0)) (by rw [hΦ0]; exact hk0),
      inv_smul_diffForm_mul hMinv_d hMinv_d (inv_ne_zero hM0) (inv_ne_zero hM0),
      inv_smul_diffForm_inv hM_an.differentiableAt hM0, hkΦ_df, hγ0]
    ext v; simp only [pickOneForm_def, pullbackOneForm_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hΦ0]
    ring
  have hu (i : Fin 3) : pickCoord A i = (M (0, 0))⁻¹ * pickCoord B i := by
    rw [pickCoord_def, hπ, hθ i, hθ 0, hθ 1, det2_smul_right, det2_smul_left, det2_smul_right,
      pullbackOneForm_def, pullbackOneForm_def, pullbackOneForm_def, pullbackOneForm_def,
      det2_compContinuousLinearMap, det2_compContinuousLinearMap, hΦ0, pickCoord_def]
    field_simp [hM0, hD0, hd_ne]
  rw [pickCubicInvariant_def, hu 0, hu 1, hu 2, hk_eq.self_of_nhds]; dsimp only
  rw [hΦ0, pickCubicInvariant_def]; congr 1; field_simp [hM0, hk0]
private lemma pickCubicInvariant_rescale (W : PlanarWeb 𝕜 3) (lam : Fin 3 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0)
    (hk : blaschkeCurvCoeff W (0, 0) ≠ 0) :
    pickCubicInvariant (W.rescale lam hlam hlam0) = pickCubicInvariant W := by
  have hid : fderiv 𝕜 (id : 𝕜 × 𝕜 → 𝕜 × 𝕜) (0, 0) = .id 𝕜 (𝕜 × 𝕜) := fderiv_fun_id
  have hpb (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : pullbackOneForm id ω (0, 0) = ω (0, 0) := by
    ext v; rw [pullbackOneForm_apply, hid]; rfl
  refine pickCubicInvariant_of_pullback_smul (Φ := id)
    (M := fun q ↦ lam 0 q * lam 1 q * lam 2 q) rfl analyticAt_id
    (by rw [hid, linearMap_det_prod]; simp)
    (((hlam 0).mul (hlam 1)).mul (hlam 2))
    (mul_ne_zero (mul_ne_zero (hlam0 0) (hlam0 1)) (hlam0 2)) hk
    (fun i ↦ by rw [hpb, normalizedTriple_rescale_eq]) ?_
    (by rw [hpb]; exact (chernConn_rescale W lam hlam hlam0).self_of_nhds)
  filter_upwards [blaschkeCurvCoeff_rescale W lam hlam hlam0] with p hp
  rw [blaschkeDensity_def, hp, normalizedTriple_rescale_eq, normalizedTriple_rescale_eq,
    det2_smul_left, det2_smul_right, id, blaschkeDensity_def]; ring
private lemma pickCubicInvariant_pullback (W : PlanarWeb 𝕜 3) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) (hk : blaschkeCurvCoeff W (0, 0) ≠ 0) :
    pickCubicInvariant (W.pullback Φ hΦ0 hΦ hinv) = pickCubicInvariant W := by
  set J : 𝕜 × 𝕜 → 𝕜 := fun q ↦ LinearMap.det (fderiv 𝕜 Φ q : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))
  have hJ_an : AnalyticAt 𝕜 J (0, 0) := analyticAt_linearMap_det_fderiv hΦ
  have hJ0 : J (0, 0) ≠ 0 := by
    dsimp [J]; rw [linearMap_det_prod]; exact (isInvertible_prod_iff_det_ne_zero _).mp hinv
  refine pickCubicInvariant_of_pullback_smul hΦ0 hΦ hJ0 hJ_an hJ0 hk
    (fun i ↦ normalizedTriple_pullback_eq W Φ hΦ0 hΦ hinv i (0, 0)) ?_
    (chernConn_pullback W Φ hΦ0 hΦ hinv).self_of_nhds
  filter_upwards [blaschkeCurvCoeff_pullback W Φ hΦ0 hΦ hinv,
    hJ_an.continuousAt.eventually_ne hJ0] with p hp hJp
  rw [blaschkeDensity_def, hp, normalizedTriple_pullback_eq, normalizedTriple_pullback_eq,
    det2_smul_left, det2_smul_right, pullbackOneForm_def, pullbackOneForm_def,
    det2_compContinuousLinearMap, blaschkeDensity_def]
  change J p * _ / (J p * (J p * (J p * _))) = _; field_simp [hJp]
/-- **Web Isomorphism Invariance of Pick's Cubic Invariant**: if `W₁` and `W₂` are isomorphic
planar `3`-web germs at `(0, 0)` and `blaschkeCurvCoeff W₁ (0, 0) ≠ 0`, then
`pickCubicInvariant W₁ = pickCubicInvariant W₂`. -/
theorem IsIso.pickCubicInvariant_eq {W₁ W₂ : PlanarWeb 𝕜 3} (h : W₁.IsIso W₂)
    (hk : blaschkeCurvCoeff W₁ (0, 0) ≠ 0) : pickCubicInvariant W₁ = pickCubicInvariant W₂ := by
  have hk2 : blaschkeCurvCoeff W₂ (0, 0) ≠ 0 := mt h.blaschkeCurvCoeff_at_zero_eq_zero_iff.mpr hk
  obtain ⟨σ, hσ⟩ := (isIso_def W₁ W₂).mp h
  obtain ⟨Φ, hΦ0, hΦ, hinv, u, hu, hu0, heq⟩ := (isOrderedIso_iff W₁ (W₂.permute σ)).mp hσ
  have hk2σ : blaschkeCurvCoeff (W₂.permute σ) (0, 0) ≠ 0 := by
    rwa [(blaschkeCurvCoeff_permute W₂ σ).self_of_nhds]
  exact (pickCubicInvariant_rescale W₁ u hu hu0 hk).symm.trans <|
    (pickCubicInvariant_congr (fun i ↦ (heq i).symm)).trans <|
      (pickCubicInvariant_pullback (W₂.permute σ) Φ hΦ0 hΦ hinv hk2σ).trans
        (pickCubicInvariant_permute W₂ σ)
/-- Explicit `3`-jet formula for `pickCubicInvariant (threeWebOfSlope p hp hp0)` at `(0, 0)`. -/
theorem pickCubicInvariant_threeWebOfSlope (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (hK : p (0, 0) * partialX (partialY p) (0, 0) -
      partialX p (0, 0) * partialY p (0, 0) ≠ 0) :
    let p₀ := p (0, 0); let px := partialX p (0, 0); let py := partialY p (0, 0)
    let pxx := partialX (partialX p) (0, 0); let pxy := partialX (partialY p) (0, 0)
    let pyy := partialY (partialY p) (0, 0); let pxxy := partialX (partialX (partialY p)) (0, 0)
    let pxyy := partialX (partialY (partialY p)) (0, 0); let d := p₀ * pxy - px * py
    let u₀ := (p₀ * pxyy - px * pyy) / d - py / p₀
    let u₁ := (p₀ * pxxy - pxx * py) / (p₀ * d) - 3 * px / p₀ ^ 2
    pickCubicInvariant (threeWebOfSlope p hp hp0) =
      ((u₀ ^ 2 + u₁ ^ 2 + (-u₀ - u₁) ^ 2) / (-d / p₀ ^ 3)) ^ 2 := by
  let W := threeWebOfSlope p hp hp0
  have hpx_an := analyticAt_partialX hp; have hpy_an := analyticAt_partialY hp
  have hpxy_an := analyticAt_partialX hpy_an
  set N : 𝕜 × 𝕜 → 𝕜 := fun q ↦ p q * partialX (partialY p) q - partialX p q * partialY p q
  have hN_an : AnalyticAt 𝕜 N (0, 0) := (hp.mul hpxy_an).sub (hpx_an.mul hpy_an)
  have hθ0 : normalizedTriple W 0 = mkOneForm p (fun _ ↦ 0) := by ext q v; simp [W, det2_def]
  have hθ1 : normalizedTriple W 1 = -dyForm 𝕜 := by ext q v; simp [W, det2_def]
  have hθ2 : normalizedTriple W 2 = mkOneForm (-p) (fun _ ↦ 1) := by ext q v; simp [W, det2_def]
  have hdet01 (q : 𝕜 × 𝕜) : det2 (normalizedTriple W 0 q) (normalizedTriple W 1 q) = -p q := by
    rw [hθ0, hθ1]; simp [det2_def]
  have hk_eq : blaschkeDensity W =ᶠ[𝓝 (0, 0)] fun q ↦ -N q / p q ^ 3 := by
    filter_upwards [blaschkeCurvCoeff_threeWebOfSlope p hp hp0] with q hq
    rw [blaschkeDensity_def, hq, hdet01]; change (N q / p q ^ 2) / -p q = -N q / p q ^ 3; ring
  have hk_an : AnalyticAt 𝕜 (fun q ↦ -N q / p q ^ 3) (0, 0) :=
    hN_an.neg.div (hp.pow 3) (pow_ne_zero 3 hp0)
  have hdf_k : diffForm (blaschkeDensity W) (0, 0) = mkOneForm
      (partialX (fun q ↦ -N q / p q ^ 3)) (partialY (fun q ↦ -N q / p q ^ 3)) (0, 0) := by
    rw [show diffForm (blaschkeDensity W) (0, 0) = diffForm (fun q ↦ -N q / p q ^ 3) (0, 0) from
      by ext v; simp [diffForm_apply, hk_eq.fderiv_eq],
        diffForm_eq_mkOneForm hk_an.differentiableAt]
  have hNx : partialX N (0, 0) = p (0, 0) * partialX (partialX (partialY p)) (0, 0) -
      partialX (partialX p) (0, 0) * partialY p (0, 0) := by
    dsimp only [N]; rw [partialX_sub (hp.differentiableAt.fun_mul hpxy_an.differentiableAt)
      (hpx_an.differentiableAt.fun_mul hpy_an.differentiableAt),
      partialX_mul hp.differentiableAt hpxy_an.differentiableAt,
      partialX_mul hpx_an.differentiableAt hpy_an.differentiableAt]; ring
  have hNy : partialY N (0, 0) = p (0, 0) * partialX (partialY (partialY p)) (0, 0) -
      partialX p (0, 0) * partialY (partialY p) (0, 0) := by
    dsimp only [N]; rw [partialY_sub (hp.differentiableAt.fun_mul hpxy_an.differentiableAt)
      (hpx_an.differentiableAt.fun_mul hpy_an.differentiableAt),
      partialY_mul hp.differentiableAt hpxy_an.differentiableAt,
      partialY_mul hpx_an.differentiableAt hpy_an.differentiableAt,
      ← partialX_partialY_eq_partialY_partialX hp,
      ← partialX_partialY_eq_partialY_partialX hpy_an]; ring
  have hp3x : partialX (fun q ↦ p q ^ 3) (0, 0) = 3 * p (0, 0) ^ 2 * partialX p (0, 0) := by
    rw [show (fun q ↦ p q ^ 3) = fun q ↦ p q * (p q * p q) from funext fun _ ↦ by ring,
      partialX_mul hp.differentiableAt (hp.differentiableAt.fun_mul hp.differentiableAt),
      partialX_mul hp.differentiableAt hp.differentiableAt]; ring
  have hp3y : partialY (fun q ↦ p q ^ 3) (0, 0) = 3 * p (0, 0) ^ 2 * partialY p (0, 0) := by
    rw [show (fun q ↦ p q ^ 3) = fun q ↦ p q * (p q * p q) from funext fun _ ↦ by ring,
      partialY_mul hp.differentiableAt (hp.differentiableAt.fun_mul hp.differentiableAt),
      partialY_mul hp.differentiableAt hp.differentiableAt]; ring
  have hkx : partialX (fun q ↦ -N q / p q ^ 3) (0, 0) =
      (-partialX N (0, 0) * p (0, 0) ^ 3 + N (0, 0) * (3 * p (0, 0) ^ 2 * partialX p (0, 0))) /
        (p (0, 0) ^ 3) ^ 2 := by
    rw [partialX_div hN_an.differentiableAt.fun_neg (hp.differentiableAt.fun_pow 3)
      (pow_ne_zero 3 hp0), partialX_neg, hp3x]; ring
  have hky : partialY (fun q ↦ -N q / p q ^ 3) (0, 0) =
      (-partialY N (0, 0) * p (0, 0) ^ 3 + N (0, 0) * (3 * p (0, 0) ^ 2 * partialY p (0, 0))) /
        (p (0, 0) ^ 3) ^ 2 := by
    rw [partialY_div hN_an.differentiableAt.fun_neg (hp.differentiableAt.fun_pow 3)
      (pow_ne_zero 3 hp0), partialY_neg, hp3y]; ring
  have hγ0 := (chernConn_threeWebOfSlope p hp hp0).self_of_nhds
  have hN0_ne : N (0, 0) ≠ 0 := hK
  have hπ_x : pickOneForm W (0, 0) ![((1 : 𝕜), 0)] =
      partialX N (0, 0) / N (0, 0) - 3 * partialX p (0, 0) / p (0, 0) := by
    rw [pickOneForm_def, hk_eq.self_of_nhds, hdf_k, hγ0]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      mkOneForm_apply, dyForm_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero, hkx]; field_simp [hp0, hN0_ne]; ring
  have hπ_y : pickOneForm W (0, 0) ![(0, (1 : 𝕜))] =
      partialY N (0, 0) / N (0, 0) - partialY p (0, 0) / p (0, 0) := by
    rw [pickOneForm_def, hk_eq.self_of_nhds, hdf_k, hγ0]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      mkOneForm_apply, dyForm_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, mul_one,
      zero_add, hky]; field_simp [hp0, hN0_ne]; ring
  have hu0 : pickCoord W 0 = (p (0, 0) * partialX (partialY (partialY p)) (0, 0) -
      partialX p (0, 0) * partialY (partialY p) (0, 0)) / N (0, 0) -
      partialY p (0, 0) / p (0, 0) := by
    rw [pickCoord_def, hdet01, hθ0, det2_def, hπ_y, ← hNy]
    simp only [mkOneForm_apply, Matrix.cons_val_zero, mul_zero, mul_one, add_zero, zero_sub]
    field_simp [hp0, hN0_ne]
  have hu1 : pickCoord W 1 = (p (0, 0) * partialX (partialX (partialY p)) (0, 0) -
      partialX (partialX p) (0, 0) * partialY p (0, 0)) / (p (0, 0) * N (0, 0)) -
      3 * partialX p (0, 0) / p (0, 0) ^ 2 := by
    rw [pickCoord_def, hdet01, hθ1, Pi.neg_apply, det2_neg_right, det2_def, hπ_x, ← hNx]
    simp only [dyForm_apply, Matrix.cons_val_zero, mul_one, mul_zero, sub_zero]
    field_simp [hp0, hN0_ne]
  have hu2 : pickCoord W 2 = -pickCoord W 0 - pickCoord W 1 := by
    rw [pickCoord_def, pickCoord_def, pickCoord_def, hdet01, hθ0, hθ1, hθ2]
    simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, det2_def, mkOneForm_apply,
      dyForm_apply, Matrix.cons_val_zero]; field_simp [hp0]; ring
  rw [pickCubicInvariant_def, hu2, hu0, hu1, hk_eq.self_of_nhds]
/-- Simplified `3`-jet formula for `pickCubicInvariant (threeWebOfSlope p hp hp0)` when
`partialX p (0, 0) = 0` and `partialY p (0, 0) = 0`. -/
theorem pickCubicInvariant_threeWebOfSlope_of_partials_zero (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hpx0 : partialX p (0, 0) = 0)
    (hpy0 : partialY p (0, 0) = 0) (hpxy0 : partialX (partialY p) (0, 0) ≠ 0) :
    pickCubicInvariant (threeWebOfSlope p hp hp0) = 4 *
      ((p (0, 0) ^ 2 * partialX (partialY (partialY p)) (0, 0) ^ 2 + p (0, 0) *
        partialX (partialX (partialY p)) (0, 0) * partialX (partialY (partialY p)) (0, 0) +
        partialX (partialX (partialY p)) (0, 0) ^ 2) / partialX (partialY p) (0, 0) ^ 3) ^ 2 := by
  have hK : p (0, 0) * partialX (partialY p) (0, 0) -
      partialX p (0, 0) * partialY p (0, 0) ≠ 0 := by
    rw [hpx0, zero_mul, sub_zero]; exact mul_ne_zero hp0 hpxy0
  rw [pickCubicInvariant_threeWebOfSlope p hp hp0 hK, hpx0, hpy0]; field_simp [hp0, hpxy0]; ring
end PickCubicInvariant

section Witnesses
/-- Concrete non-hexagonal planar `3`-web `(dx, dy, dy - (1 + x y) dx)` over `[RCLike 𝕜]`. -/
def quadraticSlopeWeb (𝕜 : Type*) [RCLike 𝕜] : PlanarWeb 𝕜 3 :=
  threeWebOfSlope (fun q : 𝕜 × 𝕜 ↦ 1 + q.1 * q.2)
    (analyticAt_const.add (analyticAt_fst.mul analyticAt_snd)) (by simp)
/-- Non-hexagonal planar `3`-web `(dx, dy, dy - (1 + x y (1 + x)) dx)` over `[RCLike 𝕜]`. -/
def cubicSlopeWeb (𝕜 : Type*) [RCLike 𝕜] : PlanarWeb 𝕜 3 :=
  threeWebOfSlope (fun q : 𝕜 × 𝕜 ↦ 1 + q.1 * q.2 * (1 + q.1))
    (analyticAt_const.add ((analyticAt_fst.mul analyticAt_snd).mul
      (analyticAt_const.add analyticAt_fst))) (by simp)
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma partials_quadraticSlope :
    let p : 𝕜 × 𝕜 → 𝕜 := fun q ↦ 1 + q.1 * q.2
    partialX p (0, 0) = 0 ∧ partialY p (0, 0) = 0 ∧ partialX (partialY p) (0, 0) = 1 ∧
      partialX (partialX (partialY p)) (0, 0) = 0 ∧
      partialX (partialY (partialY p)) (0, 0) = 0 := by
  intro p; have hpx : partialX p (0, 0) = 0 := by rw [partialX_def]; simp [p, deriv_const']
  have hpy : partialY p = Prod.fst := funext fun q ↦ by
    rw [partialY_def]; dsimp [p]; rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
  have hpxy : partialX (partialY p) = fun _ ↦ 1 := by
    ext q; rw [hpy, partialX_def]; exact deriv_id q.1
  have hpyy : partialY (partialY p) = fun _ ↦ 0 :=
    funext fun q ↦ by rw [hpy, partialY_def]; exact deriv_const q.2 q.1
  exact ⟨hpx, by simp [hpy], by simp [hpxy], by rw [hpxy, partialX_const], by rw [hpyy,
    partialX_const]⟩
private lemma partials_cubicSlope :
    let p : 𝕜 × 𝕜 → 𝕜 := fun q ↦ 1 + q.1 * q.2 * (1 + q.1)
    partialX p (0, 0) = 0 ∧ partialY p (0, 0) = 0 ∧ partialX (partialY p) (0, 0) = 1 ∧
      partialX (partialX (partialY p)) (0, 0) = 2 ∧
      partialX (partialY (partialY p)) (0, 0) = 0 := by
  intro p; have hpx : partialX p (0, 0) = 0 := by rw [partialX_def]; simp [p, deriv_const']
  have hpy : partialY p = fun q ↦ q.1 + q.1 ^ 2 := funext fun q ↦ by
    rw [partialY_def, show (fun y : 𝕜 ↦ p (q.1, y)) = fun y ↦ 1 + (q.1 + q.1 ^ 2) * y from
      funext fun y ↦ by dsimp only [p]; ring, deriv_const_add, deriv_const_mul_field, deriv_id'',
      mul_one]
  have hpxy : partialX (partialY p) = fun q ↦ 1 + 2 * q.1 := funext fun q ↦ by
    rw [hpy, partialX_def]; dsimp only
    rw [show (fun x : 𝕜 ↦ x + x ^ 2) = id + (· ^ 2) from rfl,
      ((hasDerivAt_id q.1).add (hasDerivAt_pow 2 q.1)).deriv]; ring
  have hpyy : partialY (partialY p) = fun _ ↦ 0 :=
    funext fun q ↦ by rw [hpy, partialY_def]; dsimp only; rw [deriv_const']
  refine ⟨hpx, by simp [hpy], by simp [hpxy], ?_, by rw [hpyy, partialX_const]⟩
  rw [hpxy, partialX_def]; dsimp; rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
/-- Positive curvature witness: `(dx, dy, dy - (1 + x y) dx)` has curvature `1` at `(0, 0)`. -/
@[simp] theorem blaschkeCurvCoeff_quadraticSlopeWeb_zero :
    blaschkeCurvCoeff (quadraticSlopeWeb 𝕜) (0, 0) = 1 := by
  obtain ⟨hpx, hpy, hpxy, -, -⟩ := partials_quadraticSlope (𝕜 := 𝕜)
  have h := (blaschkeCurvCoeff_threeWebOfSlope (fun q : 𝕜 × 𝕜 ↦ 1 + q.1 * q.2)
    (analyticAt_const.add (analyticAt_fst.mul analyticAt_snd)) (by simp)).self_of_nhds
  dsimp [quadraticSlopeWeb] at h ⊢; rw [h, hpx, hpy, hpxy]; simp
/-- Negative hexagonality witness: `(dx, dy, dy - (1 + x y) dx)` is not hexagonal. -/
theorem not_isHexagonal_quadraticSlopeWeb : ¬ (quadraticSlopeWeb 𝕜).IsHexagonal := fun h ↦
  (one_ne_zero (α := 𝕜)) <| by
    simpa using ((isHexagonal_iff_blaschkeCurvCoeff_eq_zero _).mp h).self_of_nhds.symm
/-- `(dx, dy, dy - (1 + x y) dx)` has vanishing Pick cubic invariant (`pickCubicInvariant = 0`). -/
@[simp] theorem pickCubicInvariant_quadraticSlopeWeb :
    pickCubicInvariant (quadraticSlopeWeb 𝕜) = 0 := by
  obtain ⟨hpx, hpy, hpxy, hpxxy, hpxyy⟩ := partials_quadraticSlope (𝕜 := 𝕜)
  dsimp [quadraticSlopeWeb]; rw [pickCubicInvariant_threeWebOfSlope_of_partials_zero _ _ _ hpx hpy
    (by rw [hpxy]; exact one_ne_zero), hpxy, hpxxy, hpxyy]; simp
/-- `(dx, dy, dy - (1 + x y (1 + x)) dx)` also has Blaschke curvature `1` at `(0, 0)`. -/
@[simp] theorem blaschkeCurvCoeff_cubicSlopeWeb_zero :
    blaschkeCurvCoeff (cubicSlopeWeb 𝕜) (0, 0) = 1 := by
  obtain ⟨hpx, hpy, hpxy, -, -⟩ := partials_cubicSlope (𝕜 := 𝕜)
  have h := (blaschkeCurvCoeff_threeWebOfSlope (fun q : 𝕜 × 𝕜 ↦ 1 + q.1 * q.2 * (1 + q.1))
    (analyticAt_const.add ((analyticAt_fst.mul analyticAt_snd).mul
      (analyticAt_const.add analyticAt_fst))) (by simp)).self_of_nhds
  dsimp [cubicSlopeWeb] at h ⊢; rw [h, hpx, hpy, hpxy]; simp
/-- Negative hexagonality witness: `(dx, dy, dy - (1 + x y (1 + x)) dx)` is not hexagonal. -/
theorem not_isHexagonal_cubicSlopeWeb : ¬ (cubicSlopeWeb 𝕜).IsHexagonal := fun h ↦
  (one_ne_zero (α := 𝕜)) <| by
    simpa using ((isHexagonal_iff_blaschkeCurvCoeff_eq_zero _).mp h).self_of_nhds.symm
/-- Positive Pick invariant witness: `cubicSlopeWeb 𝕜` has `pickCubicInvariant = 64`. -/
@[simp] theorem pickCubicInvariant_cubicSlopeWeb :
    pickCubicInvariant (cubicSlopeWeb 𝕜) = 64 := by
  obtain ⟨hpx, hpy, hpxy, hpxxy, hpxyy⟩ := partials_cubicSlope (𝕜 := 𝕜)
  dsimp [cubicSlopeWeb]; rw [pickCubicInvariant_threeWebOfSlope_of_partials_zero _ _ _ hpx hpy
    (by rw [hpxy]; exact one_ne_zero), hpxy, hpxxy, hpxyy]; norm_num
/-- Non-isomorphism witness separating `quadraticSlopeWeb` (`0`) and `cubicSlopeWeb` (`64`). -/
theorem not_isIso_quadraticSlopeWeb_cubicSlopeWeb :
    ¬ (quadraticSlopeWeb 𝕜).IsIso (cubicSlopeWeb 𝕜) :=
  fun h ↦ (by norm_num : (0 : 𝕜) ≠ 64) <| by simpa using h.pickCubicInvariant_eq (by simp)
end Witnesses
end PaperLib.PlanarWeb
