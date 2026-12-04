/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpecialHolonomy.G2Algebra
public import PaperLib.Geometry.SpecialHolonomy.Spin7Algebra
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Smooth $G_2$ $3$-Forms, Metric and Orientation Recovery, and Torsion Classes

Canonical smooth $G_2$ $3$-form and metric-compatibility predicates on smooth $7$-manifolds,
metric and orientation recovery from `stdG2Form_metric_recovery`, induced smooth volume form,
orientation, and Riemannian metric (`g2InducedVolumeForm`, `g2InducedOrientation`,
`g2InducedMetric`), torsion classes (`IsClosedG2`, `IsCoclosedG2`, `IsTorsionFreeG2`), and
concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 7)`.

The companion module `PaperLib.Geometry.SpecialHolonomy.Spin7ManifoldForm` covers smooth
$\mathrm{Spin}(7)$ $4$-forms on $8$-manifolds and boundary extension compatibility
(`ExtendsG2Form`).

## Main declarations

- `SpecialHolonomy.stdG2Form_inner_mul_det_eq`, `SpecialHolonomy.det_pos_of_comp_stdG2Form`,
  `SpecialHolonomy.det_sq_eq_det_pow_neg_seven_of_comp_stdG2Form`,
  `SpecialHolonomy.det_eq_one_of_comp_stdG2Form`, `SpecialHolonomy.inner_eq_of_comp_stdG2Form`,
  `SpecialHolonomy.orientation_map_eq_of_comp_stdG2Form`: Euclidean metric and orientation
  recovery from `stdG2Form_metric_recovery` for any linear automorphism fixing `stdG2Form`.
- `SpecialHolonomy.IsG2ThreeForm`, `SpecialHolonomy.IsG2MetricCompatible`,
  `SpecialHolonomy.g2InducedInner`, `SpecialHolonomy.g2InducedOrientationAt`,
  `SpecialHolonomy.g2InducedVolumeFormAt`, `SpecialHolonomy.isG2ThreeForm_metric_recovery`,
  `SpecialHolonomy.g2InducedVolumeForm`, `SpecialHolonomy.g2InducedOrientation`,
  `SpecialHolonomy.g2InducedMetric`, `SpecialHolonomy.isG2MetricCompatible_iff_g2Induced`:
  $G_2$ $3$-form predicates and canonical metric, orientation, and volume recovery.
- `SpecialHolonomy.IsClosedG2`, `SpecialHolonomy.IsCoclosedG2`,
  `SpecialHolonomy.IsTorsionFreeG2`: closed, coclosed, and torsion-free $G_2$ torsion classes.
- Positive and negative witnesses: `SpecialHolonomy.constG2Form`,
  `SpecialHolonomy.stdManifoldOrientation7`, `SpecialHolonomy.isTorsionFreeG2_constG2Form`,
  `SpecialHolonomy.not_isG2ThreeForm_zero`, `SpecialHolonomy.nonClosedG2Form`,
  `SpecialHolonomy.not_isTorsionFreeG2_nonClosedG2Form`.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace SpecialHolonomy

/-! ### 1. Linear-algebra bridges and $G_2$ stabilizer metric/orientation recovery -/

section LinearAlgebraBridges

/-- `cayleyG2Form` from `Spin7Algebra` coincides with `stdG2Form` from `G2Algebra`. -/
theorem cayleyG2Form_eq_stdG2Form : cayleyG2Form = stdG2Form := by
  rw [cayleyG2Form_def, stdG2Form_def]; simp only [stdBasisForm_def, stdBasis7_def]; rfl

/-- `spin7BaseOrientation` coincides with `stdOrientation7`. -/
theorem spin7BaseOrientation_eq_stdOrientation7 : spin7BaseOrientation = stdOrientation7 := by
  rw [spin7BaseOrientation_def, stdOrientation7_def, stdBasis7_def]

/-- `spin7BaseHodgeStar` of `stdG2Form` coincides with `stdG2DualForm`. -/
theorem spin7BaseHodgeStar_stdG2Form :
    spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form = stdG2DualForm := by
  rw [spin7BaseHodgeStar_def, stdG2DualForm_def, spin7BaseOrientation_eq_stdOrientation7]

/-- On a normed space, `ContinuousAlternatingMap.curryLeftTopological` coincides with
`ContinuousAlternatingMap.curryLeft`. -/
theorem curryLeftTopological_eq_curryLeft {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (u : V) :
    ContinuousAlternatingMap.curryLeftTopological α u = α.curryLeft u := by
  ext v
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]

private lemma curryLeft_compContinuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (f : E →L[ℝ] F) (α : F [⋀^Fin (k + 1)]→L[ℝ] ℝ) (u : E) :
    (α.curryLeft (f u)).compContinuousLinearMap f = (α.compContinuousLinearMap f).curryLeft u := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private lemma curryLeftTopological_compContinuousLinearMap {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {k : ℕ} (f : E →L[ℝ] F) (α : F [⋀^Fin (k + 1)]→L[ℝ] ℝ) (u : E) :
    (ContinuousAlternatingMap.curryLeftTopological α (f u)).compContinuousLinearMap f =
      ContinuousAlternatingMap.curryLeftTopological (α.compContinuousLinearMap f) u := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private lemma topForm_compContinuousLinearMap_eq_det_smul {n : ℕ}
    (α : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    α.compContinuousLinearMap A = LinearMap.det A.toLinearMap • α := by
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  ext v
  have hdet : b.det (⇑A ∘ v) = LinearMap.det A.toLinearMap * b.det v :=
    b.det_comp A.toLinearMap v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul α b (⇑A ∘ v),
    ContinuousAlternatingMap.apply_eq_det_mul α b v, hdet]
  ring

/-- Naturality of the alternating-form Hodge star under orientation-preserving linear isometric
equivalences. -/
theorem formHodgeStar_compContinuousLinearMap_of_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {n k l : ℕ} [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]
    (hV : k + l = finrank ℝ V) (hW : k + l = finrank ℝ W)
    (e : V ≃ₗᵢ[ℝ] W) (oV : _root_.Orientation ℝ V (Fin n)) (oW : _root_.Orientation ℝ W (Fin n))
    (ho : _root_.Orientation.map (Fin n) e.symm.toLinearEquiv oW = oV)
    (α : W [⋀^Fin k]→L[ℝ] ℝ) :
    oV.formHodgeStar hV (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) =
      (oW.formHodgeStar hW α).compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv W k).surjective α
  have hcomp :
      (alternatingFormEquiv W k a).compContinuousLinearMap
          e.toLinearIsometry.toContinuousLinearMap =
        alternatingFormEquiv V k
          (exteriorPower.map k e.symm.toLinearIsometry.toLinearMap a) := by
    ext v
    have h2 := DFunLike.congr_fun
      (LinearIsometry.alternatingFormEquiv_map e.symm.toLinearIsometry (k := k) a) (e ∘ v)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2 ⊢
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using h2.symm
  have hstar :
      (oW.formHodgeStar hW (alternatingFormEquiv W k a)).compContinuousLinearMap
          e.toLinearIsometry.toContinuousLinearMap =
        alternatingFormEquiv V l
          (exteriorPower.map l e.symm.toLinearIsometry.toLinearMap (oW.hodgeStar hW a)) := by
    rw [_root_.Orientation.formHodgeStar_alternatingFormEquiv]
    ext v
    have h2 := DFunLike.congr_fun
      (LinearIsometry.alternatingFormEquiv_map e.symm.toLinearIsometry (k := l) (oW.hodgeStar hW a))
      (e ∘ v)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2 ⊢
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using h2.symm
  rw [hcomp, _root_.Orientation.formHodgeStar_alternatingFormEquiv, hstar, ← ho]
  exact congrArg (alternatingFormEquiv V l) (_root_.Orientation.hodgeStar_map oW e.symm hW hV a)

/-- Inverting a pullback along a linear equivalence between finite-dimensional spaces. -/
theorem compContinuousLinearMap_symm_eq_of_eq
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {k : ℕ} {α : W [⋀^Fin k]→L[ℝ] ℝ} {β : V [⋀^Fin k]→L[ℝ] ℝ}
    (L : V ≃ₗ[ℝ] W)
    (hL : α.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap = β) :
    β.compContinuousLinearMap L.symm.toContinuousLinearEquiv.toContinuousLinearMap = α := by
  ext v
  rw [← hL, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; simp

/-- Pulling back `stdG2Form_metric_recovery` along any linear equivalence `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷`
fixing `stdG2Form` yields `⟪T u, T v⟫_ℝ * det T = ⟪u, v⟫_ℝ`. -/
theorem stdG2Form_inner_mul_det_eq (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) (u v : EuclideanSpace ℝ (Fin 7)) :
    ⟪T u, T v⟫_ℝ * LinearMap.det T.toLinearMap = ⟪u, v⟫_ℝ := by
  let Tc := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hrec := congrArg
    (fun β : EuclideanSpace ℝ (Fin 7) [⋀^Fin 7]→L[ℝ] ℝ ↦ β.compContinuousLinearMap Tc)
    (stdG2Form_metric_recovery (T u) (T v))
  have hlhs : (((1 / 6 : ℝ) • ((stdG2Form.curryLeft (T u)).wedge
      (stdG2Form.curryLeft (T v))).wedge stdG2Form).compContinuousLinearMap Tc) =
      ⟪u, v⟫_ℝ • stdVol7 := by
    have hsmul : ∀ (c : ℝ) (β : EuclideanSpace ℝ (Fin 7) [⋀^Fin 7]→L[ℝ] ℝ),
        (c • β).compContinuousLinearMap Tc = c • β.compContinuousLinearMap Tc := fun _ _ ↦ by
      ext _; rfl
    rw [hsmul, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      show T u = Tc u from rfl, show T v = Tc v from rfl,
      curryLeft_compContinuousLinearMap Tc stdG2Form u,
      curryLeft_compContinuousLinearMap Tc stdG2Form v, hT]
    exact stdG2Form_metric_recovery u v
  have hrhs : (⟪T u, T v⟫_ℝ • stdVol7).compContinuousLinearMap Tc =
      (⟪T u, T v⟫_ℝ * LinearMap.det T.toLinearMap) • stdVol7 := by
    have hsmul : (⟪T u, T v⟫_ℝ • stdVol7).compContinuousLinearMap Tc =
        ⟪T u, T v⟫_ℝ • stdVol7.compContinuousLinearMap Tc := by ext _; rfl
    rw [hsmul, topForm_compContinuousLinearMap_eq_det_smul stdVol7 Tc, smul_smul]; rfl
  rw [hlhs, hrhs] at hrec
  exact smul_left_injective ℝ stdVol7_ne_zero hrec.symm

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` has strictly positive
determinant. -/
theorem det_pos_of_comp_stdG2Form (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) :
    0 < LinearMap.det T.toLinearMap := by
  have h := stdG2Form_inner_mul_det_eq T hT (stdBasis7 0) (stdBasis7 0)
  have h1 : ⟪stdBasis7 0, stdBasis7 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, stdBasis7.orthonormal.1, one_pow]
  have hne : T (stdBasis7 0) ≠ 0 := fun hz ↦ by
    have h0 := T.injective (hz.trans (map_zero T).symm)
    have hn := stdBasis7.orthonormal.1 (0 : Fin 7)
    rw [h0, norm_zero] at hn; norm_num at hn
  rw [h1] at h
  exact pos_of_mul_pos_right (h.symm ▸ zero_lt_one) (real_inner_self_pos.mpr hne).le

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` satisfies
`(det T) ^ 2 = (det T) ^ (-7 : ℤ)`. -/
theorem det_sq_eq_det_pow_neg_seven_of_comp_stdG2Form
    (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) :
    (LinearMap.det T.toLinearMap) ^ 2 = (LinearMap.det T.toLinearMap) ^ (-7 : ℤ) := by
  let b := stdBasis7.toBasis
  let M : Matrix (Fin 7) (Fin 7) ℝ := LinearMap.toMatrix b b T.toLinearMap
  let d : ℝ := LinearMap.det T.toLinearMap
  have hM_det : M.det = d := LinearMap.det_toMatrix b T.toLinearMap
  have hmat : d • (M.transpose * M) = 1 := by
    ext i j
    have hTi (r : Fin 7) : T (stdBasis7 r) = ∑ k : Fin 7, M k r • stdBasis7 k := by
      have hrepr := b.sum_repr (T (stdBasis7 r))
      rw [← hrepr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [M, b, LinearMap.toMatrix_apply]
    have hinner : ⟪T (stdBasis7 i), T (stdBasis7 j)⟫_ℝ = (M.transpose * M) i j := by
      rw [hTi i, hTi j, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp stdBasis7.orthonormal, mul_ite, mul_one, mul_zero]
      simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hij := stdG2Form_inner_mul_det_eq T hT (stdBasis7 i) (stdBasis7 j)
    rw [hinner, orthonormal_iff_ite.mp stdBasis7.orthonormal] at hij
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [mul_comm d _, hij]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, hM_det,
    Matrix.det_one] at hdet
  have hd9 : (LinearMap.det T.toLinearMap) ^ 7 * (LinearMap.det T.toLinearMap) ^ 2 = 1 := by
    calc (LinearMap.det T.toLinearMap) ^ 7 * (LinearMap.det T.toLinearMap) ^ 2
        = d ^ 7 * (d * d) := by ring
      _ = 1 := hdet
  rw [zpow_neg]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  exact hd9

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` has determinant `1`. -/
theorem det_eq_one_of_comp_stdG2Form
    (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) :
    LinearMap.det T.toLinearMap = 1 := by
  have hpos := det_pos_of_comp_stdG2Form T hT
  have hsq := det_sq_eq_det_pow_neg_seven_of_comp_stdG2Form T hT
  rw [zpow_neg] at hsq
  have hmul : (LinearMap.det T.toLinearMap) ^ 2 * (LinearMap.det T.toLinearMap) ^ 7 = 1 := by
    rw [hsq]
    exact inv_mul_cancel₀ (pow_ne_zero 7 hpos.ne')
  have hpow9 : (LinearMap.det T.toLinearMap) ^ 9 = (1 : ℝ) ^ 9 := by
    rw [one_pow]; calc _ = (LinearMap.det T.toLinearMap) ^ 2 * _ := by ring
      _ = 1 := hmul
  exact (pow_left_inj₀ hpos.le zero_le_one (by norm_num : 9 ≠ 0)).mp hpow9

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` preserves the Euclidean inner
product. -/
theorem inner_eq_of_comp_stdG2Form
    (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) (u v : EuclideanSpace ℝ (Fin 7)) :
    ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := stdG2Form_inner_mul_det_eq T hT u v
  rwa [det_eq_one_of_comp_stdG2Form T hT, mul_one] at h

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` preserves `stdOrientation7`. -/
theorem orientation_map_eq_of_comp_stdG2Form
    (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) :
    _root_.Orientation.map (Fin 7) T stdOrientation7 = stdOrientation7 := by
  rw [stdOrientation7_def, ← Module.Basis.orientation_map,
    Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos, det_eq_one_of_comp_stdG2Form T hT]
  exact zero_lt_one

/-- Any linear automorphism `T : ℝ⁷ ≃ₗ[ℝ] ℝ⁷` fixing `stdG2Form` preserves `stdVol7`. -/
theorem stdVol7_comp_eq_of_comp_stdG2Form
    (T : EuclideanSpace ℝ (Fin 7) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hT : stdG2Form.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap =
      stdG2Form) :
    stdVol7.compContinuousLinearMap T.toContinuousLinearEquiv.toContinuousLinearMap = stdVol7 := by
  have hdet : LinearMap.det (T.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7)) =
      LinearMap.det T.toLinearMap := rfl
  rw [topForm_compContinuousLinearMap_eq_det_smul, hdet, det_eq_one_of_comp_stdG2Form T hT,
    one_smul]

end LinearAlgebraBridges

/-! ### 2. $G_2$ 3-forms, induced metric/orientation recovery, and torsion classes -/

section G2Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth $3$-form `φ` on a $7$-manifold `M` is a *$G_2$ $3$-form* if at every point `x : M`
there exists a linear isomorphism `L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7)` pulling
`stdG2Form` back to `φ.1 x`. -/
@[expose] def IsG2ThreeForm [IsManifold I 1 M] (φ : SmoothForm I M ℝ 3) : Prop :=
  ∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7),
    stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap = φ.1 x

theorem isG2ThreeForm_def [IsManifold I 1 M] (φ : SmoothForm I M ℝ 3) :
    IsG2ThreeForm φ =
      (∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7),
        stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
          φ.1 x) :=
  rfl

@[simp, grind =]
theorem isG2ThreeForm_iff [IsManifold I 1 M] (φ : SmoothForm I M ℝ 3) :
    IsG2ThreeForm φ ↔
      ∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7),
        stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
          φ.1 x :=
  Iff.rfl

/-- A $G_2$ $3$-form is nonzero at every point of `M`. -/
theorem IsG2ThreeForm.apply_ne_zero [IsManifold I 1 M] {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2ThreeForm φ) (x : M) : φ.1 x ≠ 0 := by
  obtain ⟨L, hL⟩ := hφ x
  intro hz
  apply stdG2Form_ne_zero
  rw [← compContinuousLinearMap_symm_eq_of_eq L hL, hz]
  ext v; simp

/-- Pullback along a diffeomorphism preserves `IsG2ThreeForm`. -/
theorem IsG2ThreeForm.mpullback [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] (f : N ≃ₘ⟮J, I⟯ M) {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2ThreeForm φ) :
    IsG2ThreeForm (SmoothForm.mpullback f f.contMDiff φ) := by
  intro y
  obtain ⟨L, hL⟩ := hφ (f y)
  obtain ⟨df, hdf⟩ := f.isInvertible_mfderiv (n := ∞) (by simp) (x := y)
  refine ⟨df.toLinearEquiv.trans L, ?_⟩
  ext v
  rw [SmoothForm.mpullback_apply, ← hL]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, ← hdf]
  rfl

/-- Pullback along a diffeomorphism preserves `IsG2ThreeForm` in both directions. -/
theorem isG2ThreeForm_mpullback_iff [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] (f : N ≃ₘ⟮J, I⟯ M) (φ : SmoothForm I M ℝ 3) :
    IsG2ThreeForm (SmoothForm.mpullback f f.contMDiff φ) ↔ IsG2ThreeForm φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mpullback f⟩
  have h' := h.mpullback f.symm
  change IsG2ThreeForm (SmoothForm.mpullback f.symm f.symm.contMDiff
    (SmoothForm.mpullback f f.contMDiff φ)) at h'
  rwa [SmoothForm.mpullback_symm_mpullback] at h'

/-- A smooth $3$-form `φ` on an oriented Riemannian $7$-manifold `(M, g, o)` is
*$G_2$-metric-compatible* if at every point `x : M` there is an orientation-preserving linear
isometry `L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7)` pulling `stdG2Form` back to
`φ.1 x`. -/
@[expose] def IsG2MetricCompatible [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : SmoothForm I M ℝ 3) (o : Manifold.Orientation I M (Fin 7)) : Prop :=
  ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7),
    stdG2Form.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = φ.1 x ∧
      _root_.Orientation.map (Fin 7) L.symm.toLinearEquiv stdOrientation7 = o.orientationAt x

theorem isG2MetricCompatible_def [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : SmoothForm I M ℝ 3) (o : Manifold.Orientation I M (Fin 7)) :
    IsG2MetricCompatible φ o =
      (∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7),
        stdG2Form.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = φ.1 x ∧
          _root_.Orientation.map (Fin 7) L.symm.toLinearEquiv stdOrientation7 =
            o.orientationAt x) :=
  rfl

@[simp, grind =]
theorem isG2MetricCompatible_iff [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : SmoothForm I M ℝ 3) (o : Manifold.Orientation I M (Fin 7)) :
    IsG2MetricCompatible φ o ↔
      ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7),
        stdG2Form.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = φ.1 x ∧
          _root_.Orientation.map (Fin 7) L.symm.toLinearEquiv stdOrientation7 =
            o.orientationAt x :=
  Iff.rfl

/-- A metric-compatible $G_2$ $3$-form is in particular a $G_2$ $3$-form. -/
theorem IsG2MetricCompatible.isG2ThreeForm [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {φ : SmoothForm I M ℝ 3} {o : Manifold.Orientation I M (Fin 7)}
    (hφ : IsG2MetricCompatible φ o) : IsG2ThreeForm φ := fun x ↦ by
  obtain ⟨L, hL, -⟩ := hφ x
  refine ⟨L.toLinearEquiv, ?_⟩
  ext v; exact DFunLike.congr_fun hL v

/-- For a metric-compatible $G_2$ $3$-form, the Hodge star at `x` is the pullback of
`stdG2DualForm` along the same oriented linear isometry. -/
theorem IsG2MetricCompatible.hodgeStar_apply_eq [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ : SmoothForm I M ℝ 3} {o : Manifold.Orientation I M (Fin 7)}
    (hφ : IsG2MetricCompatible φ o) (x : M) :
    ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7),
      stdG2Form.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = φ.1 x ∧
      stdG2DualForm.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
        (SmoothForm.hodgeStar o (by decide : 3 + 4 = 7) φ).1 x ∧
      _root_.Orientation.map (Fin 7) L.symm.toLinearEquiv stdOrientation7 = o.orientationAt x := by
  obtain ⟨L, hL, ho⟩ := hφ x
  refine ⟨L, hL, ?_, ho⟩
  have hfact := o.fact_finrank_tangentSpace x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, ← hL, stdG2DualForm_def]
  exact (formHodgeStar_compContinuousLinearMap_of_linearIsometryEquiv
    (hV := (by decide : 3 + 4 = 7).trans hfact.out.symm)
    (hW := by simp) L (o.orientationAt x) stdOrientation7 ho stdG2Form).symm

/-- For a metric-compatible $G_2$ $3$-form, `φ ∧ ⋆φ = 7 • vol`. -/
theorem IsG2MetricCompatible.wedge_hodgeStar [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ : SmoothForm I M ℝ 3} {o : Manifold.Orientation I M (Fin 7)}
    (hφ : IsG2MetricCompatible φ o) (x : M) :
    (φ.1 x).wedge ((SmoothForm.hodgeStar o (by decide : 3 + 4 = 7) φ).1 x) =
      (7 : ℝ) • riemannianVolumeForm o x := by
  obtain ⟨L, hL, hLstar, ho⟩ := hφ.hodgeStar_apply_eq x
  have hfact := o.fact_finrank_tangentSpace x
  have hvol : stdVol7.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
      riemannianVolumeForm o x := by
    let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I x) := stdBasis7.map L.symm
    refine eq_riemannianVolumeForm_of_apply_orthonormal o x _ b ?_ ?_
    · have hbm : b.toBasis = stdBasis7.toBasis.map L.symm.toLinearEquiv := by ext i; rfl
      rw [hbm, Module.Basis.orientation_map, ← stdOrientation7_def]; exact ho
    · simp only [b, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply, Function.comp_def]
      rw [stdVol7_def]
      exact stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm
  rw [← hL, ← hLstar, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    stdG2Form_wedge_stdG2DualForm]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← hvol]; rfl

section G2Recovery

variable [IsManifold I 1 M]

/-- Canonical Riemannian inner product on `TangentSpace I x` induced by a $G_2$ $3$-form `φ`. -/
def g2InducedInner {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  ⟪(hφ x).choose u, (hφ x).choose v⟫_ℝ

/-- Canonical tangent orientation at `x` induced by a $G_2$ $3$-form `φ`. -/
def g2InducedOrientationAt {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M) :
    _root_.Orientation ℝ (TangentSpace I x) (Fin 7) :=
  _root_.Orientation.map (Fin 7) (hφ x).choose.symm stdOrientation7

/-- Canonical volume $7$-form at `x` induced by a $G_2$ $3$-form `φ`. -/
def g2InducedVolumeFormAt {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M) :
    TangentSpace I x [⋀^Fin 7]→L[ℝ] ℝ :=
  stdVol7.compContinuousLinearMap (hφ x).choose.toContinuousLinearEquiv.toContinuousLinearMap

private def g2RecoverySevenForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v : V) : V [⋀^Fin 7]→L[ℝ] ℝ :=
  (1 / 6 : ℝ) • ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.curryLeftTopological α u)
      (ContinuousAlternatingMap.curryLeftTopological α v))
    α

private lemma g2_stabilizer_of_two_frames {φ : SmoothForm I M ℝ 3} {x : M}
    (L₁ L₂ : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hL₁ : stdG2Form.compContinuousLinearMap L₁.toContinuousLinearEquiv.toContinuousLinearMap =
      φ.1 x)
    (hL₂ : stdG2Form.compContinuousLinearMap L₂.toContinuousLinearEquiv.toContinuousLinearMap =
      φ.1 x) :
    stdG2Form.compContinuousLinearMap
        (L₁.symm.trans L₂).toContinuousLinearEquiv.toContinuousLinearMap = stdG2Form := by
  ext v
  have hv := DFunLike.congr_fun
    (compContinuousLinearMap_symm_eq_of_eq L₁ (hL₁.trans hL₂.symm)) v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv ⊢
  exact hv

/-- `g2InducedInner` is independent of the choice of frame `L : TangentSpace I x ≃ₗ[ℝ] ℝ⁷`. -/
theorem g2InducedInner_eq_of_eq {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) {x : M}
    (L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hL : stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
      φ.1 x)
    (u v : TangentSpace I x) :
    g2InducedInner hφ x u v = ⟪L u, L v⟫_ℝ := by
  let L₀ := (hφ x).choose
  have hstab := g2_stabilizer_of_two_frames L₀ L (hφ x).choose_spec hL
  have hinner := inner_eq_of_comp_stdG2Form (L₀.symm.trans L) hstab (L₀ u) (L₀ v)
  simpa only [g2InducedInner, L₀, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
    hinner.symm

/-- `g2InducedOrientationAt` is independent of the choice of frame `L`. -/
theorem g2InducedOrientationAt_eq_of_eq {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) {x : M}
    (L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hL : stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
      φ.1 x) :
    g2InducedOrientationAt hφ x = _root_.Orientation.map (Fin 7) L.symm stdOrientation7 := by
  let L₀ := (hφ x).choose
  have hstab := g2_stabilizer_of_two_frames L₀ L (hφ x).choose_spec hL
  have ho := orientation_map_eq_of_comp_stdG2Form (L₀.symm.trans L) hstab
  have hcomp : (L₀.symm.trans L).trans L.symm = L₀.symm := by ext w; simp
  rw [g2InducedOrientationAt]
  calc _root_.Orientation.map (Fin 7) L₀.symm stdOrientation7
      = _root_.Orientation.map (Fin 7) ((L₀.symm.trans L).trans L.symm) stdOrientation7 := by
        rw [hcomp]
    _ = _root_.Orientation.map (Fin 7) L.symm
          (_root_.Orientation.map (Fin 7) (L₀.symm.trans L) stdOrientation7) :=
        _root_.Orientation.map_trans _ _ _
    _ = _root_.Orientation.map (Fin 7) L.symm stdOrientation7 := by rw [ho]

/-- `g2InducedVolumeFormAt` is independent of the choice of frame `L`. -/
theorem g2InducedVolumeFormAt_eq_of_eq {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) {x : M}
    (L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hL : stdG2Form.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
      φ.1 x) :
    g2InducedVolumeFormAt hφ x =
      stdVol7.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap := by
  let L₀ := (hφ x).choose
  have hstab := g2_stabilizer_of_two_frames L₀ L (hφ x).choose_spec hL
  have hvol := stdVol7_comp_eq_of_comp_stdG2Form (L₀.symm.trans L) hstab
  ext v
  have hv := DFunLike.congr_fun hvol (fun i ↦ L₀ (v i))
  rw [g2InducedVolumeFormAt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change stdVol7 (fun i ↦ L₀ (v i)) = stdVol7 (fun i ↦ L (v i))
  have h1 : stdVol7 (fun i ↦ (L₀.symm.trans L).toContinuousLinearEquiv.toContinuousLinearMap
      (L₀ (v i))) = stdVol7 (fun i ↦ L₀ (v i)) := by
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using hv
  have h2 : (fun i ↦ (L₀.symm.trans L).toContinuousLinearEquiv.toContinuousLinearMap
      (L₀ (v i))) = fun i ↦ L (v i) := by
    funext i; simp
  rw [h2] at h1
  exact h1.symm

/-- `g2InducedVolumeFormAt` is nonzero at every point. -/
theorem g2InducedVolumeFormAt_ne_zero {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M) :
    g2InducedVolumeFormAt hφ x ≠ 0 := by
  intro hz
  apply stdVol7_ne_zero
  have hvol : stdVol7.compContinuousLinearMap
      (hφ x).choose.toContinuousLinearEquiv.toContinuousLinearMap =
      g2InducedVolumeFormAt hφ x := rfl
  exact (compContinuousLinearMap_symm_eq_of_eq (hφ x).choose hvol).symm.trans
    (by rw [hz]; ext v; simp)

/-- Symmetry of `g2InducedInner`. -/
theorem g2InducedInner_symm {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u v : TangentSpace I x) :
    g2InducedInner hφ x u v = g2InducedInner hφ x v u :=
  real_inner_comm _ _

/-- Left additivity of `g2InducedInner`. -/
theorem g2InducedInner_add_left {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    g2InducedInner hφ x (u₁ + u₂) v = g2InducedInner hφ x u₁ v + g2InducedInner hφ x u₂ v := by
  simp [g2InducedInner, inner_add_left]

/-- Right additivity of `g2InducedInner`. -/
theorem g2InducedInner_add_right {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u v₁ v₂ : TangentSpace I x) :
    g2InducedInner hφ x u (v₁ + v₂) = g2InducedInner hφ x u v₁ + g2InducedInner hφ x u v₂ := by
  simp [g2InducedInner, inner_add_right]

/-- Left homogeneity of `g2InducedInner`. -/
theorem g2InducedInner_smul_left {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (c : ℝ) (u v : TangentSpace I x) :
    g2InducedInner hφ x (c • u) v = c * g2InducedInner hφ x u v := by
  simp [g2InducedInner, real_inner_smul_left]

/-- Right homogeneity of `g2InducedInner`. -/
theorem g2InducedInner_smul_right {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (c : ℝ) (u v : TangentSpace I x) :
    g2InducedInner hφ x u (c • v) = c * g2InducedInner hφ x u v := by
  simp [g2InducedInner, real_inner_smul_right]

/-- Positive semidefiniteness of `g2InducedInner`. -/
theorem g2InducedInner_nonneg {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u : TangentSpace I x) : 0 ≤ g2InducedInner hφ x u u :=
  real_inner_self_nonneg

/-- Positive definiteness of `g2InducedInner`. -/
theorem g2InducedInner_pos {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    {u : TangentSpace I x} (hu : u ≠ 0) : 0 < g2InducedInner hφ x u u :=
  real_inner_self_pos.mpr fun h ↦ hu ((hφ x).choose.injective (h.trans (map_zero _).symm))

/-- Definiteness of `g2InducedInner`. -/
@[simp]
theorem g2InducedInner_self_eq_zero {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u : TangentSpace I x) : g2InducedInner hφ x u u = 0 ↔ u = 0 := by
  rw [g2InducedInner, inner_self_eq_zero]
  exact ⟨fun h ↦ (hφ x).choose.injective (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-- Pointwise metric recovery on `M` for any `IsG2ThreeForm φ`:
`(1 / 6) • ((ι_u φ_x ∧ ι_v φ_x) ∧ φ_x) = g_φ(u, v) • vol_φ` at every `x : M`. -/
theorem isG2ThreeForm_metric_recovery {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ)
    (x : M) (u v : TangentSpace I x) :
    (1 / 6 : ℝ) • ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.curryLeftTopological (φ.1 x) u)
          (ContinuousAlternatingMap.curryLeftTopological (φ.1 x) v))
        (φ.1 x) =
      g2InducedInner hφ x u v • g2InducedVolumeFormAt hφ x := by
  let L := (hφ x).choose
  let Lc := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : stdG2Form.compContinuousLinearMap Lc = φ.1 x := (hφ x).choose_spec
  have hcu : ContinuousAlternatingMap.curryLeftTopological (φ.1 x) u =
      (stdG2Form.curryLeft (L u)).compContinuousLinearMap Lc := by
    rw [← hL, ← curryLeftTopological_compContinuousLinearMap Lc stdG2Form u,
      curryLeftTopological_eq_curryLeft]; rfl
  have hcv : ContinuousAlternatingMap.curryLeftTopological (φ.1 x) v =
      (stdG2Form.curryLeft (L v)).compContinuousLinearMap Lc := by
    rw [← hL, ← curryLeftTopological_compContinuousLinearMap Lc stdG2Form v,
      curryLeftTopological_eq_curryLeft]; rfl
  rw [hcu, hcv, ← hL,
    ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
    ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]
  have hrec := congrArg (fun η : EuclideanSpace ℝ (Fin 7) [⋀^Fin 7]→L[ℝ] ℝ ↦
    η.compContinuousLinearMap Lc) (stdG2Form_metric_recovery (L u) (L v))
  ext w
  have hw := DFunLike.congr_fun hrec w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousAlternatingMap.wedge_def] at hw
  simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, g2InducedInner,
    g2InducedVolumeFormAt, ContinuousAlternatingMap.compContinuousLinearMap_apply] using hw

/-- Vector-field form of metric recovery on `M` using `RoughForm.wedge` and `RoughForm.interior`. -/
theorem isG2ThreeForm_metric_recovery_field {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ)
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    (1 / 6 : ℝ) • ((RoughForm.wedge (RoughForm.interior X (φ.1 : RoughForm I M ℝ 3))
      (RoughForm.interior Y (φ.1 : RoughForm I M ℝ 3))).wedge (φ.1 : RoughForm I M ℝ 3)) x =
      g2InducedInner hφ x (X x) (Y x) • g2InducedVolumeFormAt hφ x := by
  have hi (Z : (y : M) → TangentSpace I y) :
      RoughForm.interior Z (φ.1 : RoughForm I M ℝ 3) x =
        ContinuousAlternatingMap.curryLeftTopological (φ.1 x) (Z x) := by
    ext v; simp [RoughForm.interior_apply]
  rw [← isG2ThreeForm_metric_recovery hφ x (X x) (Y x)]
  ext w
  simp only [ContinuousAlternatingMap.smul_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    hi]

/-- Equivalence characterization: `φ` is metric-compatible with `(g, o)` iff `φ` is an
`IsG2ThreeForm` whose canonically induced inner product and orientation match `g` and `o`. -/
theorem isG2MetricCompatible_iff_g2Induced
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : SmoothForm I M ℝ 3) (o : Manifold.Orientation I M (Fin 7)) :
    IsG2MetricCompatible φ o ↔
      ∃ hφ : IsG2ThreeForm φ,
        (∀ x u v, g2InducedInner hφ x u v = ⟪u, v⟫_ℝ) ∧
        (∀ x, g2InducedOrientationAt hφ x = o.orientationAt x) := by
  refine ⟨fun h ↦ ?_, fun ⟨hφ, hinner, hor⟩ x ↦ ?_⟩
  · refine ⟨h.isG2ThreeForm, fun x u v ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨L, hL, -⟩ := h x
      rw [g2InducedInner_eq_of_eq h.isG2ThreeForm L.toLinearEquiv
        (by ext w; exact DFunLike.congr_fun hL w) u v]
      exact L.inner_map_map u v
    · obtain ⟨L, hL, ho⟩ := h x
      rw [g2InducedOrientationAt_eq_of_eq h.isG2ThreeForm L.toLinearEquiv
        (by ext w; exact DFunLike.congr_fun hL w)]
      exact ho
  · let L₀ := (hφ x).choose
    have hnorm : ∀ u : TangentSpace I x, ‖L₀ u‖ = ‖u‖ := fun u ↦ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← hinner x u u]
      rfl
    refine ⟨⟨L₀, hnorm⟩, ?_, hor x⟩
    ext w
    exact DFunLike.congr_fun (hφ x).choose_spec w

end G2Recovery

section G2SmoothRecovery

variable [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma g2InducedBilinear_contMDiffAt (φ : SmoothForm I M ℝ 3)
    (x₀ : M) (b : Basis (Fin 7) ℝ E) (i j : Fin 7) :
    let e := trivializationAt E (TangentSpace I) x₀
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦
      g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
        (fun k ↦ e.symmL ℝ y (b k))) x₀ := by
  intro e
  let ψ : M → E [⋀^Fin 3]→L[ℝ] ℝ := fun y ↦ (φ.1 y).compContinuousLinearMap (e.symmL ℝ y)
  have hψ : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 3]→L[ℝ] ℝ) ∞ ψ x₀ := by
    have hs := φ.contMDiff x₀
    rw [contMDiffAt_section_iff] at hs
    simpa [ψ, FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] using hs
  let F : (E [⋀^Fin 3]→L[ℝ] ℝ) → ℝ := fun α ↦
    (1 / 6 : ℝ) * (((α.curryLeft (b i)).wedge (α.curryLeft (b j))).wedge α) b
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ (fun α : E [⋀^Fin 3]→L[ℝ] ℝ ↦ α.curryLeft (b i)) :=
      ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
        (n := 2)).toContinuousLinearMap.flip (b i)).contDiff
    have h2 : ContDiff ℝ ∞ (fun α : E [⋀^Fin 3]→L[ℝ] ℝ ↦ α.curryLeft (b j)) :=
      ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
        (n := 2)).toContinuousLinearMap.flip (b j)).contDiff
    exact contDiff_const.mul ((ContinuousAlternatingMap.apply ℝ E ℝ b).contDiff.comp
      (_root_.ContDiff.wedge (_root_.ContDiff.wedge h1 h2) contDiff_id))
  refine ((hF.contMDiff.contMDiffAt).comp x₀ hψ).congr_of_eventuallyEq (Eventually.of_forall
    fun y ↦ ?_)
  have hci : (ψ y).curryLeft (b i) =
      (ContinuousAlternatingMap.curryLeftTopological (φ.1 y)
        (e.symmL ℝ y (b i))).compContinuousLinearMap (e.symmL ℝ y) := by
    rw [← curryLeftTopological_eq_curryLeft]
    exact (curryLeftTopological_compContinuousLinearMap (e.symmL ℝ y) (φ.1 y) (b i)).symm
  have hcj : (ψ y).curryLeft (b j) =
      (ContinuousAlternatingMap.curryLeftTopological (φ.1 y)
        (e.symmL ℝ y (b j))).compContinuousLinearMap (e.symmL ℝ y) := by
    rw [← curryLeftTopological_eq_curryLeft]
    exact (curryLeftTopological_compContinuousLinearMap (e.symmL ℝ y) (φ.1 y) (b j)).symm
  dsimp only [Function.comp_apply, F, g2RecoverySevenForm]
  simp only [hci, hcj, ContinuousAlternatingMap.wedge_def, ψ,
    ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

private lemma g2InducedVolumeFormAt_symmL_det {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ)
    (x₀ : M) (b : Basis (Fin 7) ℝ E) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    let e := trivializationAt E (TangentSpace I) x₀
    let d := g2InducedVolumeFormAt hφ y (fun k ↦ e.symmL ℝ y (b k))
    d ≠ 0 ∧
      (Matrix.of fun i j : Fin 7 ↦
        g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
          (fun k ↦ e.symmL ℝ y (b k))).det = d ^ 9 := by
  intro e d
  let L := (hφ y).choose
  let b7 := stdBasis7.toBasis
  let e_y := e.continuousLinearEquivAt ℝ y hy
  have he_y : ∀ v : E, e.symmL ℝ y v = e_y.symm v := fun v ↦ by
    apply e_y.injective
    rw [e_y.apply_symm_apply, e.symmL_apply hy, e.continuousLinearEquivAt_apply ℝ y hy]
    simp [e.apply_mk_symm hy]
  let f : Fin 7 → EuclideanSpace ℝ (Fin 7) := fun k ↦ L (e.symmL ℝ y (b k))
  let A : Matrix (Fin 7) (Fin 7) ℝ := b7.toMatrix f
  have hd_eq : d = A.det := by
    change stdVol7 f = A.det
    rw [ContinuousAlternatingMap.apply_eq_det_mul stdVol7 b7,
      show stdVol7 b7 = 1 from by
        rw [stdVol7_def]
        exact stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm,
      mul_one, Module.Basis.det_apply]
  have hd_ne : d ≠ 0 := by
    have hli : LinearIndependent ℝ (fun k ↦ L (e_y.symm (b k))) :=
      (b.linearIndependent.map' e_y.symm.toLinearEquiv.toLinearMap
        e_y.symm.toLinearEquiv.ker).map' L.toLinearMap L.ker
    have hli' : LinearIndependent ℝ f := by simpa only [f, he_y] using hli
    have hdet : IsUnit (b7.det f) :=
      b7.is_basis_iff_det.mp ⟨hli', hli'.span_eq_top_of_card_eq_finrank (by simp)⟩
    rw [hd_eq, ← Module.Basis.det_apply]
    exact hdet.ne_zero
  refine ⟨hd_ne, ?_⟩
  have hmat : (Matrix.of fun i j : Fin 7 ↦
      g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
        (fun k ↦ e.symmL ℝ y (b k))) = d • (A.transpose * A) := by
    ext i j
    have hrec := congrArg (fun η : TangentSpace I y [⋀^Fin 7]→L[ℝ] ℝ ↦
      η (fun k ↦ e.symmL ℝ y (b k)))
      (isG2ThreeForm_metric_recovery hφ y (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j)))
    have hrec' : g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
        (fun k ↦ e.symmL ℝ y (b k)) =
        g2InducedInner hφ y (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j)) * d := by
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, g2RecoverySevenForm, d] using
        hrec
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrec', mul_comm (g2InducedInner hφ y _ _) d]
    congr 1
    have hrep (r : Fin 7) : L (e.symmL ℝ y (b r)) = ∑ k : Fin 7, A k r • stdBasis7 k := by
      have h0 := b7.sum_repr (f r)
      change f r = _
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [A, b7, Module.Basis.toMatrix_apply]
    rw [g2InducedInner, hrep i, hrep j, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp stdBasis7.orthonormal, mul_ite, mul_one, mul_zero]
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, ← hd_eq]
  ring

private lemma g2InducedVolumeFormAt_symmL_contMDiffAt {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2ThreeForm φ) (x₀ : M) (b : Basis (Fin 7) ℝ E) :
    let e := trivializationAt E (TangentSpace I) x₀
    ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ g2InducedVolumeFormAt hφ y (fun k ↦ e.symmL ℝ y (b k))) x₀ := by
  intro e
  let B : M → Fin 7 → Fin 7 → ℝ := fun y i j ↦
    g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
      (fun k ↦ e.symmL ℝ y (b k))
  let D : M → ℝ := fun y ↦
    ∑ σ : Equiv.Perm (Fin 7), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 7, B y (σ i) i
  have hD_eq (y : M) : D y = (Matrix.of (B y)).det := (Matrix.det_apply' (Matrix.of (B y))).symm
  have hD : ContMDiffAt I 𝓘(ℝ) ∞ D x₀ :=
    contMDiffAt_finsetSum fun σ _ ↦ contMDiffAt_const.mul
      (contMDiffAt_finsetProd fun i _ ↦ g2InducedBilinear_contMDiffAt φ x₀ b (σ i) i)
  have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hx₀_ne : D x₀ ≠ 0 := by
    obtain ⟨hd_ne, hd9⟩ := g2InducedVolumeFormAt_symmL_det hφ x₀ b hx₀_base
    rw [hD_eq x₀]
    exact hd9 ▸ pow_ne_zero 9 hd_ne
  have hrpow_smooth : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ((D y) ^ 2) ^ (-4 / 9 : ℝ)) x₀ :=
    (ContDiffAt.rpow_const_of_ne contDiffAt_id (pow_ne_zero 2 hx₀_ne)).contMDiffAt.comp x₀
      (hD.pow 2)
  refine (hD.mul hrpow_smooth).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀_base] with y hy
  obtain ⟨hd_ne, hd9⟩ := g2InducedVolumeFormAt_symmL_det hφ x₀ b hy
  set d := g2InducedVolumeFormAt hφ y (fun k ↦ e.symmL ℝ y (b k))
  have hDy : D y = d ^ 9 := (hD_eq y).trans hd9
  have hD2y : (D y) ^ 2 = (d ^ 2) ^ 9 := by rw [hDy]; ring
  have hrpow : ((D y) ^ 2) ^ (-4 / 9 : ℝ) = (d ^ 2) ^ (-4 : ℤ) := by
    rw [hD2y, ← Real.rpow_natCast (d ^ 2) 9, ← Real.rpow_mul (sq_pos_of_ne_zero hd_ne).le]
    norm_num
  dsimp only [Pi.mul_apply]
  rw [hrpow, hDy, zpow_neg]
  field_simp [hd_ne]

variable [Fact (Module.finrank ℝ E = 7)]

/-- The canonical volume $7$-form `g2InducedVolumeForm hφ` of a $G_2$ $3$-form `φ` is smooth. -/
theorem isSmoothForm_g2InducedVolumeForm {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    IsSmoothForm I ∞ (g2InducedVolumeFormAt hφ) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let e := trivializationAt E (TangentSpace I) x₀
  let b : Basis (Fin 7) ℝ E := Module.finBasisOfFinrankEq ℝ E Fact.out
  have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hval : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ g2InducedVolumeFormAt hφ y (fun k ↦ e.symmL ℝ y (b k)) * b.det v) x₀ :=
    (g2InducedVolumeFormAt_symmL_contMDiffAt hφ x₀ b).mul contMDiffAt_const
  refine hval.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀_base] with y _
  have hcomp := ContinuousAlternatingMap.apply_eq_det_mul
    ((g2InducedVolumeFormAt hφ y).compContinuousLinearMap (e.symmL ℝ y)) b v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hcomp
  rw [hcomp, mul_comm]; rfl

/-- Smooth volume $7$-form `SmoothForm I M ℝ 7` canonically induced by a $G_2$ $3$-form `φ`. -/
def g2InducedVolumeForm {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    SmoothForm I M ℝ 7 :=
  ⟨g2InducedVolumeFormAt hφ, (isSmoothForm_g2InducedVolumeForm hφ).mem_smoothBundleForms⟩

@[simp]
theorem coe_g2InducedVolumeForm {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    (g2InducedVolumeForm hφ : RoughForm I M ℝ 7) = g2InducedVolumeFormAt hφ := by
  rw [g2InducedVolumeForm.eq_def]

/-- Canonical manifold orientation induced by a $G_2$ $3$-form `φ`. -/
def g2InducedOrientation {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    Manifold.Orientation I M (Fin 7) :=
  Manifold.Orientation.ofTopForm (I := I) Fact.out (g2InducedVolumeForm hφ).1
    ((isSmoothForm_g2InducedVolumeForm hφ).of_le (by simp)) (g2InducedVolumeFormAt_ne_zero hφ)

/-- At every point `x : M`, `(g2InducedOrientation hφ).orientationAt x` equals
`g2InducedOrientationAt hφ x`. -/
@[simp]
theorem orientationAt_g2InducedOrientation {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ)
    (x : M) :
    (g2InducedOrientation hφ).orientationAt x = g2InducedOrientationAt hφ x := by
  let L := (hφ x).choose
  let b : Basis (Fin 7) ℝ (TangentSpace I x) := stdBasis7.toBasis.map L.symm
  have hpos : 0 < (g2InducedVolumeForm hφ).1 x b := by
    rw [coe_g2InducedVolumeForm, g2InducedVolumeFormAt]
    change 0 < stdVol7 (fun i ↦ L (L.symm (stdBasis7 i)))
    simp only [LinearEquiv.apply_symm_apply]
    rw [stdVol7_def, stdOrientation7.volumeFormL_apply_orthonormal stdBasis7
      stdOrientation7_def.symm]
    exact zero_lt_one
  have h1 := (Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff (I := I) Fact.out
    ((isSmoothForm_g2InducedVolumeForm hφ).of_le (by simp))
    (g2InducedVolumeFormAt_ne_zero hφ) b).mpr hpos
  have h2 : b.orientation = g2InducedOrientationAt hφ x := by
    rw [Module.Basis.orientation_map, ← stdOrientation7_def, g2InducedOrientationAt]
  rw [g2InducedOrientation]
  exact h1.symm.trans h2

omit [Fact (Module.finrank ℝ E = 7)] in
private lemma g2InducedInner_isVonNBounded {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ)
    (x : M) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace I x | g2InducedInner hφ x v v < 1} := by
  let L := (hφ x).choose.toContinuousLinearEquiv
  have heq : {v : TangentSpace I x | g2InducedInner hφ x v v < 1} =
      L.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1 := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hv
      refine ⟨L v, ?_, L.symm_apply_apply v⟩
      rw [norm_eq_sqrt_real_inner, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt real_inner_self_nonneg hv
    · rintro ⟨w, hw, rfl⟩
      have hsq : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
      rw [norm_sq_eq_re_inner (𝕜 := ℝ)] at hsq
      simpa [g2InducedInner, L] using hsq
  rw [heq]
  exact (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 7)) 1).image
    L.symm.toContinuousLinearMap

/-- Canonical smooth Riemannian metric on `M` induced by a $G_2$ $3$-form `φ`. -/
def g2InducedMetric {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner x :=
    let : IsNormableSpace ℝ (TangentSpace I x) := instIsNormableSpaceTangentSpace I x
    (innerSL ℝ : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).bilinearComp
      (hφ x).choose.toContinuousLinearEquiv.toContinuousLinearMap
      (hφ x).choose.toContinuousLinearEquiv.toContinuousLinearMap
  symm x v w := by
    change ⟪(hφ x).choose v, (hφ x).choose w⟫_ℝ = ⟪(hφ x).choose w, (hφ x).choose v⟫_ℝ
    exact real_inner_comm _ _
  pos x v hv := g2InducedInner_pos hφ x hv
  isVonNBounded x := g2InducedInner_isVonNBounded hφ x
  contMDiff x₀ := by
    let e := trivializationAt E (TangentSpace I) x₀
    let b : Basis (Fin 7) ℝ E := Module.finBasisOfFinrankEq ℝ E Fact.out
    let B : M → Fin 7 → Fin 7 → ℝ := fun y i j ↦
      g2RecoverySevenForm (φ.1 y) (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j))
        (fun k ↦ e.symmL ℝ y (b k))
    let d : M → ℝ := fun y ↦ g2InducedVolumeFormAt hφ y (fun k ↦ e.symmL ℝ y (b k))
    have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hd_smooth : ContMDiffAt I 𝓘(ℝ) ∞ d x₀ :=
      g2InducedVolumeFormAt_symmL_contMDiffAt hφ x₀ b
    have hd_ne₀ : d x₀ ≠ 0 := (g2InducedVolumeFormAt_symmL_det hφ x₀ b hx₀_base).1
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let Φ : (Fin 7 → Fin 7 → ℝ) →ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      { toFun := fun M ↦
          LinearMap.toContinuousLinearMap
            { toFun := fun u ↦ LinearMap.toContinuousLinearMap
                { toFun := fun v ↦ ∑ i, ∑ j, b.repr u i * b.repr v j * M i j
                  map_add' := fun v₁ v₂ ↦ by simp [add_mul, mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c v ↦ by simp [mul_assoc, mul_left_comm, Finset.mul_sum] }
              map_add' := fun u₁ u₂ ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
              map_smul' := fun c u ↦ by ext v; simp [mul_assoc, Finset.mul_sum] }
        map_add' := fun M₁ M₂ ↦ by ext u v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c M ↦ by ext u v; simp [mul_left_comm, Finset.mul_sum] }
    have hB : ContMDiffAt I 𝓘(ℝ, Fin 7 → Fin 7 → ℝ) ∞ B x₀ := by
      rw [contMDiffAt_pi_module_iff]; intro i; rw [contMDiffAt_pi_module_iff]; intro j
      exact g2InducedBilinear_contMDiffAt φ x₀ b i j
    have hΦ_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun y ↦ (d y)⁻¹ • Φ (B y)) x₀ :=
      (hd_smooth.inv₀ hd_ne₀).smul
        ((LinearMap.toContinuousLinearMap Φ).contDiff.contMDiff.contMDiffAt.comp x₀ hB)
    refine hΦ_smooth.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀_base] with y hy
    ext u v
    rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
    have hd_ne : d y ≠ 0 := (g2InducedVolumeFormAt_symmL_det hφ x₀ b hy).1
    have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
    have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
    simp only [Trivial.eq_trivialization, Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    have hsymm : ∀ w : E, e.symm y w = e.symmL ℝ y w := fun w ↦ (e.symmL_apply hy w).symm
    change ⟪(hφ y).choose (e.symm y u), (hφ y).choose (e.symm y v)⟫_ℝ =
      ((d y)⁻¹ • Φ (B y)) u v
    have hRhs : ((d y)⁻¹ • Φ (B y)) u v =
        ∑ i, ∑ j, b.repr u i * b.repr v j * ((d y)⁻¹ * B y i j) := by
      simp only [smul_apply, smul_eq_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_toContinuousLinearMap', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hRhs]
    conv_lhs => rw [hsymm u, hsymm v, hu, hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hrec := congrArg (fun η : TangentSpace I y [⋀^Fin 7]→L[ℝ] ℝ ↦
      η (fun k ↦ e.symmL ℝ y (b k)))
      (isG2ThreeForm_metric_recovery hφ y (e.symmL ℝ y (b i)) (e.symmL ℝ y (b j)))
    have hBy : B y i j =
        ⟪(hφ y).choose (e.symmL ℝ y (b i)), (hφ y).choose (e.symmL ℝ y (b j))⟫_ℝ * d y := by
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, B, d, g2RecoverySevenForm,
        g2InducedInner] using hrec
    rw [hBy]; field_simp [hd_ne]

@[simp]
theorem g2InducedMetric_inner {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) (x : M)
    (u v : TangentSpace I x) :
    (g2InducedMetric hφ).inner x u v = g2InducedInner hφ x u v := by
  rw [g2InducedMetric.eq_def]; rfl

/-- With its canonically induced metric `g2InducedMetric hφ` and orientation
`g2InducedOrientation hφ`, any `IsG2ThreeForm φ` is `IsG2MetricCompatible`. -/
theorem isG2MetricCompatible_g2Induced {φ : SmoothForm I M ℝ 3} (hφ : IsG2ThreeForm φ) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g2InducedMetric hφ).toRiemannianMetric⟩
    IsG2MetricCompatible φ (g2InducedOrientation hφ) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g2InducedMetric hφ).toRiemannianMetric⟩
  rw [isG2MetricCompatible_iff_g2Induced]
  exact ⟨hφ, fun x u v ↦ (g2InducedMetric_inner hφ x u v).symm,
    fun x ↦ (orientationAt_g2InducedOrientation hφ x).symm⟩

end G2SmoothRecovery

section G2Torsion

omit [FiniteDimensional ℝ E] in
/-- A smooth $3$-form `φ` on a $7$-manifold `M` is *closed* if `dφ = 0`. -/
@[expose] def IsClosedG2 [IsManifold I 2 M] (φ : SmoothForm I M ℝ 3) : Prop :=
  mextDerivₗ I 3 φ = 0

omit [FiniteDimensional ℝ E] in
theorem isClosedG2_def [IsManifold I 2 M] (φ : SmoothForm I M ℝ 3) :
    IsClosedG2 φ = (mextDerivₗ I 3 φ = 0) :=
  rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem isClosedG2_iff [IsManifold I 2 M] (φ : SmoothForm I M ℝ 3) :
    IsClosedG2 φ ↔ mextDerivₗ I 3 φ = 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Pullback along a smooth map preserves closedness of $3$-forms. -/
theorem IsClosedG2.mpullback [IsManifold I 2 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 2 N] (f : N → M) (hf : ContMDiff J I ∞ f) {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2 φ) :
    IsClosedG2 (SmoothForm.mpullback f hf φ) := by
  rw [isClosedG2_iff, SmoothForm.mextDerivₗ_mpullback, hφ, map_zero]

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth $3$-form `φ` on an oriented Riemannian $7$-manifold `(M, g, o)` is *coclosed*
(cocalibrated) if `d(⋆φ) = 0`. -/
@[expose] def IsCoclosedG2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Prop :=
  mextDerivₗ I 4 (SmoothForm.hodgeStar o (by decide : 3 + 4 = 7) φ) = 0

theorem isCoclosedG2_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsCoclosedG2 o φ = (mextDerivₗ I 4 (SmoothForm.hodgeStar o (by decide : 3 + 4 = 7) φ) = 0) :=
  rfl

@[simp, grind =]
theorem isCoclosedG2_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsCoclosedG2 o φ ↔ mextDerivₗ I 4 (SmoothForm.hodgeStar o (by decide : 3 + 4 = 7) φ) = 0 :=
  Iff.rfl

/-- Coclosedness of a $G_2$ $3$-form is invariant under reversing the ambient orientation. -/
theorem isCoclosedG2_neg_orientation (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) :
    IsCoclosedG2 (-o) φ ↔ IsCoclosedG2 o φ := by
  simp only [isCoclosedG2_iff, SmoothForm.hodgeStar_neg_orientation, map_neg, neg_eq_zero]

/-- A smooth $3$-form `φ` on an oriented Riemannian $7$-manifold `(M, g, o)` is *torsion-free*
if it is both closed (`dφ = 0`) and coclosed (`d(⋆φ) = 0`). -/
@[expose] def IsTorsionFreeG2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Prop :=
  IsClosedG2 φ ∧ IsCoclosedG2 o φ

theorem isTorsionFreeG2_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsTorsionFreeG2 o φ = (IsClosedG2 φ ∧ IsCoclosedG2 o φ) :=
  rfl

@[simp, grind =]
theorem isTorsionFreeG2_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsTorsionFreeG2 o φ ↔ IsClosedG2 φ ∧ IsCoclosedG2 o φ :=
  Iff.rfl

/-- Being a torsion-free $G_2$ $3$-form is invariant under reversing the ambient orientation. -/
theorem isTorsionFreeG2_neg_orientation (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) :
    IsTorsionFreeG2 (-o) φ ↔ IsTorsionFreeG2 o φ := by
  simp only [isTorsionFreeG2_iff, isCoclosedG2_neg_orientation]

end G2Torsion

end G2Manifold

/-! ### 3. Concrete positive and negative $G_2$ witnesses -/

section G2Witnesses

/-- Constant standard $G_2$ $3$-form on `EuclideanSpace ℝ (Fin 7)`. -/
def constG2Form : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) ℝ 3 :=
  SmoothForm.const stdG2Form

@[simp]
theorem constG2Form_apply (x : EuclideanSpace ℝ (Fin 7))
    (v : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) x) :
    constG2Form.1 x v = stdG2Form (fun i ↦ NormedSpace.fromTangentSpace x (v i)) :=
  SmoothForm.const_apply stdG2Form x v

/-- The standard constant model orientation on `EuclideanSpace ℝ (Fin 7)`. -/
def stdManifoldOrientation7 :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) (Fin 7) :=
  Manifold.Orientation.model stdOrientation7 (by simp)

@[simp]
theorem orientationAt_stdManifoldOrientation7 (x : EuclideanSpace ℝ (Fin 7)) :
    stdManifoldOrientation7.orientationAt x = stdOrientation7 :=
  Manifold.Orientation.orientationAt_model stdOrientation7 _ x

private def tangentSpaceV7Isometry (x : EuclideanSpace ℝ (Fin 7)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7) :=
  { (NormedSpace.fromTangentSpace x).toLinearEquiv with
    norm_map' := fun v ↦ (norm_tangentSpace_vectorSpace (v := v)).symm }

/-- Positive witness: `constG2Form` on `EuclideanSpace ℝ (Fin 7)` is an `IsG2ThreeForm`. -/
theorem isG2ThreeForm_constG2Form : IsG2ThreeForm constG2Form := fun x ↦ by
  refine ⟨(NormedSpace.fromTangentSpace x).toLinearEquiv, ?_⟩
  ext v; rw [constG2Form_apply]; rfl

/-- Positive witness: `constG2Form` is metric-compatible with the Euclidean metric and
`stdManifoldOrientation7`. -/
theorem isG2MetricCompatible_constG2Form :
    IsG2MetricCompatible constG2Form stdManifoldOrientation7 := fun x ↦ by
  refine ⟨tangentSpaceV7Isometry x, ?_, ?_⟩
  · ext v; rw [constG2Form_apply]; rfl
  · rw [orientationAt_stdManifoldOrientation7]
    exact congrArg (fun e ↦ e stdOrientation7) (_root_.Orientation.map_refl (Fin 7))

/-- Positive witness: `constG2Form` is closed (`IsClosedG2`). -/
theorem isClosedG2_constG2Form : IsClosedG2 constG2Form := by
  rw [isClosedG2_iff]; apply Subtype.ext; rw [mextDerivₗ_apply]
  rw [show constG2Form.1 = (fun _ ↦ stdG2Form) from by ext x v; rw [constG2Form_apply]; rfl]
  exact TauCeti.mextDeriv_const stdG2Form

/-- Pointwise Hodge star of `constG2Form` equals `SmoothForm.const stdG2DualForm`. -/
theorem hodgeStar_constG2Form :
    (SmoothForm.hodgeStar stdManifoldOrientation7 (by decide : 3 + 4 = 7) constG2Form).1 =
      (SmoothForm.const stdG2DualForm).1 := by
  ext x v
  have hfact := stdManifoldOrientation7.fact_finrank_tangentSpace x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply]
  have hcomp : constG2Form.1 x =
      stdG2Form.compContinuousLinearMap
        (tangentSpaceV7Isometry x).toLinearIsometry.toContinuousLinearMap := by
    ext w; rw [constG2Form_apply]; rfl
  have ho : _root_.Orientation.map (Fin 7) (tangentSpaceV7Isometry x).symm.toLinearEquiv
      stdOrientation7 = stdManifoldOrientation7.orientationAt x := by
    rw [orientationAt_stdManifoldOrientation7]
    exact congrArg (fun e ↦ e stdOrientation7) (_root_.Orientation.map_refl (Fin 7))
  rw [hcomp, formHodgeStar_compContinuousLinearMap_of_linearIsometryEquiv
    (hV := (by decide : 3 + 4 = 7).trans hfact.out.symm) (hW := by simp)
    (tangentSpaceV7Isometry x) (stdManifoldOrientation7.orientationAt x) stdOrientation7 ho
    stdG2Form, ← stdG2DualForm_def, SmoothForm.const_apply]
  rfl

/-- Positive witness: `constG2Form` is coclosed (`IsCoclosedG2`). -/
theorem isCoclosedG2_constG2Form : IsCoclosedG2 stdManifoldOrientation7 constG2Form := by
  rw [isCoclosedG2_iff]; apply Subtype.ext; rw [mextDerivₗ_apply, hodgeStar_constG2Form]
  rw [show (SmoothForm.const stdG2DualForm).1 = (fun _ ↦ stdG2DualForm) from by
    ext x v; rw [SmoothForm.const_apply]; rfl]
  exact TauCeti.mextDeriv_const stdG2DualForm

/-- Positive witness: `constG2Form` on `EuclideanSpace ℝ (Fin 7)` is torsion-free
(`IsTorsionFreeG2`). -/
theorem isTorsionFreeG2_constG2Form : IsTorsionFreeG2 stdManifoldOrientation7 constG2Form :=
  ⟨isClosedG2_constG2Form, isCoclosedG2_constG2Form⟩

/-- Negative witness: the zero $3$-form on any nonempty $7$-manifold fails `IsG2ThreeForm`. -/
theorem not_isG2ThreeForm_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Nonempty M] :
    ¬ IsG2ThreeForm (0 : SmoothForm I M ℝ 3) := fun h ↦
  h.apply_ne_zero (Classical.arbitrary M) rfl

/-- Non-closed smooth $G_2$ $3$-form `e^{x_0} φ_0` on `EuclideanSpace ℝ (Fin 7)`, separating
`IsG2ThreeForm` from `IsClosedG2` and `IsTorsionFreeG2`. -/
private def expCoord0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 7)), EuclideanSpace ℝ (Fin 7); ℝ⟯ :=
  ⟨fun x : EuclideanSpace ℝ (Fin 7) ↦ Real.exp (x 0),
    contMDiff_iff_contDiff.mpr
      (Real.contDiff_exp.comp (EuclideanSpace.proj (0 : Fin 7) :
        EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).contDiff)⟩

/-- Non-closed smooth $G_2$ $3$-form `e^{x_0} φ_0` on `EuclideanSpace ℝ (Fin 7)`, separating
`IsG2ThreeForm` from `IsClosedG2` and `IsTorsionFreeG2`. -/
def nonClosedG2Form : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) ℝ 3 :=
  SmoothForm.funSMulₗ expCoord0 constG2Form

@[simp]
theorem nonClosedG2Form_apply (x : EuclideanSpace ℝ (Fin 7))
    (v : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) x) :
    nonClosedG2Form.1 x v =
      Real.exp (x 0) * stdG2Form (fun i ↦ NormedSpace.fromTangentSpace x (v i)) := by
  rw [nonClosedG2Form, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, constG2Form_apply]
  rfl

/-- `nonClosedG2Form` is pointwise `GL(7, ℝ)`-equivalent to `stdG2Form` (`IsG2ThreeForm`). -/
theorem isG2ThreeForm_nonClosedG2Form : IsG2ThreeForm nonClosedG2Form := fun x ↦ by
  let c : ℝ := Real.exp (x 0 / 3)
  let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    (NormedSpace.fromTangentSpace x).toLinearEquiv.trans
      { toFun := fun v ↦ c • v
        invFun := fun v ↦ c⁻¹ • v
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun _ _ ↦ smul_comm _ _ _
        left_inv := fun v ↦ inv_smul_smul₀ (Real.exp_ne_zero _) v
        right_inv := fun v ↦ smul_inv_smul₀ (Real.exp_ne_zero _) v }
  refine ⟨L, ?_⟩
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, nonClosedG2Form_apply]
  change stdG2Form (fun i ↦ c • NormedSpace.fromTangentSpace x (v i)) = _
  rw [stdG2Form.map_smul_univ (fun _ ↦ c) (fun i ↦ NormedSpace.fromTangentSpace x (v i)),
    Finset.prod_const, Finset.card_fin, smul_eq_mul, ← Real.exp_nat_mul]
  congr 1; ring_nf

/-- `nonClosedG2Form` is not closed (`¬ IsClosedG2 nonClosedG2Form`), hence not torsion-free. -/
theorem not_isClosedG2_nonClosedG2Form : ¬ IsClosedG2 nonClosedG2Form := fun h ↦ by
  have hd : mextDeriv (nonClosedG2Form.1 :
      RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) ℝ 3) 0 = 0 := by
    have h0 := congrArg (fun η : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))
        (EuclideanSpace ℝ (Fin 7)) ℝ 4 ↦ η.1 0) h
    simpa [mextDerivₗ_apply] using h0
  let f : EuclideanSpace ℝ (Fin 7) → ℝ :=
    Real.exp ∘ (EuclideanSpace.proj (0 : Fin 7) : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ)
  have hf_diff : DifferentiableAt ℝ f 0 :=
    (Real.differentiable_exp.comp
      (EuclideanSpace.proj (0 : Fin 7) : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).differentiable
      ).differentiableAt
  have hf_hfd : HasFDerivAt f
      (EuclideanSpace.proj (0 : Fin 7) : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ) 0 := by
    simpa [f, Real.exp_zero] using (Real.hasDerivAt_exp (0 : ℝ)).comp_hasFDerivAt
      (0 : EuclideanSpace ℝ (Fin 7))
      ((EuclideanSpace.proj (0 : Fin 7) : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).hasFDerivAt)
  have hconst_diff : DifferentiableWithinAt ℝ
      (fun _ : EuclideanSpace ℝ (Fin 7) ↦ stdG2Form) Set.univ 0 :=
    (differentiableAt_const stdG2Form).differentiableWithinAt
  have hleib := TauCeti.extDerivWithin_function_smul (E := EuclideanSpace ℝ (Fin 7))
    (c := f) (uniqueDiffWithinAt_univ (𝕜 := ℝ))
    hf_diff.differentiableWithinAt hconst_diff
  rw [extDerivWithin_univ, extDerivWithin_univ, fderivWithin_univ, hf_hfd.fderiv] at hleib
  have hconst0 : extDeriv (fun _ : EuclideanSpace ℝ (Fin 7) ↦ stdG2Form) 0 = 0 :=
    congrFun (ContinuousAlternatingMap.extDeriv_const stdG2Form) 0
  rw [hconst0, smul_zero, zero_add] at hleib
  have hfm : (nonClosedG2Form.1 :
      EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) [⋀^Fin 3]→L[ℝ] ℝ) =
      f • (fun _ : EuclideanSpace ℝ (Fin 7) ↦ stdG2Form) := by
    ext x v; simp [f, nonClosedG2Form_apply]; rfl
  have hd' : extDeriv (nonClosedG2Form.1 :
      EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) [⋀^Fin 3]→L[ℝ] ℝ) 0 = 0 := by
    rw [← TauCeti.mextDeriv_eq_extDeriv]
    exact hd
  rw [hfm, hleib] at hd'
  have hval := DFunLike.congr_fun hd' ![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hval
  rw [Fin.sum_univ_four] at hval
  have h00 : (![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5] 0) 0 = 1 := by
    simp [stdBasis7_def, EuclideanSpace.basisFun_apply]
  have h01 : (![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5] 1) 0 = 0 := by
    simp [stdBasis7_def, EuclideanSpace.basisFun_apply]
  have h02 : (![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5] 2) 0 = 0 := by
    simp [stdBasis7_def, EuclideanSpace.basisFun_apply]
  have h03 : (![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5] 3) 0 = 0 := by
    simp [stdBasis7_def, EuclideanSpace.basisFun_apply]
  have hrem : (0 : Fin 4).removeNth ![stdBasis7 0, stdBasis7 1, stdBasis7 3, stdBasis7 5] =
      ![stdBasis7 1, stdBasis7 3, stdBasis7 5] := by funext i; fin_cases i <;> rfl
  simp only [h00, h01, h02, h03, hrem] at hval
  have hg2 : stdG2Form ![stdBasis7 1, stdBasis7 3, stdBasis7 5] = 1 := by
    rw [stdG2Form_apply_basis]
    have h135 : g2TripleSign 1 3 5 = 1 := by decide
    rw [h135]; norm_num
  rw [hg2] at hval
  norm_num at hval

/-- `nonClosedG2Form` is not torsion-free. -/
theorem not_isTorsionFreeG2_nonClosedG2Form :
    ¬ IsTorsionFreeG2 stdManifoldOrientation7 nonClosedG2Form := fun h ↦
  not_isClosedG2_nonClosedG2Form h.1

end G2Witnesses

end SpecialHolonomy
end
