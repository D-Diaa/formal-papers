/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianThreeForm
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hyperkahler
import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# Gray--Hervella Decomposition, Lee Form, and Sixteen Classes of Almost Hermitian Manifolds

Differential-geometric invariants of smooth almost Hermitian manifolds `(M, g, J)` built on
`PaperLib.Geometry.Complex.HermitianThreeForm`:

1. **Covariant derivative of the fundamental form and Bianchi torsion identity**:
   `AlmostHermitian.covDerivFundamental`, `AlmostHermitian.nijenhuisTensorForm`,
   `AlmostHermitian.dFundamentalMinus`, `AlmostHermitian.dFundamentalPlus`,
   `AlmostHermitian.primitiveDFundamentalPlus`, `AlmostHermitian.nijenhuisTraceless`,
   `AlmostHermitian.three_mul_bianchi_nijenhuisTensorForm`, and the Gray--Hervella norm formula
   `AlmostHermitian.normSq_covDerivFundamental_eq`
   (`‖DF‖² = ‖(dF)⁺‖² + (1 / 4) ‖N⁰‖² + (1 / 3) ‖(dF)⁻‖²`).
2. **Smooth Lee `1`-form, Lee codifferential, and all 16 Gray--Hervella classes**:
   `AlmostHermitian.leeForm`, `AlmostHermitian.leeDivergence` (`δ α_F`),
   `AlmostHermitian.IsInGrayHervellaClass`, named classes (`IsKahlerGH`, `IsNearlyKahler`,
   `IsAlmostKahler`, `IsSpecialHermitian`, `IsLocallyConformallyKahler`, `IsQuasiKahler`,
   `IsCosymplecticGH`), and non-degenerate Kähler witnesses on `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- `AlmostHermitian.covDerivFundamental`, `AlmostHermitian.nijenhuisTensorForm`,
  `AlmostHermitian.dFundamentalMinus`, `AlmostHermitian.dFundamentalPlus`,
  `AlmostHermitian.primitiveDFundamentalPlus`, `AlmostHermitian.nijenhuisTraceless`.
- `AlmostHermitian.three_mul_bianchi_nijenhuisTensorForm`,
  `AlmostHermitian.normSq_covDerivFundamental_eq`,
  `AlmostHermitian.normSq_covDerivFundamental_eq_of_nijenhuis_eq_zero`.
- `AlmostHermitian.leeForm`, `AlmostHermitian.leeForm_apply`, `AlmostHermitian.leeDivergence`,
  `AlmostHermitian.leeDivergence_eq_neg_divergence`.
- `AlmostHermitian.IsInGrayHervellaClass`, `AlmostHermitian.IsKahlerGH`,
  `AlmostHermitian.IsNearlyKahler`, `AlmostHermitian.IsAlmostKahler`,
  `AlmostHermitian.IsSpecialHermitian`, `AlmostHermitian.IsLocallyConformallyKahler`,
  `AlmostHermitian.IsQuasiKahler`, `AlmostHermitian.IsCosymplecticGH`,
  `AlmostHermitian.exists_nontrivial_kahler_grayHervella_witness`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace AlmostHermitian

section ManifoldGrayHervella

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def covDerivFundamentalPre (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (u : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  let DJ := ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
    J.toEndomorphism x).toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (DJ u v))
      map_add' := fun v₁ v₂ ↦ by ext w; simp [map_add]
      map_smul' := fun r v ↦ by ext w; simp [map_smul] }
    ‖DJ u‖
    fun v ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro w
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hev : (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (DJ u v))) w = ⟪DJ u v, w 0⟫ := rfl
      have hprod : (∏ i : Fin 1, ‖w i‖) = ‖w 0‖ := by rw [Fin.prod_univ_succ]; simp
      rw [hev, hprod, Real.norm_eq_abs]
      calc |⟪DJ u v, w 0⟫| ≤ ‖DJ u v‖ * ‖w 0‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖DJ u‖ * ‖v‖) * ‖w 0‖ := by gcongr; exact (DJ u).le_opNorm v

private lemma covDerivFundamentalPre_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    covDerivFundamentalPre J x u v ![w] =
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v, w⟫ := rfl

/-- Pointwise covariant derivative `(DF)_x(u)(v, w) = ⟪(D_u J) v, w⟫` of the fundamental `2`-form
with respect to the Levi-Civita connection `D = leviCivitaConnection I M`. -/
def covDerivFundamental (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  let DJ := ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
    J.toEndomorphism x).toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin (covDerivFundamentalPre J x u)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousAlternatingMap.add_apply,
          smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr : i.removeNth v = ![i.removeNth v 0] := by ext j; fin_cases j; rfl
        rw [hr, covDerivFundamentalPre_apply, covDerivFundamentalPre_apply,
          covDerivFundamentalPre_apply]
        simp only [map_add, add_apply, inner_add_left]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr : i.removeNth v = ![i.removeNth v 0] := by ext j; fin_cases j; rfl
        rw [hr, covDerivFundamentalPre_apply, covDerivFundamentalPre_apply]
        simp only [map_smul, smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
        ring }
    ‖DJ‖
    fun u ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro v
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
      rw [hv, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
      have hr1 : Fin.removeNth 1 ![v 0, v 1] = ![v 0] := by ext i; fin_cases i; rfl
      have htail : Fin.tail ![v 0, v 1] = ![v 1] := by ext i; fin_cases i; rfl
      simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
        htail, covDerivFundamentalPre_apply, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one,
        hr1, smul_eq_mul, Fin.prod_univ_two, Real.norm_eq_abs]
      have h1 : |⟪DJ u (v 0), v 1⟫| ≤ (‖DJ‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ :=
        calc |⟪DJ u (v 0), v 1⟫| ≤ ‖DJ u (v 0)‖ * ‖v 1‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖DJ u‖ * ‖v 0‖) * ‖v 1‖ := by gcongr; exact (DJ u).le_opNorm _
          _ ≤ ((‖DJ‖ * ‖u‖) * ‖v 0‖) * ‖v 1‖ := by gcongr; exact DJ.le_opNorm u
      have h2 : |⟪DJ u (v 1), v 0⟫| ≤ (‖DJ‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ :=
        calc |⟪DJ u (v 1), v 0⟫| ≤ ‖DJ u (v 1)‖ * ‖v 0‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖DJ u‖ * ‖v 1‖) * ‖v 0‖ := by gcongr; exact (DJ u).le_opNorm _
          _ ≤ ((‖DJ‖ * ‖u‖) * ‖v 1‖) * ‖v 0‖ := by gcongr; exact DJ.le_opNorm u
          _ = (‖DJ‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ := by ring
      calc |(2⁻¹ : ℝ) * (⟪DJ u (v 0), v 1⟫ + -⟪DJ u (v 1), v 0⟫)|
          = (2⁻¹ : ℝ) * |⟪DJ u (v 0), v 1⟫ - ⟪DJ u (v 1), v 0⟫| := by
              rw [abs_mul, abs_of_pos (by norm_num)]; ring_nf
        _ ≤ (2⁻¹ : ℝ) * (|⟪DJ u (v 0), v 1⟫| + |⟪DJ u (v 1), v 0⟫|) := by
              gcongr; exact abs_sub _ _
        _ ≤ (2⁻¹ : ℝ) * ((‖DJ‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ + (‖DJ‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖) := by
              gcongr
        _ = ‖DJ‖ * ‖u‖ * (‖v 0‖ * ‖v 1‖) := by ring

theorem covDerivFundamental_apply {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    covDerivFundamental J x u ![v, w] =
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v, w⟫ := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  change (2⁻¹ : ℝ) *
    ContinuousAlternatingMap.alternatizeUncurryFin (covDerivFundamentalPre J x u) ![v, w] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr1 : Fin.removeNth 1 ![v, w] = ![v] := by ext i; fin_cases i; rfl
  have htail : Fin.tail ![v, w] = ![w] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    htail, covDerivFundamentalPre_apply, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one,
    hr1]
  have hskew := hJ.inner_hom_left hLC.isMetricCompatible x u w v
  have hc1 : ⟪v, (leviCivitaConnection I M).hom (leviCivitaConnection I M)
      J.toEndomorphism x u w⟫ =
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x u w, v⟫ := real_inner_comm _ _
  have hc2 : ⟪w, (leviCivitaConnection I M).hom (leviCivitaConnection I M)
      J.toEndomorphism x u v⟫ =
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x u v, w⟫ := real_inner_comm _ _
  linarith

private def nijenhuisTensorFormPre (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (u : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  let N := (-J.nijenhuis x).toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        ((innerSL ℝ u).comp (N v))
      map_add' := fun v₁ v₂ ↦ by ext w; simp [map_add]
      map_smul' := fun r v ↦ by ext w; simp [map_smul] }
    (‖u‖ * ‖N‖)
    fun v ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
      intro w
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hev : (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          ((innerSL ℝ u).comp (N v))) w = ⟪u, N v (w 0)⟫ := rfl
      have hprod : (∏ i : Fin 1, ‖w i‖) = ‖w 0‖ := by rw [Fin.prod_univ_succ]; simp
      rw [hev, hprod, Real.norm_eq_abs]
      calc |⟪u, N v (w 0)⟫| ≤ ‖u‖ * ‖N v (w 0)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖N v‖ * ‖w 0‖) := by gcongr; exact (N v).le_opNorm _
        _ ≤ ‖u‖ * ((‖N‖ * ‖v‖) * ‖w 0‖) := by gcongr; exact N.le_opNorm v
        _ = ‖u‖ * ‖N‖ * ‖v‖ * ‖w 0‖ := by ring

private lemma nijenhuisTensorFormPre_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTensorFormPre J x u v ![w] = ⟪u, -J.nijenhuis x v w⟫ := by
  let _ := ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›
  rfl

/-- Pointwise Nijenhuis torsion `(2, 1)`-form `N_x(u)(v, w) = ⟪u, -J.nijenhuis x v w⟫` matching
the convention `N(X, Y) = -[J X, J Y] + J[J X, Y] + J[X, J Y] + [X, Y]`. -/
def nijenhuisTensorForm (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  let N := (-J.nijenhuis x).toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin (nijenhuisTensorFormPre J x u)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousAlternatingMap.add_apply,
          smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr : i.removeNth v = ![i.removeNth v 0] := by ext j; fin_cases j; rfl
        rw [hr, nijenhuisTensorFormPre_apply, nijenhuisTensorFormPre_apply,
          nijenhuisTensorFormPre_apply, inner_add_left]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr : i.removeNth v = ![i.removeNth v 0] := by ext j; fin_cases j; rfl
        rw [hr, nijenhuisTensorFormPre_apply, nijenhuisTensorFormPre_apply, inner_smul_left,
          starRingEnd_apply, star_trivial]
        ring }
    ‖N‖
    fun u ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro v
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
      rw [hv, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
      have hr1 : Fin.removeNth 1 ![v 0, v 1] = ![v 0] := by ext i; fin_cases i; rfl
      have htail : Fin.tail ![v 0, v 1] = ![v 1] := by ext i; fin_cases i; rfl
      simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
        htail, nijenhuisTensorFormPre_apply, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one,
        hr1, smul_eq_mul, Fin.prod_univ_two, Real.norm_eq_abs]
      have h1 : |⟪u, N (v 0) (v 1)⟫| ≤ (‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ :=
        calc |⟪u, N (v 0) (v 1)⟫| ≤ ‖u‖ * ‖N (v 0) (v 1)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖N (v 0)‖ * ‖v 1‖) := by gcongr; exact (N (v 0)).le_opNorm _
          _ ≤ ‖u‖ * ((‖N‖ * ‖v 0‖) * ‖v 1‖) := by gcongr; exact N.le_opNorm _
          _ = (‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ := by ring
      have h2 : |⟪u, N (v 1) (v 0)⟫| ≤ (‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ :=
        calc |⟪u, N (v 1) (v 0)⟫| ≤ ‖u‖ * ‖N (v 1) (v 0)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖N (v 1)‖ * ‖v 0‖) := by gcongr; exact (N (v 1)).le_opNorm _
          _ ≤ ‖u‖ * ((‖N‖ * ‖v 1‖) * ‖v 0‖) := by gcongr; exact N.le_opNorm _
          _ = (‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ := by ring
      calc |(2⁻¹ : ℝ) * (⟪u, N (v 0) (v 1)⟫ + -⟪u, N (v 1) (v 0)⟫)|
          = (2⁻¹ : ℝ) * |⟪u, N (v 0) (v 1)⟫ - ⟪u, N (v 1) (v 0)⟫| := by
              rw [abs_mul, abs_of_pos (by norm_num)]; ring_nf
        _ ≤ (2⁻¹ : ℝ) * (|⟪u, N (v 0) (v 1)⟫| + |⟪u, N (v 1) (v 0)⟫|) := by
              gcongr; exact abs_sub _ _
        _ ≤ (2⁻¹ : ℝ) * ((‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖ + (‖N‖ * ‖u‖) * ‖v 0‖ * ‖v 1‖) := by
              gcongr
        _ = ‖N‖ * ‖u‖ * (‖v 0‖ * ‖v 1‖) := by ring

theorem nijenhuisTensorForm_apply (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    nijenhuisTensorForm J x u ![v, w] = ⟪u, -J.nijenhuis x v w⟫ := by
  change (2⁻¹ : ℝ) *
    ContinuousAlternatingMap.alternatizeUncurryFin (nijenhuisTensorFormPre J x u) ![v, w] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr1 : Fin.removeNth 1 ![v, w] = ![v] := by ext i; fin_cases i; rfl
  have htail : Fin.tail ![v, w] = ![w] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    htail, nijenhuisTensorFormPre_apply, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one,
    hr1]
  rw [J.nijenhuis_antisymm w v]
  simp only [neg_neg, inner_neg_right]
  ring

/-- The `(3, 0) + (0, 3)` component `(dF)⁻_x` at `x ∈ M`. -/
@[expose] def dFundamentalMinus (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  threeFormMinus (J.almostComplexStructureAt x) (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)

/-- The `(2, 1) + (1, 2)` component `(dF)⁺_x` at `x ∈ M`. -/
@[expose] def dFundamentalPlus (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  threeFormPlus (J.almostComplexStructureAt x) (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)

/-- The primitive `(2, 1) + (1, 2)` component `(dF)₀⁺_x` at `x ∈ M`. -/
@[expose] def primitiveDFundamentalPlus (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  primitiveThreeFormPlus (J.almostComplexStructureAt x)
    (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)

/-- The Bianchi-traceless Nijenhuis torsion component `N⁰_x` at `x ∈ M`. -/
@[expose] def nijenhuisTraceless (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  tracelessTorsionTensor (nijenhuisTensorForm J x)

private lemma nijenhuisTensorForm_J_left (J : TauCeti.SmoothAlmostComplexStructure I M)
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    nijenhuisTensorForm J x (J x u) ![v, w] = nijenhuisTensorForm J x u ![J x v, w] := by
  rw [nijenhuisTensorForm_apply, nijenhuisTensorForm_apply, J.nijenhuis_apply_left,
    inner_neg_right, inner_neg_right, inner_neg_right, hJ.inner_apply_left]

private lemma nijenhuisTensorForm_J_middle (J : TauCeti.SmoothAlmostComplexStructure I M)
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    nijenhuisTensorForm J x (J x u) ![v, w] = nijenhuisTensorForm J x u ![v, J x w] := by
  rw [nijenhuisTensorForm_apply, nijenhuisTensorForm_apply, J.nijenhuis_apply_right,
    inner_neg_right, inner_neg_right, inner_neg_right, hJ.inner_apply_left]

private lemma three_mul_bianchi_nijenhuisTensorForm_J
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    3 * bianchiThreeForm (nijenhuisTensorForm J x) ![J x u, J x v, J x w] =
      -4 * dFundamentalMinus J x ![u, v, w] := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hJeq : ∀ z, (J.almostComplexStructureAt x) z = J x z := J.almostComplexStructureAt_apply x
  have hd := hJ.mextDeriv_fundamentalTwoForm_eq hLC x u v w
  have hk1 := hJ.two_mul_inner_leviCivita_hom_eq x u v w
  have hk2 := hJ.two_mul_inner_leviCivita_hom_eq x v w u
  have hk3 := hJ.two_mul_inner_leviCivita_hom_eq x w u v
  have hn1 : ⟪J x (J.nijenhuis x v w), u⟫ = nijenhuisTensorForm J x (J x u) ![v, w] := by
    rw [nijenhuisTensorForm_apply, inner_neg_right, real_inner_comm, hJ.inner_apply_left]
    ring
  have hn2 : ⟪J x (J.nijenhuis x w u), v⟫ = nijenhuisTensorForm J x (J x v) ![w, u] := by
    rw [nijenhuisTensorForm_apply, inner_neg_right, real_inner_comm, hJ.inner_apply_left]
    ring
  have hn3 : ⟪J x (J.nijenhuis x u v), w⟫ = nijenhuisTensorForm J x (J x w) ![u, v] := by
    rw [nijenhuisTensorForm_apply, inner_neg_right, real_inner_comm, hJ.inner_apply_left]
    ring
  have hj1 : nijenhuisTensorForm J x (J x u) ![v, w] =
      -nijenhuisTensorForm J x (J x u) ![J x v, J x w] := by
    have h := nijenhuisTensorForm_J_middle J hJ x (J x u) (J x v) w
    rw [J.apply_apply, nijenhuisTensorForm_apply, inner_neg_right, inner_neg_left,
      J.nijenhuis_apply_left, inner_neg_right, hJ.inner_apply_right] at h
    rw [nijenhuisTensorForm_apply, inner_neg_right]
    linarith
  have hj2 : nijenhuisTensorForm J x (J x v) ![w, u] =
      -nijenhuisTensorForm J x (J x v) ![J x w, J x u] := by
    have h := nijenhuisTensorForm_J_middle J hJ x (J x v) (J x w) u
    rw [J.apply_apply, nijenhuisTensorForm_apply, inner_neg_right, inner_neg_left,
      J.nijenhuis_apply_left, inner_neg_right, hJ.inner_apply_right] at h
    rw [nijenhuisTensorForm_apply, inner_neg_right]
    linarith
  have hj3 : nijenhuisTensorForm J x (J x w) ![u, v] =
      -nijenhuisTensorForm J x (J x w) ![J x u, J x v] := by
    have h := nijenhuisTensorForm_J_middle J hJ x (J x w) (J x u) v
    rw [J.apply_apply, nijenhuisTensorForm_apply, inner_neg_right, inner_neg_left,
      J.nijenhuis_apply_left, inner_neg_right, hJ.inner_apply_right] at h
    rw [nijenhuisTensorForm_apply, inner_neg_right]
    linarith
  have hc1 : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, w, u] =
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] :=
    (threeForm_cyclic_apply (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w).symm
  have hc2 : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![w, u, v] =
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] :=
    threeForm_cyclic_apply (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) w u v
  have hc3 : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, J x w, J x u] =
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, J x w] :=
    (threeForm_cyclic_apply (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (J x u) v (J x w)).symm
  have hc4 : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![w, J x u, J x v] =
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![J x u, J x v, w] :=
    threeForm_cyclic_apply (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) w (J x u) (J x v)
  rw [bianchiThreeForm_apply, dFundamentalMinus, threeFormMinus_apply]
  simp only [hJeq]
  change 3 * (3⁻¹ * (nijenhuisTensorForm J x (J x u) ![J x v, J x w] +
    nijenhuisTensorForm J x (J x v) ![J x w, J x u] +
    nijenhuisTensorForm J x (J x w) ![J x u, J x v])) =
    -4 * (4⁻¹ * (TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] -
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![J x u, J x v, w] -
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![J x u, v, J x w] -
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, J x v, J x w]))
  linarith

/-- Bianchi identity `3 (𝔟N)(u, v, w) = 4 (dF)⁻(J u, J v, J w)` for any almost Hermitian
structure `(M, g, J)`. -/
theorem three_mul_bianchi_nijenhuisTensorForm {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    3 * bianchiThreeForm (nijenhuisTensorForm J x) ![u, v, w] =
      4 * dFundamentalMinus J x ![J x u, J x v, J x w] := by
  have h := three_mul_bianchi_nijenhuisTensorForm_J hJ x (J x u) (J x v) (J x w)
  simp only [J.apply_apply] at h
  have hneg : bianchiThreeForm (nijenhuisTensorForm J x) ![-u, -v, -w] =
      -bianchiThreeForm (nijenhuisTensorForm J x) ![u, v, w] := by
    let Φ := bianchiThreeForm (nijenhuisTensorForm J x)
    have ha : Φ ![-u, -v, -w] = -Φ ![u, -v, -w] :=
      (threeForm_isLinearMap_one Φ (-v) (-w)).map_neg u
    have hb : Φ ![u, -v, -w] = -Φ ![u, v, -w] :=
      (threeForm_isLinearMap_two Φ u (-w)).map_neg v
    have hc : Φ ![u, v, -w] = -Φ ![u, v, w] :=
      (threeForm_isLinearMap_three Φ u v).map_neg w
    change Φ ![-u, -v, -w] = -Φ ![u, v, w]
    linarith
  linarith

private lemma covDerivFundamental_apply_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    covDerivFundamental J x u ![v, w] =
      (3⁻¹ : ℝ) * dFundamentalMinus J x ![u, v, w] -
        (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x u) ![v, w] +
        (2⁻¹ : ℝ) *
          (dFundamentalPlus J x ![u, v, w] - dFundamentalPlus J x ![u, J x v, J x w]) := by
  rw [covDerivFundamental_apply hJ]
  have hk := hJ.two_mul_inner_leviCivita_hom_eq x u v w
  have hn : ⟪J x (J.nijenhuis x v w), u⟫ = nijenhuisTensorForm J x (J x u) ![v, w] := by
    rw [nijenhuisTensorForm_apply, inner_neg_right, real_inner_comm, hJ.inner_apply_left]
    ring
  have hd1 : (TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] : ℝ) =
      dFundamentalMinus J x ![u, v, w] + dFundamentalPlus J x ![u, v, w] := by
    have h := congrArg (fun Φ : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ ↦ Φ ![u, v, w])
      (threeFormMinus_add_threeFormPlus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)).symm
    exact h
  have hd2 : (TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, J x v, J x w] : ℝ) =
      dFundamentalMinus J x ![u, J x v, J x w] + dFundamentalPlus J x ![u, J x v, J x w] := by
    have h := congrArg (fun Φ : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ ↦ Φ ![u, J x v, J x w])
      (threeFormMinus_add_threeFormPlus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)).symm
    exact h
  have hdm : dFundamentalMinus J x ![u, J x v, J x w] = -dFundamentalMinus J x ![u, v, w] := by
    simpa [dFundamentalMinus, J.almostComplexStructureAt_apply x] using
      threeFormMinus_apply_J_middle_right (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w
  have hnt : nijenhuisTensorForm J x (J x u) ![v, w] =
      nijenhuisTraceless J x (J x u) ![v, w] +
        bianchiThreeForm (nijenhuisTensorForm J x) ![J x u, v, w] := by
    rw [nijenhuisTraceless, tracelessTorsionTensor_apply]; ring
  have hb := three_mul_bianchi_nijenhuisTensorForm hJ x (J x u) v w
  simp only [J.apply_apply] at hb
  have hdm2 : dFundamentalMinus J x ![-u, J x v, J x w] = dFundamentalMinus J x ![u, v, w] := by
    have ha : dFundamentalMinus J x ![-u, J x v, J x w] =
        -dFundamentalMinus J x ![u, J x v, J x w] :=
      (threeForm_isLinearMap_one (dFundamentalMinus J x) (J x v) (J x w)).map_neg u
    rw [ha, hdm]; ring
  linarith

private lemma nijenhuisTraceless_J_left_middle
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![J x v, w] = -nijenhuisTraceless J x u ![v, w] := by
  simp only [nijenhuisTraceless, tracelessTorsionTensor_apply]
  have hn : nijenhuisTensorForm J x (J x u) ![J x v, w] = -nijenhuisTensorForm J x u ![v, w] := by
    rw [nijenhuisTensorForm_J_left J hJ x u (J x v) w, J.apply_apply, nijenhuisTensorForm_apply,
      inner_neg_right]
    have hmn : J.nijenhuis x (-v) w = -J.nijenhuis x v w := by
      have h1 := J.nijenhuis_apply_left (J x v) w
      have h2 := J.nijenhuis_apply_left v w
      simp only [J.apply_apply] at h1
      rw [h1, h2]
      dsimp only
      rw [(J.toEndomorphism x).map_neg, neg_neg]
      exact J.apply_apply x (J.nijenhuis x v w)
    rw [hmn, inner_neg_right, nijenhuisTensorForm_apply, inner_neg_right]
  have hb1 := three_mul_bianchi_nijenhuisTensorForm hJ x (J x u) (J x v) w
  have hb2 := three_mul_bianchi_nijenhuisTensorForm hJ x u v w
  simp only [J.apply_apply] at hb1
  have ha1 : dFundamentalMinus J x ![-u, -v, J x w] = dFundamentalMinus J x ![u, v, J x w] := by
    have h1 := (threeForm_isLinearMap_one (dFundamentalMinus J x) (-v) (J x w)).map_neg u
    have h2 := (threeForm_isLinearMap_two (dFundamentalMinus J x) u (J x w)).map_neg v
    linarith
  have ha2 : dFundamentalMinus J x ![J x u, J x v, J x w] =
      -dFundamentalMinus J x ![u, v, J x w] := by
    simpa [dFundamentalMinus, J.almostComplexStructureAt_apply x] using
      threeFormMinus_apply_J_left_middle (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v (J x w)
  rw [ha1] at hb1
  rw [ha2] at hb2
  linarith

private lemma nijenhuisTraceless_J_left_right
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![v, J x w] = -nijenhuisTraceless J x u ![v, w] := by
  have hs1 : nijenhuisTraceless J x (J x u) ![v, J x w] =
      -nijenhuisTraceless J x (J x u) ![J x w, v] := by
    have hv : ![v, J x w] = ![J x w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    simpa using (nijenhuisTraceless J x (J x u)).toAlternatingMap.map_swap ![J x w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  have hs2 : nijenhuisTraceless J x u ![v, w] = -nijenhuisTraceless J x u ![w, v] := by
    have hv : ![v, w] = ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    simpa using (nijenhuisTraceless J x u).toAlternatingMap.map_swap ![w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  rw [hs1, nijenhuisTraceless_J_left_middle hJ, hs2, neg_neg]

private lemma nijenhuisTraceless_J_middle_right
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x u ![J x v, J x w] = -nijenhuisTraceless J x u ![v, w] := by
  have h := nijenhuisTraceless_J_left_middle hJ x (J x u) v (J x w)
  rw [J.apply_apply, nijenhuisTraceless_J_left_right hJ] at h
  have hneg : nijenhuisTraceless J x (-u) ![J x v, J x w] =
      -nijenhuisTraceless J x u ![J x v, J x w] := by
    simp [map_neg]
  linarith

private lemma threeForm_swap_zero_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![v, u, w] = -Φ ![u, v, w] := by
  have h : ![v, u, w] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i; fin_cases i <;> rfl
  rw [h]
  simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 1)

private lemma threeForm_swap_one_two {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![u, w, v] = -Φ ![u, v, w] := by
  have h : ![u, w, v] = ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i; fin_cases i <;> rfl
  rw [h]
  simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (1 : Fin 3) ≠ 2)

private lemma normSq_covDeriv_orth_AB {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    let Jx := J.almostComplexStructureAt x
    (∑ i, ∑ j, ∑ k,
      ((3⁻¹ : ℝ) * dFundamentalMinus J x ![b i, b j, b k]) *
        (-(2⁻¹ : ℝ) * nijenhuisTraceless J x (Jx (b i)) ![b j, b k])) = 0 := by
  intro b Jx
  have hJeq : ∀ w : TangentSpace I x, Jx w = J x w := J.almostComplexStructureAt_apply x
  have hJx : ∀ u v : TangentSpace I x, ⟪Jx u, Jx v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [hJeq, hJeq]
    exact hJ.inner_apply x u v
  let Φm := dFundamentalMinus J x
  let N0 := nijenhuisTraceless J x
  let S := ∑ i, ∑ j, ∑ k,
    ((3⁻¹ : ℝ) * Φm ![b i, b j, b k]) * (-(2⁻¹ : ℝ) * N0 (Jx (b i)) ![b j, b k])
  have hB_twist : ∀ u v w : TangentSpace I x,
      -(2⁻¹ : ℝ) * N0 (Jx u) ![v, w] = -(2⁻¹ : ℝ) * N0 u ![Jx v, w] := fun u v w ↦ by
    dsimp only [N0]
    have hn := nijenhuisTraceless_J_left_middle hJ x u (J x v) w
    simp only [J.apply_apply] at hn
    have hn2 : nijenhuisTraceless J x (J x u) ![-v, w] =
        -nijenhuisTraceless J x (J x u) ![v, w] :=
      (twoForm_isLinearMap_one (nijenhuisTraceless J x (J x u)) w).map_neg v
    dsimp only at hn2
    have heq : (nijenhuisTraceless J x (J x u)) ![v, w] =
        (nijenhuisTraceless J x u) ![J x v, w] := by linarith
    rw [hJeq, hJeq, heq]
  have hA_twist : ∀ u v w : TangentSpace I x,
      (3⁻¹ : ℝ) * Φm ![u, v, w] = -(3⁻¹ : ℝ) * Φm ![Jx u, v, Jx w] := fun u v w ↦ by
    dsimp only [Φm, dFundamentalMinus]
    rw [threeFormMinus_apply_J_left_right Jx
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w]
    ring
  let D : TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ :=
    fun u v w ↦ -(6⁻¹ : ℝ) * Φm ![Jx u, Jx v, Jx w] * N0 u ![v, w]
  have hS_eq : S = ∑ i, ∑ j, ∑ k, D (b i) (Jx (b j)) (b k) := by
    dsimp only [S, D]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA_twist (b i) (b j) (b k), hB_twist (b i) (b j) (b k), Jx.apply_apply,
      (threeForm_isLinearMap_two Φm (Jx (b i)) (Jx (b k))).map_neg]
    ring
  have hD_J : S = ∑ i, ∑ j, ∑ k, D (b i) (b j) (b k) := by
    rw [hS_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (f := fun j k ↦ D (b i) (Jx (b j)) (b k)),
      Finset.sum_comm (f := fun j k ↦ D (b i) (b j) (b k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let Bk : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun v₁ ↦
          { toFun := fun v₂ ↦
              -(6⁻¹ : ℝ) * Φm ![Jx (b i), Jx v₁, Jx (b k)] * N0 (b i) ![v₂, b k]
            map_add' := fun w₁ w₂ ↦ by
              rw [(twoForm_isLinearMap_one (N0 (b i)) (b k)).map_add]; ring
            map_smul' := fun r w ↦ by
              rw [(twoForm_isLinearMap_one (N0 (b i)) (b k)).map_smul]
              simp only [RingHom.id_apply, smul_eq_mul]; ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Jx.apply_add, (threeForm_isLinearMap_two Φm (Jx (b i)) (Jx (b k))).map_add]
          ring
        map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by
          simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            RingHom.id_apply, smul_eq_mul]
          rw [Jx.apply_smul, (threeForm_isLinearMap_two Φm (Jx (b i)) (Jx (b k))).map_smul]
          simp only [smul_eq_mul]; ring }
    simpa [Bk, D] using sum_orthonormalBasis_bilin_J b Jx hJx Bk
  have hcyc2 : (∑ i, ∑ j, ∑ k, D (b i) (b j) (b k)) = ∑ i, ∑ j, ∑ k, D (b k) (b i) (b j) := by
    calc (∑ i, ∑ j, ∑ k, D (b i) (b j) (b k))
        = ∑ j, ∑ k, ∑ i, D (b i) (b j) (b k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, D (b k) (b i) (b j) := rfl
  have hcyc1 : (∑ i, ∑ j, ∑ k, D (b i) (b j) (b k)) = ∑ i, ∑ j, ∑ k, D (b j) (b k) (b i) := by
    calc (∑ i, ∑ j, ∑ k, D (b i) (b j) (b k))
        = ∑ i, ∑ j, ∑ k, D (b k) (b i) (b j) := hcyc2
      _ = ∑ j, ∑ k, ∑ i, D (b k) (b i) (b j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, D (b j) (b k) (b i) := rfl
  have hsum3 : 3 * S = ∑ i, ∑ j, ∑ k,
      (D (b i) (b j) (b k) + D (b j) (b k) (b i) + D (b k) (b i) (b j)) := by
    have h1 : (∑ i, ∑ j, ∑ k,
        (D (b i) (b j) (b k) + D (b j) (b k) (b i) + D (b k) (b i) (b j))) =
        (∑ i, ∑ j, ∑ k, D (b i) (b j) (b k)) +
          (∑ i, ∑ j, ∑ k, D (b j) (b k) (b i)) +
          (∑ i, ∑ j, ∑ k, D (b k) (b i) (b j)) := by
      simp only [Finset.sum_add_distrib]
    linarith
  have hzero3 : (∑ i, ∑ j, ∑ k,
      (D (b i) (b j) (b k) + D (b j) (b k) (b i) + D (b k) (b i) (b j))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [D, N0, nijenhuisTraceless]
    have hc1 := (threeForm_cyclic_apply Φm (Jx (b i)) (Jx (b j)) (Jx (b k))).symm
    have hc2 := threeForm_cyclic_apply Φm (Jx (b k)) (Jx (b i)) (Jx (b j))
    have htr := tracelessTorsionTensor_cyclic_sum_eq_zero (nijenhuisTensorForm J x)
      (b i) (b j) (b k)
    rw [hc1, hc2]
    calc -(6⁻¹ : ℝ) * Φm ![Jx (b i), Jx (b j), Jx (b k)] *
            tracelessTorsionTensor (nijenhuisTensorForm J x) (b i) ![b j, b k] +
          -(6⁻¹ : ℝ) * Φm ![Jx (b i), Jx (b j), Jx (b k)] *
            tracelessTorsionTensor (nijenhuisTensorForm J x) (b j) ![b k, b i] +
          -(6⁻¹ : ℝ) * Φm ![Jx (b i), Jx (b j), Jx (b k)] *
            tracelessTorsionTensor (nijenhuisTensorForm J x) (b k) ![b i, b j]
        = -(6⁻¹ : ℝ) * Φm ![Jx (b i), Jx (b j), Jx (b k)] *
            (tracelessTorsionTensor (nijenhuisTensorForm J x) (b i) ![b j, b k] +
              tracelessTorsionTensor (nijenhuisTensorForm J x) (b j) ![b k, b i] +
              tracelessTorsionTensor (nijenhuisTensorForm J x) (b k) ![b i, b j]) := by ring
      _ = 0 := by rw [htr, mul_zero]
  change S = 0
  linarith

/-- Gray--Hervella norm formula `‖DF‖² = ‖(dF)⁺‖² + (1 / 4) ‖N⁰‖² + (1 / 3) ‖(dF)⁻‖²` for any
smooth almost Hermitian structure `(M, g, J)`. -/
theorem normSq_covDerivFundamental_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) +
        (4⁻¹ : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (3⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) := by
  let V := TangentSpace I x
  let Jx := J.almostComplexStructureAt x
  have hJeq : ∀ w : V, Jx w = J x w := J.almostComplexStructureAt_apply x
  have hJx : ∀ u v : V, ⟪Jx u, Jx v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [hJeq, hJeq]
    exact hJ.inner_apply x u v
  let b := stdOrthonormalBasis ℝ V
  let Φm := dFundamentalMinus J x
  let Φp := dFundamentalPlus J x
  let N0 := nijenhuisTraceless J x
  let A : V → V → V → ℝ := fun u v w ↦ (3⁻¹ : ℝ) * Φm ![u, v, w]
  let B : V → V → V → ℝ := fun u v w ↦ -(2⁻¹ : ℝ) * N0 (Jx u) ![v, w]
  let C : V → V → V → ℝ := fun u v w ↦ (2⁻¹ : ℝ) * (Φp ![u, v, w] - Φp ![u, Jx v, Jx w])
  have hDF : ∀ u v w : V, covDerivFundamental J x u ![v, w] = A u v w + B u v w + C u v w := by
    intro u v w
    have h := covDerivFundamental_apply_eq hJ x u v w
    dsimp only [A, B, C, Φm, Φp, N0]
    simp only [hJeq]
    linarith
  have hAB : (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) * B (b i) (b j) (b k)) = 0 :=
    normSq_covDeriv_orth_AB hJ x
  have hAC : (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) * C (b i) (b j) (b k)) = 0 := by
    have horth := alternatingFormInner_threeFormMinus_threeFormPlus Jx hJx
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
    rw [alternatingFormInner_three_eq_sum b] at horth
    have hsum1 : (∑ i, ∑ j, ∑ k, Φm ![b i, b j, b k] * Φp ![b i, b j, b k]) = 0 := by
      change (∑ i, ∑ j, ∑ k,
        threeFormMinus Jx (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![b i, b j, b k] *
          threeFormPlus Jx (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![b i, b j, b k]) = 0
      linarith
    have hsum2 : (∑ i, ∑ j, ∑ k, Φm ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) = 0 := by
      have hinv := sum_three_apply_J_middle_right Jx hJx
        (fun u v w ↦ Φm ![u, v, w]) (fun u v w ↦ Φp ![u, v, w])
        (threeForm_isLinearMap_two Φm) (threeForm_isLinearMap_three Φm)
        (threeForm_isLinearMap_two Φp) (threeForm_isLinearMap_three Φp)
      have hneg : (∑ i, ∑ j, ∑ k, Φm ![b i, Jx (b j), Jx (b k)] * Φp ![b i, Jx (b j), Jx (b k)]) =
          -(∑ i, ∑ j, ∑ k, Φm ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm : Φm ![b i, Jx (b j), Jx (b k)] = -Φm ![b i, b j, b k] :=
          threeFormMinus_apply_J_middle_right Jx
            (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) _ _ _
        rw [hm]; ring
      linarith
    simp only [A, C]
    have hrew : (∑ i, ∑ j, ∑ k, ((3⁻¹ : ℝ) * Φm ![b i, b j, b k]) *
        ((2⁻¹ : ℝ) * (Φp ![b i, b j, b k] - Φp ![b i, Jx (b j), Jx (b k)]))) =
        (6⁻¹ : ℝ) * ((∑ i, ∑ j, ∑ k, Φm ![b i, b j, b k] * Φp ![b i, b j, b k]) -
          (∑ i, ∑ j, ∑ k, Φm ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)])) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, hsum1, hsum2]; ring
  have hBC : (∑ i, ∑ j, ∑ k, B (b i) (b j) (b k) * C (b i) (b j) (b k)) = 0 := by
    have hcyc0 :
        (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) = 0 := by
      have hs1 : (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) =
          ∑ i, ∑ j, ∑ k, N0 (b j) ![b k, b i] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
        calc
          (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)])
            = ∑ j, ∑ k, ∑ i, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, N0 (b k) ![b i, b j] * Φp ![Jx (b k), Jx (b i), Jx (b j)] := rfl
          _ = ∑ i, ∑ j, ∑ k, N0 (b k) ![b i, b j] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Finset.sum_congr rfl fun k _ ↦ ?_
              rw [threeForm_cyclic_apply Φp (Jx (b k)) (Jx (b i)) (Jx (b j))]
          _ = ∑ j, ∑ k, ∑ i, N0 (b k) ![b i, b j] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, N0 (b j) ![b k, b i] * Φp ![Jx (b k), Jx (b i), Jx (b j)] := rfl
          _ = ∑ i, ∑ j, ∑ k, N0 (b j) ![b k, b i] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Finset.sum_congr rfl fun k _ ↦ ?_
              rw [threeForm_cyclic_apply Φp (Jx (b k)) (Jx (b i)) (Jx (b j))]
      have hs2 : (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) =
          ∑ i, ∑ j, ∑ k, N0 (b k) ![b i, b j] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
        calc
          (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)])
            = ∑ j, ∑ k, ∑ i, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, N0 (b k) ![b i, b j] * Φp ![Jx (b k), Jx (b i), Jx (b j)] := rfl
          _ = ∑ i, ∑ j, ∑ k, N0 (b k) ![b i, b j] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Finset.sum_congr rfl fun k _ ↦ ?_
              rw [threeForm_cyclic_apply Φp (Jx (b k)) (Jx (b i)) (Jx (b j))]
      have htot : 3 * (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) =
          ∑ i, ∑ j, ∑ k, (N0 (b i) ![b j, b k] + N0 (b j) ![b k, b i] + N0 (b k) ![b i, b j]) *
            Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
        simp only [add_mul, Finset.sum_add_distrib]
        linarith
      have hzero : (∑ i, ∑ j, ∑ k,
          (N0 (b i) ![b j, b k] + N0 (b j) ![b k, b i] + N0 (b k) ![b i, b j]) *
            Φp ![Jx (b i), Jx (b j), Jx (b k)]) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun k _ ↦ ?_
        have hcy := tracelessTorsionTensor_cyclic_sum_eq_zero (nijenhuisTensorForm J x)
          (b i) (b j) (b k)
        change N0 (b i) ![b j, b k] + N0 (b j) ![b k, b i] + N0 (b k) ![b i, b j] = 0 at hcy
        rw [hcy, zero_mul]
      linarith
    have hterm2 :
        (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) = 0 := by
      have hrew : (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) =
          ∑ j, ∑ k, ∑ i, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)] := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      rw [hrew]
      have hrew2 : (∑ j, ∑ k, ∑ i, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) =
          -(∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) := by
        have hswap : (∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) =
            ∑ j, ∑ k, ∑ i, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)] := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        rw [hswap, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let Bij : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
          { toFun := fun u ↦
              { toFun := fun u' ↦ N0 (Jx u) ![b j, b k] * Φp ![u', Jx (b j), Jx (b k)]
                map_add' := fun a c ↦ by rw [(threeForm_isLinearMap_one Φp _ _).map_add]; ring
                map_smul' := fun r a ↦ by
                  simp [(threeForm_isLinearMap_one Φp _ _).map_smul]; ring }
            map_add' := fun a c ↦ LinearMap.ext fun u' ↦ by simp [Jx.apply_add, map_add]; ring
            map_smul' := fun r a ↦ LinearMap.ext fun u' ↦ by
              simp [Jx.apply_smul, map_smul]; ring }
        have hinv := sum_orthonormalBasis_bilin_J b Jx hJx Bij
        dsimp only [Bij, LinearMap.coe_mk, AddHom.coe_mk] at hinv
        have hneg : (∑ i, N0 (Jx (Jx (b i))) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) =
            -(∑ i, N0 (b i) ![b j, b k] * Φp ![Jx (b i), Jx (b j), Jx (b k)]) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Jx.apply_apply, map_neg, ContinuousAlternatingMap.neg_apply, neg_mul]
        linarith
      linarith
    have hterm1 : (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, b j, b k]) = 0 := by
      have hinv := sum_three_apply_J_middle_right Jx hJx
        (fun u v w ↦ N0 (Jx u) ![v, w]) (fun u v w ↦ Φp ![u, v, w])
        (fun u w ↦ twoForm_isLinearMap_one (N0 (Jx u)) w)
        (fun u v ↦ twoForm_isLinearMap_two (N0 (Jx u)) v)
        (threeForm_isLinearMap_two Φp) (threeForm_isLinearMap_three Φp)
      have hneg :
          (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![Jx (b j), Jx (b k)] * Φp ![b i, Jx (b j), Jx (b k)]) =
          -(∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : N0 (Jx (b i)) ![Jx (b j), Jx (b k)] = -N0 (Jx (b i)) ![b j, b k] := by
          simpa [N0, Jx] using nijenhuisTraceless_J_middle_right hJ x (Jx (b i)) (b j) (b k)
        rw [hn]; ring
      linarith
    simp only [B, C]
    have hrew : (∑ i, ∑ j, ∑ k, (-(2⁻¹ : ℝ) * N0 (Jx (b i)) ![b j, b k]) *
        ((2⁻¹ : ℝ) * (Φp ![b i, b j, b k] - Φp ![b i, Jx (b j), Jx (b k)]))) =
        -(4⁻¹ : ℝ) * ((∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, b j, b k]) -
          (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * Φp ![b i, Jx (b j), Jx (b k)])) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, hterm1, hterm2]; ring
  have hAA : (2⁻¹ : ℝ) * (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) ^ 2) =
      (3⁻¹ : ℝ) * TauCeti.alternatingFormInner V 3 Φm Φm := by
    rw [alternatingFormInner_three_self_eq_sum b Φm]
    simp only [A, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [b]; ring
  have hBB : (2⁻¹ : ℝ) * (∑ i, ∑ j, ∑ k, B (b i) (b j) (b k) ^ 2) =
      (4⁻¹ : ℝ) * tensorTwoFormInner N0 N0 := by
    rw [tensorTwoFormInner_eq_sum N0 N0]
    have hinv : (∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] ^ 2) =
        ∑ i, ∑ j, ∑ k, N0 (b i) ![b j, b k] ^ 2 := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let Bjk : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦
            { toFun := fun u' ↦ N0 u ![b j, b k] * N0 u' ![b j, b k]
              map_add' := fun a c ↦ by simp [map_add]; ring
              map_smul' := fun r a ↦ by simp [map_smul]; ring }
          map_add' := fun a c ↦ LinearMap.ext fun u' ↦ by simp [map_add]; ring
          map_smul' := fun r a ↦ LinearMap.ext fun u' ↦ by simp [map_smul]; ring }
      have hBjk := sum_orthonormalBasis_bilin_J b Jx hJx Bjk
      dsimp only [Bjk, LinearMap.coe_mk, AddHom.coe_mk] at hBjk
      simpa only [sq] using hBjk
    simp only [B, sq]
    have hrew : (∑ i, ∑ j, ∑ k, (-(2⁻¹ : ℝ) * N0 (Jx (b i)) ![b j, b k]) *
        (-(2⁻¹ : ℝ) * N0 (Jx (b i)) ![b j, b k])) =
        (4⁻¹ : ℝ) * ∑ i, ∑ j, ∑ k, N0 (Jx (b i)) ![b j, b k] * N0 (Jx (b i)) ![b j, b k] := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]; simp only [← sq] at hrew ⊢
    rw [hinv]; dsimp only [b]; ring
  have hCC : (2⁻¹ : ℝ) * (∑ i, ∑ j, ∑ k, C (b i) (b j) (b k) ^ 2) =
      TauCeti.alternatingFormInner V 3 Φp Φp := by
    rw [alternatingFormInner_three_self_eq_sum b Φp]
    have hsq2 : (∑ i, ∑ j, ∑ k, Φp ![b i, Jx (b j), Jx (b k)] ^ 2) =
        ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2 := by
      simpa [sq] using sum_three_apply_J_middle_right Jx hJx
        (fun u v w ↦ Φp ![u, v, w]) (fun u v w ↦ Φp ![u, v, w])
        (threeForm_isLinearMap_two Φp) (threeForm_isLinearMap_three Φp)
        (threeForm_isLinearMap_two Φp) (threeForm_isLinearMap_three Φp)
    have hcr1 : (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) =
        ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), b j, Jx (b k)] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      have hs1 : Φp ![b j, b i, b k] = -Φp ![b i, b j, b k] :=
        threeForm_swap_zero_one Φp (b i) (b j) (b k)
      have hs2 : Φp ![b j, Jx (b i), Jx (b k)] = -Φp ![Jx (b i), b j, Jx (b k)] :=
        threeForm_swap_zero_one Φp (Jx (b i)) (b j) (Jx (b k))
      rw [hs1, hs2]; ring
    have hcr2 : (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), b j, Jx (b k)]) =
        ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), Jx (b j), b k] := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hs1 : Φp ![b i, b k, b j] = -Φp ![b i, b j, b k] :=
        threeForm_swap_one_two Φp (b i) (b j) (b k)
      have hs2 : Φp ![Jx (b i), b k, Jx (b j)] = -Φp ![Jx (b i), Jx (b j), b k] :=
        threeForm_swap_one_two Φp (Jx (b i)) (Jx (b j)) (b k)
      rw [hs1, hs2]; ring
    have hcrsum :
        (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) +
          (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), b j, Jx (b k)]) +
          (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), Jx (b j), b k]) =
        ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2 := by
      have htot :
          (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2) +
            ((∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) +
              (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), b j, Jx (b k)]) +
              (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![Jx (b i), Jx (b j), b k])) =
          2 * ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2 := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        have hp := threeFormPlus_J_sum_eq_two_mul Jx
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (b i) (b j) (b k)
        change Φp ![b i, b j, b k] + Φp ![Jx (b i), Jx (b j), b k] +
          Φp ![Jx (b i), b j, Jx (b k)] + Φp ![b i, Jx (b j), Jx (b k)] =
          2 * Φp ![b i, b j, b k] at hp
        calc
          Φp ![b i, b j, b k] ^ 2 + (Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)] +
              Φp ![b i, b j, b k] * Φp ![Jx (b i), b j, Jx (b k)] +
              Φp ![b i, b j, b k] * Φp ![Jx (b i), Jx (b j), b k])
            = Φp ![b i, b j, b k] * (Φp ![b i, b j, b k] + Φp ![Jx (b i), Jx (b j), b k] +
                Φp ![Jx (b i), b j, Jx (b k)] + Φp ![b i, Jx (b j), Jx (b k)]) := by ring
          _ = 2 * Φp ![b i, b j, b k] ^ 2 := by rw [hp]; ring
      linarith
    have hcr : 3 * (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)]) =
        ∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2 := by linarith
    have hexp : (∑ i, ∑ j, ∑ k, C (b i) (b j) (b k) ^ 2) =
        (4⁻¹ : ℝ) * ((∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] ^ 2) +
          (∑ i, ∑ j, ∑ k, Φp ![b i, Jx (b j), Jx (b k)] ^ 2) -
          2 * (∑ i, ∑ j, ∑ k, Φp ![b i, b j, b k] * Φp ![b i, Jx (b j), Jx (b k)])) := by
      simp only [C, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, hsq2]
    dsimp only [b] at hcr ⊢
    linarith
  rw [tensorTwoFormInner_eq_sum]
  simp only [hDF, ← sq]
  have hfull :
      (∑ i, ∑ j, ∑ k, (A (b i) (b j) (b k) + B (b i) (b j) (b k) + C (b i) (b j) (b k)) ^ 2) =
        (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) ^ 2) +
          (∑ i, ∑ j, ∑ k, B (b i) (b j) (b k) ^ 2) +
          (∑ i, ∑ j, ∑ k, C (b i) (b j) (b k) ^ 2) +
          2 * (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) * B (b i) (b j) (b k)) +
          2 * (∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) * C (b i) (b j) (b k)) +
          2 * (∑ i, ∑ j, ∑ k, B (b i) (b j) (b k) * C (b i) (b j) (b k)) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only [b] at hAB hAC hBC hAA hBB hCC
  rw [hfull, hAB, hAC, hBC]
  linarith

/-- Specialization of the Gray--Hervella norm formula when `J` is integrable (`J.nijenhuis = 0`):
`‖DF‖² = ‖dF‖²`. -/
theorem normSq_covDerivFundamental_eq_of_nijenhuis_eq_zero
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hN : J.nijenhuis = 0) (x : M) :
    tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) := by
  have hNform : nijenhuisTensorForm J x = 0 := by
    ext u v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, nijenhuisTensorForm_apply, hN]
    simp
  have hbianchi : bianchiThreeForm (nijenhuisTensorForm J x) = 0 := by
    ext w
    have hw : w = ![w 0, w 1, w 2] := (FinVec.etaExpand_eq w).symm
    rw [hw, bianchiThreeForm_apply, hNform]
    simp
  have hN0 : nijenhuisTraceless J x = 0 := by
    ext u v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, nijenhuisTraceless, tracelessTorsionTensor_apply, hbianchi, hNform]
    simp
  have hdm : dFundamentalMinus J x = 0 := by
    ext v
    have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    have h1 := three_mul_bianchi_nijenhuisTensorForm hJ x
      (-J x (v 0)) (-J x (v 1)) (-J x (v 2))
    rw [hbianchi] at h1
    simp only [map_neg, J.apply_apply, neg_neg] at h1
    change 3 * (0 : ℝ) = 4 * dFundamentalMinus J x ![v 0, v 1, v 2] at h1
    change dFundamentalMinus J x ![v 0, v 1, v 2] = 0
    linarith
  have hdp : dFundamentalPlus J x = TauCeti.mextDeriv J.fundamentalTwoForm.1 x := by
    rw [dFundamentalPlus, threeFormPlus_def, ← dFundamentalMinus, hdm, sub_zero]
  rw [normSq_covDerivFundamental_eq hJ x, hN0, hdm, hdp]
  simp

/-! ### 2. Smooth Lee Form, Lee Divergence, and Sixteen Gray--Hervella Classes -/

private def leeTraceEndomorphism (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (v : TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(((leviCivitaConnection I M).hom (leviCivitaConnection I M)
    J.toEndomorphism x).toContinuousLinearMap.flip (J x v))

private lemma leeTraceEndomorphism_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (v u : TangentSpace I x) :
    leeTraceEndomorphism J x v u =
      -((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x u (J x v)) := rfl

private lemma trace_leeTraceEndomorphism_eq_leeCovector
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (leeTraceEndomorphism J x v).toLinearMap =
      leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) v := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJapply : ∀ u, (J.almostComplexStructureAt x) u = J x u :=
    J.almostComplexStructureAt_apply x
  have hJx : ∀ u w : TangentSpace I x,
      ⟪(J.almostComplexStructureAt x) u, (J.almostComplexStructureAt x) w⟫ = ⟪u, w⟫ := fun u w ↦ by
    rw [hJapply, hJapply]
    exact hJ.inner_apply x u w
  rw [LinearMap.trace_eq_sum_inner _ b, leeCovector_apply]
  simp only [hJapply]
  have hd : ∀ i,
      TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, b i, J x (b i)] =
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x v (b i),
          J x (b i)⟫ +
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (b i) (J x (b i)), v⟫ +
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x (b i)) v,
          b i⟫ := fun i ↦ hJ.mextDeriv_fundamentalTwoForm_eq hLC x v (b i) (J x (b i))
  have ht1 : ∀ i,
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x v (b i), J x (b i)⟫ = 0 := by
    intro i
    have hk := hJ.two_mul_inner_leviCivita_hom_eq x v (b i) (J x (b i))
    have hJJ : J x (J x (b i)) = -b i := J.apply_apply x (b i)
    have hd_swap : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, J x (b i), -b i] =
        TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, b i, J x (b i)] := by
      have hneg : TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, J x (b i), -b i] =
          -TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![v, J x (b i), b i] :=
        (threeForm_isLinearMap_three (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
          v (J x (b i))).map_neg (b i)
      have hsw := threeForm_swap_one_two (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
        v (b i) (J x (b i))
      linarith
    have hN0 : J.nijenhuis x (b i) (J x (b i)) = 0 := by
      have h1 := J.nijenhuis_apply_right (b i) (b i)
      have h2 := J.nijenhuis_antisymm (b i) (b i)
      have hself : J.nijenhuis x (b i) (b i) = 0 := by
        apply b.repr.injective
        ext k
        simp only [b.repr_apply_apply, map_zero, PiLp.zero_apply]
        have h2k := congr_arg (fun w ↦ ⟪b k, w⟫) h2
        simp only [inner_neg_right] at h2k
        linarith
      rw [h1, hself]
      dsimp only
      rw [(J.toEndomorphism x).map_zero, neg_zero]
    rw [hJJ, hd_swap, hN0] at hk
    dsimp only at hk
    rw [(J.toEndomorphism x).map_zero, inner_zero_left] at hk
    linarith
  have ht2 : ∀ i,
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (b i) (J x (b i)), v⟫ =
      -⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (b i) (J x v), b i⟫ := by
    intro i
    have hcomm := J.hom_apply_apply (leviCivitaConnection I M) x (b i) (b i)
    have h1 : ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (b i) (J x (b i)), v⟫ =
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (b i) (b i), J x v⟫ := by
      rw [hcomm, inner_neg_left, hJ.inner_apply_left, neg_neg]
    have h2 := hJ.inner_hom_left hLC.isMetricCompatible x (b i) (J x v) (b i)
    have h3 : ⟪J x v, (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (b i) (b i)⟫ =
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (b i) (b i), J x v⟫ := real_inner_comm _ _
    linarith
  have ht3 :
      (∑ i, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (J x (b i)) v, b i⟫) =
      -(∑ i, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (b i) (J x v), b i⟫) := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun w ↦
              ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v,
                -(J x w)⟫
            map_add' := fun w₁ w₂ ↦ by
              dsimp only
              rw [(J.toEndomorphism x).map_add, neg_add, inner_add_right]
            map_smul' := fun r w ↦ by simp [map_smul, inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by simp [map_add, inner_add_left]; ring
        map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by simp [map_smul, inner_smul_left] }
    have hinv := sum_orthonormalBasis_bilin_J b (J.almostComplexStructureAt x) hJx B
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hJapply, J.apply_apply, neg_neg] at hinv
    rw [hinv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hskew := hJ.inner_hom_left hLC.isMetricCompatible x (b i) v (J x (b i))
    rw [inner_neg_right, hskew, neg_neg, real_inner_comm, ht2 i]
  have hdiag : ∀ i,
      ⟪b i, (leeTraceEndomorphism J x v).toLinearMap (b i)⟫ =
        -⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (b i) (J x v), b i⟫ := fun i ↦ by
    change ⟪b i, leeTraceEndomorphism J x v (b i)⟫ = _
    rw [real_inner_comm, leeTraceEndomorphism_apply, inner_neg_left]
  simp only [hdiag, Finset.sum_neg_distrib]
  dsimp only [b] at hd ht1 ht2 ht3 ⊢
  simp only [hd, Finset.sum_add_distrib, ht1, zero_add, ht2, ht3, Finset.sum_neg_distrib]
  ring

private def leeCovectorSmooth (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.trace ℝ (TangentSpace I x) (leeTraceEndomorphism J x v).toLinearMap
      map_add' := fun v₁ v₂ ↦ by
        have h : (leeTraceEndomorphism J x (v₁ + v₂)).toLinearMap =
            (leeTraceEndomorphism J x v₁).toLinearMap +
              (leeTraceEndomorphism J x v₂).toLinearMap := by
          ext u; simp [leeTraceEndomorphism_apply, map_add]; abel
        rw [h, map_add]
      map_smul' := fun r v ↦ by
        have h : (leeTraceEndomorphism J x (r • v)).toLinearMap =
            r • (leeTraceEndomorphism J x v).toLinearMap := by
          ext u; simp [leeTraceEndomorphism_apply, map_smul]
        simp [h] }

private lemma isSmoothForm_leeCovectorSmooth (J : TauCeti.SmoothAlmostComplexStructure I M) :
    TauCeti.IsSmoothForm I ∞ (fun y ↦ covectorToOneForm (leeCovectorSmooth J y)) := by
  refine TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  let bE := Module.finBasis ℝ E
  have hx_mem : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hx_nhds : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx_mem
  have hext (u : E) : CMDiff[e.baseSet] ∞
      (T% (fun y ↦ e.symm y u : Π y : M, TangentSpace I y)) :=
    (e.contMDiffOn_section_baseSet_iff).mpr
      (contMDiffOn_const.congr fun y hy ↦ by simpa using congr_arg Prod.snd (e.apply_mk_symm hy u))
  have hJV : CMDiff[e.baseSet] ∞
      (T% (fun y ↦ J y (e.symm y (v 0)) : Π y : M, TangentSpace I y)) :=
    (J.toEndomorphism.contMDiff.contMDiffOn).clm_bundle_apply (hext (v 0))
  have hJ2 : CMDiff[e.baseSet] ∞
      (T% (fun y ↦ J y (J y (e.symm y (v 0))) : Π y : M, TangentSpace I y)) :=
    (J.toEndomorphism.contMDiff.contMDiffOn).clm_bundle_apply hJV
  have hcoord : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (bE.coord i)
        (e ⟨y, leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i))⟩).2) x := by
    intro i
    have h1_on := CovariantDerivative.contMDiffOn_leviCivitaConnection
      (n := ∞) (m := ∞) (k := ∞) e.open_baseSet (by simp) (by simp) hJ2
    have h1 : CMDiffAt ∞
        (T% (fun y ↦ (leviCivitaConnection I M)
          (fun z ↦ J z (J z (e.symm z (v 0)))) y (e.symm y (bE i)) :
            Π y : M, TangentSpace I y)) x :=
      (h1_on.contMDiffAt hx_nhds).clm_bundle_apply ((hext (bE i)).contMDiffAt hx_nhds)
    have h2_on := CovariantDerivative.contMDiffOn_leviCivitaConnection
      (n := ∞) (m := ∞) (k := ∞) e.open_baseSet (by simp) (by simp) hJV
    have h2 : CMDiffAt ∞
        (T% (fun y ↦ J y ((leviCivitaConnection I M)
          (fun z ↦ J z (e.symm z (v 0))) y (e.symm y (bE i))) : Π y : M, TangentSpace I y)) x :=
      (J.toEndomorphism.contMDiff x).clm_bundle_apply
        ((h2_on.contMDiffAt hx_nhds).clm_bundle_apply ((hext (bE i)).contMDiffAt hx_nhds))
    have h1_tr : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M
          (fun z ↦ J z (J z (e.symm z (v 0)))) y) (e.symm y (bE i))⟩).2) x :=
      (e.contMDiffAt_section_iff hx_mem).mp h1
    have h2_tr : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y ↦ (e ⟨y, J y ((leviCivitaConnection I M
          (fun z ↦ J z (e.symm z (v 0))) y) (e.symm y (bE i)))⟩).2) x :=
      (e.contMDiffAt_section_iff hx_mem).mp h2
    have htr : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y ↦ (e ⟨y, leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i))⟩).2) x := by
      refine ((h1_tr.sub h2_tr).neg).congr_of_eventuallyEq ?_
      filter_upwards [hx_nhds] with y hy
      have hhom := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M)
        (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp))
        ((hJV.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp))
        (e.symm y (bE i))
      have hsec : leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i)) =
          -((leviCivitaConnection I M (fun z ↦ J z (J z (e.symm z (v 0)))) y) (e.symm y (bE i)) -
            J y ((leviCivitaConnection I M
              (fun z ↦ J z (e.symm z (v 0))) y) (e.symm y (bE i)))) := by
        rw [leeTraceEndomorphism_apply]
        exact neg_inj.mpr hhom
      have he2 : ∀ w : TangentSpace I y,
          (e ⟨y, w⟩).2 = e.continuousLinearEquivAt ℝ y hy w := fun w ↦
        congr_arg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ y hy w)
      change (e ⟨y, leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i))⟩).2 =
        -((e ⟨y, (leviCivitaConnection I M
            (fun z ↦ J z (J z (e.symm z (v 0)))) y) (e.symm y (bE i))⟩).2 -
          (e ⟨y, J y ((leviCivitaConnection I M
            (fun z ↦ J z (e.symm z (v 0))) y) (e.symm y (bE i)))⟩).2)
      rw [he2, he2, he2, hsec, map_neg, map_sub]
    exact (bE.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp x htr
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i : Fin (Module.finrank ℝ E),
        (bE.coord i) (e ⟨y, leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i))⟩).2) x :=
    ContMDiffAt.sum fun i _ ↦ hcoord i
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hx_nhds] with y hy
  have hvec : (⇑(Trivialization.symmL ℝ e y) ∘ v) = ![e.symm y (v 0)] := by
    ext i; fin_cases i
    simpa using Trivialization.symmL_apply (R := ℝ) e hy (v 0)
  change (covectorToOneForm (leeCovectorSmooth J y)) (⇑(Trivialization.symmL ℝ e y) ∘ v) = _
  rw [hvec, covectorToOneForm_apply]
  change LinearMap.trace ℝ (TangentSpace I y)
      (leeTraceEndomorphism J y (e.symm y (v 0))).toLinearMap = _
  let L := e.continuousLinearEquivAt ℝ y hy
  rw [← LinearMap.trace_conj' (leeTraceEndomorphism J y (e.symm y (v 0))).toLinearMap
      L.toLinearEquiv,
    LinearMap.trace_eq_matrix_trace ℝ bE, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  have hconj : L.toLinearEquiv.conj (leeTraceEndomorphism J y (e.symm y (v 0))).toLinearMap (bE i) =
      (e ⟨y, leeTraceEndomorphism J y (e.symm y (v 0)) (e.symm y (bE i))⟩).2 := by
    have he2 : ∀ w : TangentSpace I y, (e ⟨y, w⟩).2 = L w := fun w ↦
      congr_arg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ y hy w)
    have hsymm : L.symm (bE i) = e.symm y (bE i) := by
      apply L.injective
      rw [L.apply_symm_apply, ← he2]
      simpa using (congr_arg Prod.snd (e.apply_mk_symm hy (bE i))).symm
    change L (leeTraceEndomorphism J y (e.symm y (v 0)) (L.symm (bE i))) = _
    rw [hsymm, he2]
  rw [hconj]

/-- The smooth Lee `1`-form `α_F` of an almost Hermitian manifold `(M, g, J)`, defined at each
point `x` by `α_F(v) = (1 / 2) ∑_i dF(v, e_i, J e_i)`. -/
def leeForm (J : TauCeti.SmoothAlmostComplexStructure I M) :
    TauCeti.SmoothForm I M ℝ 1 :=
  ⟨fun y ↦ covectorToOneForm (leeCovectorSmooth J y),
    (isSmoothForm_leeCovectorSmooth J).mem_smoothBundleForms⟩

@[simp]
theorem leeForm_apply {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (v : TangentSpace I x) :
    (leeForm J).1 x ![v] =
      leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) v :=
  trace_leeTraceEndomorphism_eq_leeCovector hJ x v

/-- The Lee codifferential `δ α_F = -div(α_F^♯)` at `x ∈ M`. -/
def leeDivergence (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) : ℝ :=
  -(TauCeti.Manifold.divergence I
    (fun y ↦
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp y
        (leeCovectorSmooth J y))
    x)

/-- Metric characterization of `AlmostHermitian.leeDivergence` in terms of the public `leeForm`
bundle one-form via `TauCeti.SmoothBundleForm.degreeOneEquiv`. -/
theorem leeDivergence_eq_neg_divergence (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) :
    leeDivergence J x =
      -(TauCeti.Manifold.divergence I
        (fun y ↦
          (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp y
            (TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) y).toLinearMap)
        x) := by
  have hfun : ∀ y : M, (leeCovectorSmooth J y).toLinearMap =
      (TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) y).toLinearMap := fun y ↦ by
    ext v
    change leeCovectorSmooth J y v = TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) y v
    rw [TauCeti.SmoothBundleForm.degreeOneEquiv_apply_apply]
    have hv : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
    rw [hv]
    rfl
  rw [leeDivergence]
  simp_rw [hfun]

/-- Membership in the Gray--Hervella class indexed by `(w₁, w₂, w₃, w₄) ∈ Bool⁴` (corresponding
to the direct sum of the components `W_i` with `w_i = true`). -/
@[expose] def IsInGrayHervellaClass (J : TauCeti.SmoothAlmostComplexStructure I M)
    (w₁ w₂ w₃ w₄ : Bool) : Prop :=
  (w₁ = false → ∀ x, dFundamentalMinus J x = 0) ∧
    (w₂ = false → ∀ x, nijenhuisTraceless J x = 0) ∧
    (w₃ = false → ∀ x, primitiveDFundamentalPlus J x = 0) ∧
    (w₄ = false → ∀ x,
      leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) = 0)

/-- Gray--Hervella class `{0}` (`(0, 0, 0, 0)`): Kähler manifolds. -/
@[expose] def IsKahlerGH (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J false false false false

/-- Gray--Hervella class `W₁` (`(1, 0, 0, 0)`): nearly-Kähler manifolds. -/
@[expose] def IsNearlyKahler (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J true false false false

/-- Gray--Hervella class `W₂` (`(0, 1, 0, 0)`): almost-Kähler manifolds. -/
@[expose] def IsAlmostKahler (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J false true false false

/-- Gray--Hervella class `W₃` (`(0, 0, 1, 0)`): balanced / special Hermitian manifolds. -/
@[expose] def IsSpecialHermitian (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J false false true false

/-- Gray--Hervella class `W₄` (`(0, 0, 0, 1)`): locally conformally Kähler manifolds. -/
@[expose] def IsLocallyConformallyKahler (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J false false false true

/-- Gray--Hervella class `W₁ ⊕ W₂` (`(1, 1, 0, 0)`): `(1, 2)`-symplectic / quasi-Kähler
manifolds. -/
@[expose] def IsQuasiKahler (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J true true false false

/-- Gray--Hervella class `W₁ ⊕ W₂ ⊕ W₃` (`(1, 1, 1, 0)`): cosymplectic / semi-Kähler manifolds
(`α_F = 0`). -/
@[expose] def IsCosymplecticGH (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  IsInGrayHervellaClass J true true true false

theorem IsCosymplecticGH.leeCovector_eq_zero {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hcos : IsCosymplecticGH J) (x : M) :
    leeCovector (J.almostComplexStructureAt x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) = 0 :=
  hcos.2.2.2 rfl x

theorem IsKahlerStructure.isKahlerGH {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : IsKahlerGH J := by
  obtain ⟨hH, hc, hN⟩ := (J.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mp hK
  have hNform : ∀ x, nijenhuisTensorForm J x = 0 := fun x ↦ by
    ext u v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, nijenhuisTensorForm_apply, hN]
    simp
  have hd0 : ∀ x, TauCeti.mextDeriv J.fundamentalTwoForm.1 x = 0 := fun x ↦
    (TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hc x
  refine ⟨fun _ x ↦ ?_, fun _ x ↦ ?_, fun _ x ↦ ?_, fun _ x ↦ ?_⟩
  · simp [dFundamentalMinus, hd0 x]
  · ext u v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, nijenhuisTraceless, tracelessTorsionTensor_apply, bianchiThreeForm_apply, hNform x]
    simp
  · rw [primitiveDFundamentalPlus, hd0 x, primitiveThreeFormPlus_zero]
  · simp [hd0 x]

end ManifoldGrayHervella

section Witness

private def stdFourLin : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-v 1, v 0, -v 3, v 2]
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp

private def stdFourACS : TauCeti.AlmostComplexStructure (EuclideanSpace ℝ (Fin 4)) where
  toLinearMap := stdFourLin
  square_neg := LinearMap.ext fun v ↦ by
    ext i; fin_cases i <;> simp [stdFourLin]

/-- Non-degenerate Kähler witness in real dimension `4` (`EuclideanSpace ℝ (Fin 4)`) satisfying
`IsKahlerGH` (class `(0, 0, 0, 0)`). -/
theorem exists_nontrivial_kahler_grayHervella_witness :
    ∃ (J : TauCeti.SmoothAlmostComplexStructure
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) (EuclideanSpace ℝ (Fin 4))),
      J.IsRiemannianHermitian ∧ J.IsKahlerStructure ∧ IsKahlerGH J := by
  have happly : ∀ (y : EuclideanSpace ℝ (Fin 4))
      (w : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) y),
      stdFourACS.constSmooth.toEndomorphism y w = stdFourACS w := fun y w ↦
    TauCeti.AlmostComplexStructure.constSmooth_apply stdFourACS y w
  have hstd_orth : ∀ p' q' : EuclideanSpace ℝ (Fin 4),
      ⟪stdFourACS p', stdFourACS q'⟫ = ⟪p', q'⟫ := by
    intro p' q'
    simp [PiLp.inner_apply, Fin.sum_univ_four, stdFourACS, stdFourLin]
    ring
  have hH : stdFourACS.constSmooth.IsRiemannianHermitian := by
    rw [TauCeti.SmoothAlmostComplexStructure.isRiemannianHermitian_iff]
    intro x u v
    dsimp only
    rw [happly, happly]
    exact hstd_orth u v
  have hc : stdFourACS.constSmooth.fundamentalTwoForm.IsClosed := by
    rw [TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
    intro x
    have hconstF : stdFourACS.constSmooth.fundamentalTwoForm.1 =
        fun _ ↦ fundamentalTwoFormPointwise stdFourACS := by
      funext y; ext a
      have ha : a = ![a 0, a 1] := (FinVec.etaExpand_eq a).symm
      rw [ha, ← TauCeti.SmoothBundleForm.eval₂_apply, hH.fundamentalTwoForm_eval₂_eq]
      dsimp only
      rw [happly]
      let p : EuclideanSpace ℝ (Fin 4) := a 0
      let q : EuclideanSpace ℝ (Fin 4) := a 1
      change ⟪stdFourACS p, q⟫ = fundamentalTwoFormPointwise stdFourACS ![p, q]
      rw [fundamentalTwoFormPointwise_apply stdFourACS hstd_orth]
    rw [hconstF, TauCeti.mextDeriv_const]
    simp
  have hN0 : stdFourACS.constSmooth.nijenhuis = 0 := by
    ext x u v
    rw [TauCeti.AlmostComplexStructure.nijenhuis_constSmooth_hyperkahler]
    simp
  have hK : stdFourACS.constSmooth.IsKahlerStructure :=
    (hH.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr ⟨hc, hN0⟩
  exact ⟨stdFourACS.constSmooth, hH, hK, IsKahlerStructure.isKahlerGH hK⟩
end Witness

end AlmostHermitian
