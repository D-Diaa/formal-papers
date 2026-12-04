/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FoliationDerivatives

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Levi-Civita Connection and Weingarten Operator of a Level-Set Foliation

This module establishes the Gauss-Weingarten decomposition of the ambient Levi-Civita connection
of a level-set foliation metric `g = h(t) + f(x, t)² dt²` on `M × U`, defines the Weingarten
(shape) operator `W_p(v) = -∇_v ν`, and proves its self-adjointness and explicit formulas on
horizontal and normal directions under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.leviCivitaConnection_horiz_congr_slice`: the ambient covariant derivative in
  a horizontal direction depends only on the restriction of the section to the leaf `M × {p.2}`.
* `RiemannianGeometry.LevelSetFoliationMetric.weingarten`: the Weingarten operator
  `W_p(v) = -∇_v ν`.
* `RiemannianGeometry.LevelSetFoliationMetric.leviCivita_horiz_horiz`,
  `RiemannianGeometry.LevelSetFoliationMetric.leviCivita_horiz_horiz_eq`: Gauss formula
  `∇_{X̄} Ȳ = (∇^{h_t}_X Y, 0) - (1/2) f⁻¹ ∂_t h(X, Y) ν`.
* `RiemannianGeometry.LevelSetFoliationMetric.weingarten_inner_horiz`,
  `RiemannianGeometry.LevelSetFoliationMetric.tangentSpaceProdEquiv_weingarten_horiz`,
  `RiemannianGeometry.LevelSetFoliationMetric.weingarten_selfAdjoint_horiz`: second fundamental form
  `g(W(X̄), Ȳ) = -(1/2) f⁻¹ ∂_t h(X, Y)` and symmetry of `W`.
* `RiemannianGeometry.LevelSetFoliationMetric.leviCivita_unitNormal_horiz`,
  `RiemannianGeometry.LevelSetFoliationMetric.leviCivita_unitNormal_unitNormal`,
  `RiemannianGeometry.LevelSetFoliationMetric.tangentSpaceProdEquiv_weingarten_unitNormal`:
  `∇_ν X̄ = -W(X̄) + f⁻¹ X(f) ν` and `∇_ν ν = (-f⁻¹ ∇^{h_t} f, 0)`.
* `RiemannianGeometry.levelSetFoliation_exp_witness`: non-vacuity witness on
  `e^(2t) dx^2 + e^(2x) dt^2`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U : Opens ℝ}

/-! ### 1. Slice locality of horizontal covariant derivatives -/

private theorem mlieBracket_horiz_eq_zero_of_slice_eq_zero
    [IsManifold I ∞ M] {δ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × U}
    (hδ : MDiffAt (T% δ) p) (hzero : ∀ y : M, δ (y, p.2) = 0)
    (v : TangentSpace I p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) (horizVecField (U := U) (FiberBundle.extend E v)) δ p = 0 := by
  have : IsManifold (I.prod 𝓘(ℝ)) (minSmoothness ℝ 2) (M × U) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let X₀ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    horizVecField (U := U) (FiberBundle.extend E v)
  have hX₀ : MDiffAt (T% X₀) p :=
    mdifferentiableAt_horizVecField (U := U) (FiberBundle.mdifferentiableAt_extend I E v)
  have hdiff_chart :=
    TauCeti.mdifferentiableAt_mvfderiv_apply contMDiffAt_extChartAt le_rfl hδ
  refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hX₀ hδ ?_).symm
  simp only [map_zero, hzero p.1, sub_zero]
  rw [mvfderiv_horizVecField hdiff_chart (FiberBundle.extend E v)]
  have hfun : (fun y : M ↦
      mvfderiv (I.prod 𝓘(ℝ)) (extChartAt (I.prod 𝓘(ℝ)) p) (y, p.2) (δ (y, p.2))) =
      fun _ ↦ 0 := by
    funext y
    simp only [hzero y, map_zero]
  rw [hfun, mvfderiv_const, zero_apply]

private theorem leviCivitaConnection_horiz_eq_zero_of_slice_eq_zero
    [IsManifold I ∞ M]
    [RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q)]
    [IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q)]
    {δ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × U}
    (hδ : MDiffAt (T% δ) p) (hzero : ∀ y : M, δ (y, p.2) = 0)
    (X : Π y : M, TangentSpace I y) :
    leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) δ p (horizVecField X p) = 0 := by
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  rw [← horizVecField_extend_eq p X]
  let X₀ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    horizVecField (U := U) (FiberBundle.extend E (X p.1))
  have hX₀ : MDiffAt (T% X₀) p :=
    mdifferentiableAt_horizVecField (U := U) (FiberBundle.mdifferentiableAt_extend I E (X p.1))
  apply ext_inner_right ℝ
  intro z
  rw [inner_zero_left]
  let Z : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q := FiberBundle.extend (E × ℝ) z
  have hZ : MDiffAt (T% Z) p := FiberBundle.mdifferentiableAt_extend (I.prod 𝓘(ℝ)) (E × ℝ) z
  have hZp : Z p = z := FiberBundle.extend_apply_self (E × ℝ) z
  have hkoszul := two_inner_leviCivitaConnection_eq_koszul (I := I.prod 𝓘(ℝ)) (M := M × U)
    hX₀ hδ hZ
  rw [hZp, koszul_apply] at hkoszul
  have ht1 : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (δ q) (Z q)) p (X₀ p) = 0 := by
    rw [mvfderiv_horizVecField (TauCeti.Manifold.mdifferentiableAt_inner hδ hZ)]
    have hfun : (fun y : M ↦ inner ℝ (δ (y, p.2)) (Z (y, p.2))) = fun _ ↦ 0 := by
      funext y
      simp only [hzero y, inner_zero_left]
    rw [hfun, mvfderiv_const, zero_apply]
  have ht2 : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (Z q) (X₀ q)) p (δ p) = 0 := by
    simp only [hzero p.1, map_zero]
  have ht4 : inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) X₀ δ p) (Z p) = 0 := by
    rw [mlieBracket_horiz_eq_zero_of_slice_eq_zero hδ hzero (X p.1), inner_zero_left]
  have ht5 : inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) X₀ Z p) (δ p) = 0 := by
    simp only [hzero p.1, inner_zero_right (𝕜 := ℝ)]
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I.prod 𝓘(ℝ)) (M := M × U)
  have hmet : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (X₀ q) (δ q)) p (Z p) =
      inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) X₀ p (Z p)) (δ p) +
        inner ℝ (X₀ p) (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) δ p (Z p)) := by
    simpa only [innerSL_apply_apply ℝ] using
      ((isMetricCompatible_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.1 hZ hX₀ hδ)
  have htors : leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) δ p (Z p) -
      leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) Z p (δ p) =
      mlieBracket (I.prod 𝓘(ℝ)) Z δ p :=
    (torsion_eq_zero_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.2 hZ hδ
  have ht36 : -mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (X₀ q) (δ q)) p (Z p) -
      inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) δ Z p) (X₀ p) = 0 := by
    rw [hmet]
    simp only [hzero p.1, inner_zero_right (𝕜 := ℝ), zero_add]
    have hZδ : leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) δ p (Z p) =
        -mlieBracket (I.prod 𝓘(ℝ)) δ Z p := by
      rw [hzero p.1, map_zero, sub_zero] at htors
      rw [htors, mlieBracket_swap_apply]
    rw [hZδ, inner_neg_right, real_inner_comm]
    ring
  linarith

/-- The ambient Levi-Civita covariant derivative along a horizontal vector depends only on the
restriction of the differentiated section to the leaf `M × {p.2}`. -/
theorem leviCivitaConnection_horiz_congr_slice
    [IsManifold I ∞ M]
    [RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q)]
    [IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q)]
    {σ₁ σ₂ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × U}
    (hσ₁ : MDiffAt (T% σ₁) p) (hσ₂ : MDiffAt (T% σ₂) p)
    (heq : ∀ y : M, σ₁ (y, p.2) = σ₂ (y, p.2))
    (X : Π y : M, TangentSpace I y) :
    leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) σ₁ p (horizVecField X p) =
      leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) σ₂ p (horizVecField X p) := by
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  let δ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q := σ₁ - σ₂
  have hδ : MDiffAt (T% δ) p := mdifferentiableAt_sub_section hσ₁ hσ₂
  have hzero : ∀ y : M, δ (y, p.2) = 0 := fun y ↦ sub_eq_zero.mpr (heq y)
  have hlin : leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) δ p (horizVecField X p) =
      leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) σ₁ p (horizVecField X p) -
        leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) σ₂ p (horizVecField X p) := by
    have hcov := (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).isCovariantDerivativeOnUniv
    have hadd := hcov.add hδ hσ₂
    have hsum : δ + σ₂ = σ₁ := sub_add_cancel σ₁ σ₂
    rw [hsum] at hadd
    have := DFunLike.congr_fun hadd (horizVecField X p)
    simp only [add_apply] at this
    exact eq_sub_of_add_eq this.symm
  rw [← sub_eq_zero, ← hlin]
  exact leviCivitaConnection_horiz_eq_zero_of_slice_eq_zero hδ hzero X

/-! ### 2. Weingarten operator and Gauss-Weingarten formulas -/

namespace LevelSetFoliationMetric

variable [IsManifold I ∞ M] (F : LevelSetFoliationMetric I M U)

/-- The Weingarten operator (shape operator) `W_p(v) = -∇_v ν` of the level-set foliation
metric at `p ∈ M × U`. -/
def weingarten (p : M × U) :
    TangentSpace (I.prod 𝓘(ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ)) p :=
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  (-leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p)

/-- Definitional formula for `weingarten`. -/
theorem weingarten_def (p : M × U) :
    F.weingarten p =
      (let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
        ⟨F.metric.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
           (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       (-leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p)) := by
  rfl

/-- Evaluation formula for `weingarten`. -/
@[simp, grind =]
theorem weingarten_apply (p : M × U) (v : TangentSpace (I.prod 𝓘(ℝ)) p) :
    F.weingarten p v =
      (let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
        ⟨F.metric.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
           (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       (-leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p v)) := by
  rfl

private theorem mdifferentiableAt_constOpenReal (c : ℝ) (t₀ : U) :
    MDiffAt (T% (fun t : U ↦ (openRealTangentEquiv t).symm c)) t₀ := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent 1 (T% (fun t : U ↦ (openRealTangentEquiv t).symm 1)) :=
    contMDiff_constOne_openReal
  have hsmul := (contMDiff_const (c := c) (n := 1)).smul_section h1
  refine (hsmul.mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  simp only [Pi.smul_apply', smul_eq_mul, ← map_smul, mul_one]

private theorem koszul_horiz_horiz_test {p : M × U}
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) p.1) (hY : MDiffAt (T% Y) p.1)
    (w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    koszul (I.prod 𝓘(ℝ)) (horizVecField X) (horizVecField Y)
        (prodVectorField
          (FiberBundle.extend E (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p w).1)
          (fun t : U ↦
            (openRealTangentEquiv t).symm
              (openRealTangentEquiv p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p w).2)))
        p =
      koszul I X Y (FiberBundle.extend E (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p w).1) p.1 -
        openRealTangentEquiv p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p w).2 *
          F.sliceMetricDeriv p (X p.1) (Y p.1) := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  have hInnerSlice (y : M) (u v : TangentSpace I y) :
      inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
  let Z₁ : Π x : M, TangentSpace I x := FiberBundle.extend E (e w).1
  let c : ℝ := openRealTangentEquiv p.2 (e w).2
  let Z₂ : Π t : U, TangentSpace 𝓘(ℝ) t := fun t ↦ (openRealTangentEquiv t).symm c
  let Z : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q := prodVectorField Z₁ Z₂
  have hZ₁ : MDiffAt (T% Z₁) p.1 := FiberBundle.mdifferentiableAt_extend I E (e w).1
  have hZ₂ : MDiffAt (T% Z₂) p.2 := mdifferentiableAt_constOpenReal c p.2
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_prodVectorField hZ₁ hZ₂
  have hZp : Z p = w := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E (e w).1)
      ((openRealTangentEquiv p.2).injective ((openRealTangentEquiv p.2).apply_symm_apply _))
  have hZ_eq : Z = horizVecField Z₁ + (fun _ : M × U ↦ c) • timeVecField (I := I) (M := M) (U :=
    U) := by
    funext q
    apply (tangentSpaceProdEquiv q).injective
    rw [Pi.add_apply, Pi.smul_apply', map_add, map_smul, tangentSpaceProdEquiv_prodVectorField]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, horizVecField_fst, timeVecField_fst, smul_zero,
        add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, horizVecField_snd, zero_add]
      apply (openRealTangentEquiv q.2).injective
      simp only [Z₂, ContinuousLinearEquiv.apply_symm_apply, map_smul, timeVecField_snd,
        smul_eq_mul, mul_one]
  have hd1 : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (horizVecField Y q) (Z q)) p
      (horizVecField X p) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z₁ y)) p.1 (X p.1) := by
    have hfun : (fun q : M × U ↦ inner ℝ (horizVecField Y q) (Z q)) =
        fun q ↦ (F.sliceMetric q.2).inner q.1 (Y q.1) (Z₁ q.1) := by
      funext q
      rw [hInnerProd, F.inner_eq_of_snd_zero_left (horizVecField_snd Y q), horizVecField_fst,
        tangentSpaceProdEquiv_prodVectorField]
    rw [hfun, mvfderiv_horizVecField ((TauCeti.Manifold.mdifferentiableAt_inner
      (mdifferentiableAt_horizVecField hY) hZ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (congrFun hfun q).symm))]
    exact congrArg (fun φ : M → ℝ ↦ mvfderiv I φ p.1 (X p.1))
      (funext fun y ↦ (hInnerSlice y (Y y) (Z₁ y)).symm)
  have hd2 : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (Z q) (horizVecField X q)) p
      (horizVecField Y p) =
      mvfderiv I (fun y ↦ inner ℝ (Z₁ y) (X y)) p.1 (Y p.1) := by
    have hfun : (fun q : M × U ↦ inner ℝ (Z q) (horizVecField X q)) =
        fun q ↦ (F.sliceMetric q.2).inner q.1 (Z₁ q.1) (X q.1) := by
      funext q
      rw [hInnerProd, F.inner_eq_of_snd_zero_right (horizVecField_snd X q), horizVecField_fst,
        tangentSpaceProdEquiv_prodVectorField]
    rw [hfun, mvfderiv_horizVecField ((TauCeti.Manifold.mdifferentiableAt_inner hZ
      (mdifferentiableAt_horizVecField hX)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (congrFun hfun q).symm))]
    exact congrArg (fun φ : M → ℝ ↦ mvfderiv I φ p.1 (Y p.1))
      (funext fun y ↦ (hInnerSlice y (Z₁ y) (X y)).symm)
  have hd3 : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (horizVecField X q) (horizVecField Y q)) p
      (Z p) =
      mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) p.1 (Z₁ p.1) +
        c * F.sliceMetricDeriv p (X p.1) (Y p.1) := by
    have hfun : (fun q : M × U ↦ inner ℝ (horizVecField X q) (horizVecField Y q)) =
        fun q ↦ (F.sliceMetric q.2).inner q.1 (X q.1) (Y q.1) := by
      funext q
      rw [hInnerProd, F.inner_horiz_horiz]
    have hfun' : (fun y : M ↦ inner ℝ (horizVecField X (y, p.2)) (horizVecField Y (y, p.2))) =
        fun y ↦ inner ℝ (X y) (Y y) := by
      funext y
      rw [hInnerProd, F.inner_horiz_horiz, ← hInnerSlice]
    have hmdiff := TauCeti.Manifold.mdifferentiableAt_inner
      (mdifferentiableAt_horizVecField hX) (mdifferentiableAt_horizVecField hY)
    rw [hZ_eq, Pi.add_apply, Pi.smul_apply', map_add, map_smul, smul_eq_mul,
      mvfderiv_horizVecField hmdiff, hfun', hfun, F.mvfderiv_timeVecField_sliceMetric_inner hX hY]
  have hb1 : inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) (horizVecField Y) p) (Z p) =
      inner ℝ (mlieBracket I X Y p.1) (Z₁ p.1) := by
    rw [mlieBracket_horizVecField hX hY, hInnerProd, hInnerSlice,
      F.inner_eq_of_snd_zero_left (horizVecField_snd _ p), horizVecField_fst,
      tangentSpaceProdEquiv_prodVectorField]
  have hb2 : inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) Z p) (horizVecField Y p) =
      inner ℝ (mlieBracket I X Z₁ p.1) (Y p.1) := by
    have hbr : mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) Z p =
        horizVecField (mlieBracket I X Z₁) p := by
      rw [hZ_eq, mlieBracket_add_right (mdifferentiableAt_horizVecField hZ₁)
          ((contMDiff_const (c := c) (n := 1)).smul_section contMDiff_timeVecField
            |>.mdifferentiableAt one_ne_zero),
        mlieBracket_smul_right mdifferentiableAt_const (mdifferentiableAt_timeVecField p),
        mlieBracket_horizVecField_timeVecField hX, mlieBracket_horizVecField hX hZ₁]
      simp only [mvfderiv_const, zero_apply, zero_smul, smul_zero, add_zero]
    rw [hbr, hInnerProd, hInnerSlice, F.inner_horiz_horiz]
  have hb3 : inner ℝ (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField Y) Z p) (horizVecField X p) =
      inner ℝ (mlieBracket I Y Z₁ p.1) (X p.1) := by
    have hbr : mlieBracket (I.prod 𝓘(ℝ)) (horizVecField Y) Z p =
        horizVecField (mlieBracket I Y Z₁) p := by
      rw [hZ_eq, mlieBracket_add_right (mdifferentiableAt_horizVecField hZ₁)
          ((contMDiff_const (c := c) (n := 1)).smul_section contMDiff_timeVecField
            |>.mdifferentiableAt one_ne_zero),
        mlieBracket_smul_right mdifferentiableAt_const (mdifferentiableAt_timeVecField p),
        mlieBracket_horizVecField_timeVecField hY, mlieBracket_horizVecField hY hZ₁]
      simp only [mvfderiv_const, zero_apply, zero_smul, smul_zero, add_zero]
    rw [hbr, hInnerProd, hInnerSlice, F.inner_horiz_horiz]
  rw [koszul_apply, koszul_apply, hd1, hd2, hd3, hb1, hb2, hb3]
  ring

private abbrev prodBundle (F : LevelSetFoliationMetric I M U) :
    RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  ⟨F.metric.toRiemannianMetric⟩

private abbrev prodSmoothBundle (F : LevelSetFoliationMetric I M U) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) := F.prodBundle
    IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) := F.prodBundle
  IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)

/-- Gauss formula in split tangent coordinates: for horizontal lifts `X̄, Ȳ`,
`∇_{X̄} Ȳ = (∇^{h_t}_X Y, -(1/2) f(p)⁻² ∂_t h(X, Y))`. -/
theorem leviCivita_horiz_horiz {p : M × U}
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) p.1) (hY : MDiffAt (T% Y) p.1) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField Y) p (horizVecField X p)) =
      (leviCivitaConnection I M Y p.1 (X p.1),
        (openRealTangentEquiv p.2).symm
          (-(1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ * F.sliceMetricDeriv p (X p.1) (Y p.1))) := by
  dsimp only
  let _ := F.prodBundle
  let _ := F.prodSmoothBundle
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  have hInnerSlice (y : M) (u v : TangentSpace I y) :
      inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  set e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
  apply e.symm.injective
  apply ext_inner_right ℝ
  intro w
  let Z₁ : Π x : M, TangentSpace I x := FiberBundle.extend E (e w).1
  let c : ℝ := openRealTangentEquiv p.2 (e w).2
  let Z : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    prodVectorField Z₁ (fun t : U ↦ (openRealTangentEquiv t).symm c)
  have hZ₁ : MDiffAt (T% Z₁) p.1 := FiberBundle.mdifferentiableAt_extend I E (e w).1
  have hZ : MDiffAt (T% Z) p :=
    mdifferentiableAt_prodVectorField hZ₁ (mdifferentiableAt_constOpenReal c p.2)
  have hZp : Z p = w := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E (e w).1)
      ((openRealTangentEquiv p.2).injective ((openRealTangentEquiv p.2).apply_symm_apply _))
  have hkoszul := two_inner_leviCivitaConnection_eq_koszul (I := I.prod 𝓘(ℝ)) (M := M × U)
    (mdifferentiableAt_horizVecField hX) (mdifferentiableAt_horizVecField hY) hZ
  rw [F.koszul_horiz_horiz_test hX hY w, ← two_inner_leviCivitaConnection_eq_koszul hX hY hZ₁,
    hZp, hInnerProd] at hkoszul
  dsimp only [Z₁] at hkoszul
  rw [FiberBundle.extend_apply_self E (e w).1] at hkoszul
  rw [e.symm_apply_apply, hInnerProd, hInnerProd, F.inner_eq p (e.symm _) w, e.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← hInnerSlice]
  have hne : F.lapse p ^ 2 ≠ 0 := (F.lapse_sq_pos p).ne'
  have hcancel : F.lapse p ^ 2 *
      (-(1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ * F.sliceMetricDeriv p (X p.1) (Y p.1)) * c =
      -(1 / 2 : ℝ) * c * F.sliceMetricDeriv p (X p.1) (Y p.1) := by
    field_simp [hne]
  rw [hcancel]
  linarith

/-- Gauss formula decomposed into horizontal lift and unit-normal component:
`∇_{X̄} Ȳ = (∇^{h_t}_X Y, 0) - (1/2) f(p)⁻¹ ∂_t h(X, Y) ν`. -/
theorem leviCivita_horiz_horiz_eq {p : M × U}
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) p.1) (hY : MDiffAt (T% Y) p.1) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField Y) p (horizVecField X p) =
      (tangentSpaceProdEquiv p).symm (leviCivitaConnection I M Y p.1 (X p.1), 0) +
        (-(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (X p.1) (Y p.1)) •
          F.unitNormal p := by
  dsimp only
  apply (tangentSpaceProdEquiv p).injective
  rw [F.leviCivita_horiz_horiz hX hY, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, F.unitNormal_fst, smul_zero, add_zero]
  · apply (openRealTangentEquiv p.2).injective
    simp only [Prod.snd_add, Prod.smul_snd, ContinuousLinearEquiv.apply_symm_apply, map_smul,
      F.unitNormal_snd, smul_eq_mul, zero_add]
    have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
    field_simp [hne]

/-- Second fundamental form / Weingarten inner product on horizontal lifts:
`g(W_p(X̄), Ȳ) = -(1/2) f(p)⁻¹ ∂_t h(X, Y)`. -/
theorem weingarten_inner_horiz (p : M × U)
    (X Y : Π x : M, TangentSpace I x) :
    F.metric.inner p (F.weingarten p (horizVecField X p)) (horizVecField Y p) =
      -(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (X p.1) (Y p.1) := by
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  let _ := F.prodBundle
  let _ := F.prodSmoothBundle
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  rw [← horizVecField_extend_eq p X, ← horizVecField_extend_eq p Y]
  let X₀ : Π x : M, TangentSpace I x := FiberBundle.extend E (X p.1)
  let Y₀ : Π x : M, TangentSpace I x := FiberBundle.extend E (Y p.1)
  have hX₀ : MDiffAt (T% X₀) p.1 := FiberBundle.mdifferentiableAt_extend I E (X p.1)
  have hY₀ : MDiffAt (T% Y₀) p.1 := FiberBundle.mdifferentiableAt_extend I E (Y p.1)
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I.prod 𝓘(ℝ)) (M := M × U)
  have hmet : mvfderiv (I.prod 𝓘(ℝ))
      (fun q ↦ inner ℝ (F.unitNormal q) (horizVecField Y₀ q)) p (horizVecField X₀ p) =
      inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (horizVecField X₀ p))
        (horizVecField Y₀ p) +
      inner ℝ (F.unitNormal p)
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField Y₀) p (horizVecField X₀ p)) := by
    simpa only [innerSL_apply_apply ℝ] using
      ((isMetricCompatible_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.1
        (mdifferentiableAt_horizVecField hX₀) (F.mdifferentiableAt_unitNormal p)
        (mdifferentiableAt_horizVecField hY₀))
  have horth : (fun q : M × U ↦ inner ℝ (F.unitNormal q) (horizVecField Y₀ q)) = fun _ ↦ 0 := by
    funext q
    rw [hInnerProd, F.inner_unitNormal_horiz]
  rw [horth, mvfderiv_const, zero_apply] at hmet
  have hK : inner ℝ (F.unitNormal p)
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField Y₀) p (horizVecField X₀ p)) =
      -(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (X₀ p.1) (Y₀ p.1) := by
    rw [hInnerProd, F.leviCivita_horiz_horiz_eq hX₀ hY₀, map_add, map_smul, smul_eq_mul,
      F.inner_eq_zero_of_fst_zero_of_snd_zero (F.unitNormal_fst p)
        (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _)),
      F.inner_unitNormal_self, zero_add, mul_one]
  rw [weingarten_apply]
  dsimp only [X₀, Y₀] at hmet hK ⊢
  rw [hInnerProd, hInnerProd] at hmet
  rw [hInnerProd] at hK
  change F.metric.inner p
      (-(leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p
        (horizVecField (FiberBundle.extend E (X p.1)) p)))
      (horizVecField (FiberBundle.extend E (Y p.1)) p) =
    -(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (X p.1) (Y p.1)
  rw [map_neg, neg_apply]
  rw [FiberBundle.extend_apply_self E (X p.1), FiberBundle.extend_apply_self E (Y p.1)] at hK
  linarith

/-- Self-adjointness of `F.weingarten p` on horizontal lifts. -/
theorem weingarten_selfAdjoint_horiz (p : M × U)
    (X Y : Π x : M, TangentSpace I x) :
    F.metric.inner p (F.weingarten p (horizVecField X p)) (horizVecField Y p) =
      F.metric.inner p (horizVecField X p) (F.weingarten p (horizVecField Y p)) := by
  rw [F.metric.symm p (horizVecField X p), F.weingarten_inner_horiz, F.weingarten_inner_horiz,
    F.sliceMetricDeriv_symm]

/-- Split coordinates of `F.weingarten p (horizVecField X p)`:
`W_p(X̄) = (-(1/2) f(p)⁻¹ ∂_t h^{op}(X), 0)`. -/
theorem tangentSpaceProdEquiv_weingarten_horiz (p : M × U)
    (X : Π x : M, TangentSpace I x) :
    tangentSpaceProdEquiv p (F.weingarten p (horizVecField X p)) =
      ((-(1 / 2 : ℝ) * (F.lapse p)⁻¹) • F.sliceMetricDerivOp p (X p.1), 0) := by
  apply Prod.ext
  · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    have hInnerSlice (y : M) (u v : TangentSpace I y) :
        inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, RCLike.conj_to_real, hInnerSlice, hInnerSlice,
      F.sliceMetric_inner_sliceMetricDerivOp]
    have h1 := F.weingarten_inner_horiz p X (FiberBundle.extend E v)
    rw [F.inner_eq_of_snd_zero_right (horizVecField_snd _ p), horizVecField_fst,
      FiberBundle.extend_apply_self E v] at h1
    exact h1
  · let _ := F.prodBundle
    let _ := F.prodSmoothBundle
    have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
        inner ℝ u v = F.metric.inner q u v := rfl
    have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
    apply (openRealTangentEquiv p.2).injective
    rw [map_zero]
    have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I.prod 𝓘(ℝ)) (M := M × U)
    have hX₀ : MDiffAt (T% (horizVecField (U := U) (FiberBundle.extend E (X p.1)))) p :=
      mdifferentiableAt_horizVecField (FiberBundle.mdifferentiableAt_extend I E (X p.1))
    have hmet : mvfderiv (I.prod 𝓘(ℝ))
        (fun q ↦ inner ℝ (F.unitNormal q) (F.unitNormal q)) p
        (horizVecField (FiberBundle.extend E (X p.1)) p) =
        inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p
          (horizVecField (FiberBundle.extend E (X p.1)) p)) (F.unitNormal p) +
        inner ℝ (F.unitNormal p) (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p
          (horizVecField (FiberBundle.extend E (X p.1)) p)) := by
      simpa only [innerSL_apply_apply ℝ] using
        ((isMetricCompatible_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.1 hX₀
          (F.mdifferentiableAt_unitNormal p) (F.mdifferentiableAt_unitNormal p))
    rw [horizVecField_extend_eq p X] at hmet
    have hconst : (fun q : M × U ↦ inner ℝ (F.unitNormal q) (F.unitNormal q)) = fun _ ↦ 1 := by
      funext q
      rw [hInnerProd, F.inner_unitNormal_self]
    have hcomm : inner ℝ (F.unitNormal p)
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (horizVecField X p)) =
        inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (horizVecField X p))
          (F.unitNormal p) := real_inner_comm _ _
    rw [hconst, mvfderiv_const, zero_apply, hcomm] at hmet
    have hperp : F.metric.inner p (F.weingarten p (horizVecField X p)) (F.unitNormal p) = 0 := by
      rw [weingarten_apply]
      dsimp only
      rw [← hInnerProd, inner_neg_left]
      linarith
    rw [F.inner_unitNormal_eq_lapse_mul_snd] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left (F.lapse_ne_zero p)

/-- Covariant derivative of a horizontal lift along the unit normal:
`∇_ν X̄ = -W_p(X̄) + f(p)⁻¹ X(f) ν`. -/
theorem leviCivita_unitNormal_horiz {p : M × U}
    {X : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) p.1) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField X) p (F.unitNormal p) =
      -F.weingarten p (horizVecField X p) +
        ((F.lapse p)⁻¹ * mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1)) • F.unitNormal p := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I.prod 𝓘(ℝ)) (M := M × U)
  have htors := (torsion_eq_zero_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.2
    (F.mdifferentiableAt_unitNormal p) (mdifferentiableAt_horizVecField hX)
  rw [mlieBracket_swap_apply, F.mlieBracket_horizVecField_unitNormal hX, neg_mul, neg_smul,
    neg_neg] at htors
  rw [weingarten_apply]
  dsimp only
  rw [neg_neg]
  exact sub_eq_iff_eq_add'.mp htors

/-- Normal geodesic acceleration in split tangent coordinates:
`∇_ν ν = (-f(p)⁻¹ ∇^{h_t} f, 0)`. -/
theorem leviCivita_unitNormal_unitNormal (p : M × U) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p)) =
      (-(F.lapse p)⁻¹ • F.sliceGradientLapse p, 0) := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I.prod 𝓘(ℝ)) (M := M × U)
  apply Prod.ext
  · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    have hInnerSlice (y : M) (u v : TangentSpace I y) :
        inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, RCLike.conj_to_real, hInnerSlice, hInnerSlice,
      F.sliceMetric_inner_sliceGradientLapse]
    let X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    have hX : MDiffAt (T% X) p.1 := FiberBundle.mdifferentiableAt_extend I E v
    have hXv : X p.1 = v := FiberBundle.extend_apply_self E v
    have hmet : mvfderiv (I.prod 𝓘(ℝ))
        (fun q ↦ inner ℝ (F.unitNormal q) (horizVecField X q)) p (F.unitNormal p) =
        inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
          (horizVecField X p) +
        inner ℝ (F.unitNormal p)
          (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField X) p (F.unitNormal p)) := by
      simpa only [innerSL_apply_apply ℝ] using
        ((isMetricCompatible_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.1
          (F.mdifferentiableAt_unitNormal p) (F.mdifferentiableAt_unitNormal p)
          (mdifferentiableAt_horizVecField hX))
    have horth : (fun q : M × U ↦ inner ℝ (F.unitNormal q) (horizVecField X q)) = fun _ ↦ 0 := by
      funext q
      rw [hInnerProd, F.inner_unitNormal_horiz]
    rw [horth, mvfderiv_const, zero_apply, F.leviCivita_unitNormal_horiz hX,
      inner_add_right, inner_smul_right, hInnerProd p (F.unitNormal p) (F.unitNormal p),
      F.inner_unitNormal_self, mul_one, hXv] at hmet
    have hW_orth : F.metric.inner p (F.unitNormal p) (-F.weingarten p (horizVecField X p)) = 0 := by
      rw [F.metric.symm, F.inner_unitNormal_eq_lapse_mul_snd, map_neg, Prod.snd_neg,
        (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p X)).2, neg_zero, map_zero,
        mul_zero]
    rw [hInnerProd, hInnerProd, hW_orth, zero_add] at hmet
    have h1 : F.metric.inner p
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
        (horizVecField X p) =
        -(F.lapse p)⁻¹ * mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 v := by
      linarith
    rwa [F.inner_eq_of_snd_zero_right (horizVecField_snd X p), horizVecField_fst, hXv] at h1
  · apply (openRealTangentEquiv p.2).injective
    rw [map_zero]
    have hmet : mvfderiv (I.prod 𝓘(ℝ))
        (fun q ↦ inner ℝ (F.unitNormal q) (F.unitNormal q)) p (F.unitNormal p) =
        inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
          (F.unitNormal p) +
        inner ℝ (F.unitNormal p)
          (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p)) := by
      simpa only [innerSL_apply_apply ℝ] using
        ((isMetricCompatible_iff (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U))).mp hlc.1
          (F.mdifferentiableAt_unitNormal p) (F.mdifferentiableAt_unitNormal p)
          (F.mdifferentiableAt_unitNormal p))
    have hconst : (fun q : M × U ↦ inner ℝ (F.unitNormal q) (F.unitNormal q)) = fun _ ↦ 1 := by
      funext q
      rw [hInnerProd, F.inner_unitNormal_self]
    have hcomm : inner ℝ (F.unitNormal p)
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p)) =
        inner ℝ (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
          (F.unitNormal p) := real_inner_comm _ _
    rw [hconst, mvfderiv_const, zero_apply, hcomm] at hmet
    have hperp : F.metric.inner p
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
        (F.unitNormal p) = 0 := by
      rw [← hInnerProd]
      linarith
    rw [F.inner_unitNormal_eq_lapse_mul_snd] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left (F.lapse_ne_zero p)

/-- Split coordinates of `F.weingarten p (F.unitNormal p)`:
`W_p(ν) = (f(p)⁻¹ ∇^{h_t} f, 0)`. -/
theorem tangentSpaceProdEquiv_weingarten_unitNormal (p : M × U) :
    tangentSpaceProdEquiv p (F.weingarten p (F.unitNormal p)) =
      ((F.lapse p)⁻¹ • F.sliceGradientLapse p, 0) := by
  rw [weingarten_apply]
  dsimp only
  simp only [map_neg, F.leviCivita_unitNormal_unitNormal p, Prod.neg_mk, neg_smul, neg_neg,
    neg_zero]

end LevelSetFoliationMetric

/-! ### 3. Concrete non-vacuity witness -/

/-- Non-vacuity witness for `e^(2t) dx^2 + e^(2x) dt^2` on `ℝ × (⊤ : Opens ℝ)` at `(0, 0)`,
verifying both `g(W(∂_x), ∂_x) = -1` and `∇_ν ν = (-∂_x, 0)`. -/
theorem levelSetFoliation_exp_witness :
    let F : LevelSetFoliationMetric 𝓘(ℝ) ℝ (⊤ : Opens ℝ) :=
      LevelSetFoliationMetric.timeConformalProd
        ((riemannianMetricVectorSpace ℝ).ofLE (by simp))
        (fun t : (⊤ : Opens ℝ) ↦ Real.exp (2 * (t : ℝ)))
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
          contMDiff_subtype_val)
        (fun _ ↦ Real.exp_pos _)
        (fun p : ℝ × (⊤ : Opens ℝ) ↦ Real.exp p.1)
        (Real.contDiff_exp.contMDiff.comp contMDiff_fst)
        (fun _ ↦ Real.exp_pos _)
    let p₀ : ℝ × (⊤ : Opens ℝ) := (0, ⟨0, trivial⟩)
    let X₀ : Π x : ℝ, TangentSpace 𝓘(ℝ) x :=
      fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1
    F.metric.inner p₀ (F.weingarten p₀ (horizVecField X₀ p₀)) (horizVecField X₀ p₀) = -1 ∧
      let _ : RiemannianBundle
          (fun q : ℝ × (⊤ : Opens ℝ) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
        ⟨F.metric.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
          (fun q : ℝ × (⊤ : Opens ℝ) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
      tangentSpaceProdEquiv p₀
          (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × (⊤ : Opens ℝ))
            F.unitNormal p₀ (F.unitNormal p₀)) =
        ((-1 : ℝ) • X₀ p₀.1, 0) := by
  intro F p₀ X₀
  have hlapse : F.lapse p₀ = 1 := by
    simp [F, p₀, LevelSetFoliationMetric.timeConformalProd_lapse]
  have hderiv : F.sliceMetricDeriv p₀ (X₀ p₀.1) (X₀ p₀.1) = 2 := by
    rw [LevelSetFoliationMetric.sliceMetricDeriv_apply]
    have hfun : openRealExtend (⊤ : Opens ℝ)
        (fun t : (⊤ : Opens ℝ) ↦ (F.sliceMetric t).inner p₀.1 (X₀ p₀.1) (X₀ p₀.1)) =
        fun s : ℝ ↦ Real.exp (2 * s) := by
      funext s
      rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
      simp [F, p₀, X₀, LevelSetFoliationMetric.timeConformalProd_sliceMetric,
        constRescaleMetric_inner, riemannianMetricVectorSpace_real_inner]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) 2 (p₀.2 : ℝ) := by
      simpa [p₀] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).exp
    exact hd.deriv
  refine ⟨?_, ?_⟩
  · rw [F.weingarten_inner_horiz, hlapse, hderiv]
    norm_num
  · dsimp only
    rw [F.leviCivita_unitNormal_unitNormal, hlapse, inv_one]
    congr 1
    let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨(F.sliceMetric p₀.2).toRiemannianMetric⟩
    have hInnerSlice (y : ℝ) (u v : TangentSpace 𝓘(ℝ) y) :
        inner ℝ u v = (F.sliceMetric p₀.2).inner y u v := rfl
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, hInnerSlice, hInnerSlice,
      F.sliceMetric_inner_sliceGradientLapse]
    have hlapse_slice : (fun y : ℝ ↦ F.lapse (y, p₀.2)) = Real.exp := by
      funext y
      simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
    rw [hlapse_slice]
    have hmvf : mvfderiv 𝓘(ℝ) Real.exp p₀.1 v =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀.1 v := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        show p₀.1 = (0 : ℝ) from rfl, (Real.hasDerivAt_exp (0 : ℝ)).hasFDerivAt.fderiv]
      simp
    rw [hmvf]
    simp [F, p₀, X₀, LevelSetFoliationMetric.timeConformalProd_sliceMetric,
      constRescaleMetric_inner, riemannianMetricVectorSpace_real_inner]

end RiemannianGeometry
