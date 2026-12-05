/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.BostEvaluationSlope
public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.HarderNarasimhan
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicNormedLattice
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianDuality
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeFiltration

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.KernelSiegelBounds
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Bost Morphism Heights, Duality Slope Negation, and Harder–Narasimhan Layer-Cake Bounds

Develops J.-B. Bost's slope-method inequalities for morphisms of adelic Hermitian lattices over
number fields, exact duality and Serre-duality slope negation, Harder–Narasimhan layer-cake
identities, and rank-weighted Markov slope-excess corank bounds under standard Lean axioms.

## References

* J.-B. Bost, *Séminaire Bourbaki* Exp. 795, Astérisque **237** (1996), 115--161.
* J.-B. Bost, *Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 161--221 (§4).
* U. Stuhler, *Arch. Math. (Basel)* **27** (1976), 604--610.
* D. R. Grayson, *Comment. Math. Helv.* **59** (1984), 600--634.
-/

noncomputable section
public section

open Finset IsDedekindDomain LinearMap MeasureTheory Module NumberField NumberField.InfinitePlace
open Real
open Submodule (IsArakelovDegree HarderNarasimhanFiltration harderNarasimhanFiltration
  quotientArakelovDegree quotientArakelovDegree_def quotientArakelovSlope quotientArakelovSlope_def
  quotientArakelovSlope_bot_left arakelovSlope arakelovSlope_def
  arakelovSlope_le_maximalArakelovSlope maximalArakelovSlope maximalArakelovSlope_def
  rankShiftDegree rankShiftDegree_def IsSlopeSemistable
  isSlopeSemistable_iff_le_quotientArakelovSlope bostDeg_le_finrank_mul_maximalArakelovSlope
  exists_arakelovSlope_eq_maximalArakelovSlope arakelovSlope_quotientArakelovDegree_map
  rankShiftDegree_harderNarasimhanFiltration_length rankShiftDegree_harderNarasimhanFiltration_slope
  finrank_quotient_add_finrank one_le_finrank_iff)
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian
open HermitianMetric (comapLinearEquiv_realCore_inner comapLinearEquiv_complexCore_inner
  subspace_realCore_inner subspace_complexCore_inner quotient_realCore_inner
  quotient_complexCore_inner scale_realCore_inner scale_complexCore_inner
  subspaceArchIsometry_realPart subspaceArchIsometry_complexPart)

/-! ### Section 1: Morphism Height, Bost Quotient-Degree Inequality, and Duality Slope Negation -/
section MetricHelpers
variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  obtain rfl : f₁ = f₂ := funext fun x ↦ funext (h x); rfl

private lemma placeFiberMap_comp_apply {𝕜 A B C : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : B →ₗ[K] C) (g : A →ₗ[K] B) (x : PlaceFiber φ A) :
    placeFiberMap φ f (placeFiberMap φ g x) = placeFiberMap φ (f.comp g) x := by
  rw [← LinearMap.comp_apply, ← placeFiberMap_comp]

private lemma placeFiberEquiv_apply_eq_map {𝕜 A B : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (e : A ≃ₗ[K] B)
    (x : PlaceFiber φ A) : placeFiberEquiv φ e x = placeFiberMap φ e.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberEquiv_tmul, placeFiberMap_tmul]; rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma quotientRealEquiv_mkQ (M : HermitianMetric K V) (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) (x : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    M.quotientRealEquiv S w (placeFiberMap (w.1.embedding_of_isReal w.2) S.mkQ x) =
      Submodule.Quotient.mk (ArchRealFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, M.quotientRealEquiv_tmul_mk]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]; rfl

private lemma quotientComplexEquiv_mkQ (M : HermitianMetric K V) (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (x : PlaceFiber w.1.embedding V) :
    M.quotientComplexEquiv S w (placeFiberMap w.1.embedding S.mkQ x) =
      Submodule.Quotient.mk (ArchComplexFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, M.quotientComplexEquiv_tmul_mk]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]; rfl

/-- Membership characterization for `HermitianMetric.quotientRealSub`. -/
lemma HermitianMetric.mem_quotientRealSub_iff (M : HermitianMetric K V) (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber M w) :
    x ∈ M.quotientRealSub S w ↔ placeFiberMap (w.1.embedding_of_isReal w.2) S.mkQ x.val = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← quotientRealEquiv_mkQ M S w x.val]
  exact (M.quotientRealEquiv S w).map_eq_zero_iff

/-- Membership characterization for `HermitianMetric.quotientComplexSub`. -/
lemma HermitianMetric.mem_quotientComplexSub_iff (M : HermitianMetric K V) (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (x : ArchComplexFiber M w) :
    x ∈ M.quotientComplexSub S w ↔ placeFiberMap w.1.embedding S.mkQ x.val = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← quotientComplexEquiv_mkQ M S w x.val]
  exact (M.quotientComplexEquiv S w).map_eq_zero_iff

/-- Real fiber rank of `HermitianMetric.quotientRealSub`. -/
lemma HermitianMetric.finrank_quotientRealSub (M : HermitianMetric K V) [FiniteDimensional K V]
    (S : Submodule K V) (w : {w : InfinitePlace K // w.IsReal}) :
    finrank ℝ (M.quotientRealSub S w) = finrank K S := by
  have h1 := finrank_quotient_add_finrank (M.quotientRealSub S w)
  have _ := finrank_quotient_add_finrank S
  rw [← (M.quotientRealEquiv S w).finrank_eq, finrank_placeFiber,
    (ArchRealFiber.linearEquiv M w).finrank_eq, finrank_placeFiber] at h1; omega

/-- Complex fiber rank of `HermitianMetric.quotientComplexSub`. -/
lemma HermitianMetric.finrank_quotientComplexSub (M : HermitianMetric K V) [FiniteDimensional K V]
    (S : Submodule K V) (w : {w : InfinitePlace K // w.IsComplex}) :
    finrank ℂ (M.quotientComplexSub S w) = finrank K S := by
  have h1 := finrank_quotient_add_finrank (M.quotientComplexSub S w)
  have _ := finrank_quotient_add_finrank S
  rw [← (M.quotientComplexEquiv S w).finrank_eq, finrank_placeFiber,
    (ArchComplexFiber.linearEquiv M w).finrank_eq, finrank_placeFiber] at h1; omega

private lemma inv_sq_mul_quotient_inner_le {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (S₁ : Submodule 𝕜 H₁) (S₂ : Submodule 𝕜 H₂) [CompleteSpace S₂]
    {C : ℝ} (hC : 0 < C) (v : S₁ᗮ) (y : H₂) (hy : ‖y‖ ≤ C * ‖(v : H₁)‖) :
    C⁻¹ ^ 2 * RCLike.re (inner 𝕜 (S₂.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₂) y))
        (S₂.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₂) y))) ≤
      RCLike.re (inner 𝕜 v v) := by
  rw [← norm_sq_eq_re_inner (𝕜 := 𝕜), ← norm_sq_eq_re_inner (𝕜 := 𝕜), (Submodule.Quotient.eq S₂).mpr
      (by simp : y - (y - S₂.starProjection y) ∈ S₂),
    S₂.quotientEquivOrthogonal_mk _ (S₂.sub_starProjection_mem_orthogonal y)]
  have h1 : ‖y - S₂.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← S₂.starProjection_orthogonal_val, Submodule.norm_sq_eq_add_norm_sq_starProjection y S₂]
    linarith [sq_nonneg ‖S₂.starProjection y‖]
  calc C⁻¹ ^ 2 * ‖y - S₂.starProjection y‖ ^ 2 ≤ C⁻¹ ^ 2 * (C ^ 2 * ‖(v : H₁)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans (by nlinarith [norm_nonneg y, norm_nonneg (v : H₁)]))
          (sq_nonneg _)
    _ = ‖(v : H₁)‖ ^ 2 := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC.ne', one_pow, one_mul]

private lemma inner_quotientEquivOrthogonal_mk {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (S : Submodule 𝕜 H) [CompleteSpace S] (u : H) (q : H ⧸ S) :
    inner 𝕜 u (S.quotientEquivOrthogonal q : H) = inner 𝕜
      (S.quotientEquivOrthogonal (Submodule.Quotient.mk u)) (S.quotientEquivOrthogonal q) := by
  rw [(Submodule.Quotient.eq S).mpr (by simp : u - (u - S.starProjection u) ∈ S),
    S.quotientEquivOrthogonal_mk _ (S.sub_starProjection_mem_orthogonal u), Submodule.coe_inner,
    inner_sub_left, (Submodule.mem_orthogonal S _).mp (S.quotientEquivOrthogonal q).2 _
      (S.starProjection_apply_mem u), sub_zero]

private lemma inner_quotientEquivOrthogonal_isometry {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace 𝕜 H₂] (ι : H₁ →ₗᵢ[𝕜] H₂) (S₁ : Submodule 𝕜 H₁) [CompleteSpace S₁]
    (S₂ : Submodule 𝕜 H₂) [CompleteSpace S₂] (hmap : S₁.map ι.toLinearMap = S₂) (x y : H₁) :
    inner 𝕜 (S₂.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₂) (ι x)))
        (S₂.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₂) (ι y))) =
      inner 𝕜 (S₁.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₁) x))
        (S₁.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₁) y)) := by
  have hmk : ∀ u : H₁, S₂.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S₂) (ι u)) =
      ⟨ι (u - S₁.starProjection u), (Submodule.mem_orthogonal S₂ _).mpr fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := hmap ▸ hs; change inner 𝕜 (ι t) (ι _) = 0; rw [ι.inner_map_map]
        exact (Submodule.mem_orthogonal S₁ _).mp
          (S₁.sub_starProjection_mem_orthogonal u) t ht⟩ := by
    intro u
    have hdiff : ι u - ι (u - S₁.starProjection u) ∈ S₂ := by
      rw [← map_sub, sub_sub_cancel, ← hmap]
      exact ⟨S₁.starProjection u, S₁.starProjection_apply_mem u, rfl⟩
    rw [(Submodule.Quotient.eq S₂).mpr hdiff, S₂.quotientEquivOrthogonal_mk]
  rw [hmk x, hmk y, Submodule.coe_inner, ι.inner_map_map,
    (Submodule.Quotient.eq S₁).mpr (by simp : x - (x - S₁.starProjection x) ∈ S₁),
    (Submodule.Quotient.eq S₁).mpr (by simp : y - (y - S₁.starProjection y) ∈ S₁),
    S₁.quotientEquivOrthogonal_mk _ (S₁.sub_starProjection_mem_orthogonal x),
    S₁.quotientEquivOrthogonal_mk _ (S₁.sub_starProjection_mem_orthogonal y)]; rfl

private def quotRealLift (M : HermitianMetric K V) [FiniteDimensional K V] (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) :
    PlaceFiber (w.1.embedding_of_isReal w.2) (V ⧸ S) →ₗ[ℝ] ArchRealFiber M w :=
  have _ : CompleteSpace (M.quotientRealSub S w) := FiniteDimensional.completeSpace ℝ _
  ((M.quotientRealSub S w)ᗮ.subtype.comp (M.quotientRealSub S w).quotientEquivOrthogonal.toLinearMap
    ).comp (M.quotientRealEquiv S w).toLinearMap

private def quotComplexLift (M : HermitianMetric K V) [FiniteDimensional K V] (S : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    PlaceFiber w.1.embedding (V ⧸ S) →ₗ[ℂ] ArchComplexFiber M w :=
  have _ : CompleteSpace (M.quotientComplexSub S w) := FiniteDimensional.completeSpace ℂ _
  ((M.quotientComplexSub S w)ᗮ.subtype.comp
    (M.quotientComplexSub S w).quotientEquivOrthogonal.toLinearMap).comp
      (M.quotientComplexEquiv S w).toLinearMap

private def quotientArchIsometry (M : HermitianMetric K V) [FiniteDimensional K V]
    (S : Submodule K V) : ambientArchSpace (M.quotient S) →ₗᵢ[ℝ] ambientArchSpace M where
  toFun z := ⟨fun w ↦ quotRealLift M S w (z.realPart w).val,
    fun w ↦ WeightedComplexFiber.of (quotComplexLift M S w (z.complexPart w).val).val⟩
  map_add' _ _ := ambientArchSpace.ext (funext fun w ↦ map_add (quotRealLift M S w) _ _)
    (funext fun w ↦ WeightedComplexFiber.ext (congrArg ArchComplexFiber.val
      (map_add (quotComplexLift M S w) _ _)))
  map_smul' r _ := ambientArchSpace.ext (funext fun w ↦ map_smul (quotRealLift M S w) r _)
    (funext fun w ↦ WeightedComplexFiber.ext (congrArg ArchComplexFiber.val
      (map_smul (quotComplexLift M S w) (r : ℂ) _)))
  norm_map' z := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    refine congrArg₂ (· + ·) (sum_congr rfl fun w _ ↦ ?_) (sum_congr rfl fun w _ ↦ ?_)
    · let Sw := M.quotientRealSub S w; have _ := FiniteDimensional.completeSpace ℝ Sw
      let zw := Sw.quotientEquivOrthogonal (M.quotientRealEquiv S w (z.realPart w).val)
      have h1 : ‖quotRealLift M S w (z.realPart w).val‖ ^ 2 = inner ℝ zw zw := by
        change ‖(zw : ArchRealFiber M w)‖ ^ 2 = _
        rw [Submodule.norm_coe]; exact (real_inner_self_eq_norm_sq _).symm
      have h2 : ‖z.realPart w‖ ^ 2 =
          ((M.quotient S).realCore w).inner (z.realPart w).val (z.realPart w).val := by
        rw [← real_inner_self_eq_norm_sq]; exact ArchRealFiber.inner_of_eq _ _ _ _
      exact h1.trans ((quotient_realCore_inner M S w _ _).symm.trans h2.symm)
    · let Sc := M.quotientComplexSub S w; have _ := FiniteDimensional.completeSpace ℂ Sc
      let zw := Sc.quotientEquivOrthogonal (M.quotientComplexEquiv S w (z.complexPart w).val)
      have h1 : ‖WeightedComplexFiber.of (M := M) (w := w)
          (quotComplexLift M S w (z.complexPart w).val).val‖ ^ 2 =
          2 * RCLike.re (inner ℂ zw zw) := by
        rw [WeightedComplexFiber.norm_of_sq_eq]; change 2 * ‖(zw : ArchComplexFiber M w)‖ ^ 2 = _
        rw [Submodule.norm_coe, norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h2 : ‖z.complexPart w‖ ^ 2 = 2 * RCLike.re (((M.quotient S).complexCore w).inner
          (z.complexPart w).val (z.complexPart w).val) := by
        rw [show z.complexPart w = WeightedComplexFiber.of (z.complexPart w).val from rfl,
          WeightedComplexFiber.norm_of_sq_eq, norm_sq_eq_re_inner (𝕜 := ℂ),
          ArchComplexFiber.inner_of_eq]
      exact h1.trans ((congrArg (fun c ↦ 2 * RCLike.re c)
        (quotient_complexCore_inner M S w _ _).symm).trans h2.symm)

private def castArchIsometry {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂) :
    ambientArchSpace M₁ ≃ₗᵢ[ℝ] ambientArchSpace M₂ :=
  { LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) h with norm_map' := fun _ ↦ by subst h; rfl }

private lemma castArchIsometry_eq_cast {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) : castArchIsometry h z = cast (congrArg ambientArchSpace h) z := by
  subst h; rfl

private lemma norm_subspace_realFiber [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) (U : Submodule K V) (w : {w : InfinitePlace K // w.IsReal})
    (x : ArchRealFiber (E.subspace U).metric w) :
    ‖ArchRealFiber.of (M := E.metric) (w := w) (placeFiberMap _ U.subtype x.val)‖ = ‖x‖ := by
  rcases x with ⟨xv⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
    norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real, ArchRealFiber.inner_of_eq,
    ArchRealFiber.inner_of_eq, E.subspace_metric U, subspace_realCore_inner]

private lemma norm_subspace_complexFiber [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) (U : Submodule K V) (w : {w : InfinitePlace K // w.IsComplex})
    (x : ArchComplexFiber (E.subspace U).metric w) :
    ‖ArchComplexFiber.of (M := E.metric) (w := w) (placeFiberMap _ U.subtype x.val)‖ = ‖x‖ := by
  rcases x with ⟨xv⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
    E.subspace_metric U, subspace_complexCore_inner]
end MetricHelpers
section MorphismHeightAndBost
variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
omit [NumberField K] in
private lemma mem_smul_subspace_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (Λ : Submodule (𝓞 K) W)
    (M : Submodule K W) (y : M) :
    (y : W) ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • Λ ↔
      y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
        Λ.comap (M.subtype.restrictScalars (𝓞 K)) := by
  let J : FractionalIdeal (𝓞 K)⁰ K := I; let Ji : FractionalIdeal (𝓞 K)⁰ K := (I⁻¹ : _)
  refine ⟨fun hy ↦ ?_, fun hy ↦ Submodule.smul_induction_on hy
    (fun _ ha _ hz ↦ Submodule.smul_mem_smul ha hz) (fun _ _ ↦ Submodule.add_mem _)⟩
  have h1 : (1 : K) ∈ J.coeToSubmodule * Ji.coeToSubmodule := by
    rw [← FractionalIdeal.coeSubmoduleHom_apply, ← FractionalIdeal.coeSubmoduleHom_apply, ← map_mul,
      show J * Ji = 1 by rw [← Units.val_mul, mul_inv_cancel]; rfl,
      FractionalIdeal.coeSubmoduleHom_apply]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  have hinv : ∀ b ∈ Ji.coeToSubmodule, b • (y : W) ∈ Λ := fun b hb ↦
    Submodule.smul_induction_on hy (fun a ha z hz ↦ by
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp (by
        rw [show (1 : FractionalIdeal (𝓞 K)⁰ K) = Ji * J by
          rw [← Units.val_mul, inv_mul_cancel]; rfl]
        exact FractionalIdeal.mul_mem_mul hb ha)
      rw [smul_smul, ← hc, algebraMap_smul]; exact Λ.smul_mem c hz)
      fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact Λ.add_mem h₁ h₂
  suffices (1 : K) • y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
      Λ.comap (M.subtype.restrictScalars (𝓞 K)) by simpa only [one_smul] using this
  exact Submodule.mul_induction_on h1
    (fun _ ha _ hb ↦ by rw [mul_smul]; exact Submodule.smul_mem_smul ha (hinv _ hb))
    fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact Submodule.add_mem _ h₁ h₂

private lemma smul_mkQ_mem (F : HermitianLattice K W) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (S : Submodule K W) {x : W}
    (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    S.mkQ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (F.quotient S).lattice :=
  Submodule.smul_induction_on hx (fun _ ha z hz ↦ by
    rw [map_smul]; exact Submodule.smul_mem_smul ha ((F.mem_quotient_lattice S _).mpr ⟨z, hz, rfl⟩))
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

private lemma smulFractionalIdeal_subspace_eq (E : HermitianLattice K V)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (U : Submodule K V) :
    (E.smulFractionalIdeal I).subspace U = (E.subspace U).smulFractionalIdeal I := by
  ext1
  · ext u; rw [HermitianLattice.mem_subspace_lattice, HermitianLattice.smulFractionalIdeal_lattice,
      HermitianLattice.smulFractionalIdeal_lattice, HermitianLattice.subspace_lattice]
    exact mem_smul_subspace_iff I E.lattice U u
  · simp only [HermitianLattice.subspace_metric, HermitianLattice.smulFractionalIdeal_metric]

namespace HermitianLattice
variable (E : HermitianLattice K V) (F : HermitianLattice K W) (φ : V →ₗ[K] W)

/-- Continuous base-changed real archimedean fiber map attached to `φ : V →ₗ[K] W`. -/
def realFiberCLM (w : {w : InfinitePlace K // w.IsReal}) :
    ArchRealFiber E.metric w →L[ℝ] ArchRealFiber F.metric w :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ArchRealFiber.of (placeFiberMap (w.1.embedding_of_isReal w.2) φ x.val)
      map_add' := fun x y ↦ ArchRealFiber.ext (map_add _ x.val y.val)
      map_smul' := fun r x ↦ ArchRealFiber.ext (map_smul _ r x.val) }

/-- Pointwise evaluation of `realFiberCLM`. -/
lemma realFiberCLM_apply (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber E.metric w) :
    realFiberCLM E F φ w x =
      ArchRealFiber.of (placeFiberMap (w.1.embedding_of_isReal w.2) φ x.val) := by rfl

/-- Continuous base-changed complex archimedean fiber map attached to `φ : V →ₗ[K] W`. -/
def complexFiberCLM (w : {w : InfinitePlace K // w.IsComplex}) :
    ArchComplexFiber E.metric w →L[ℂ] ArchComplexFiber F.metric w :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ArchComplexFiber.of (placeFiberMap w.1.embedding φ x.val)
      map_add' := fun x y ↦ ArchComplexFiber.ext (map_add _ x.val y.val)
      map_smul' := fun c x ↦ ArchComplexFiber.ext (map_smul _ c x.val) }

/-- Pointwise evaluation of `complexFiberCLM`. -/
lemma complexFiberCLM_apply (w : {w : InfinitePlace K // w.IsComplex})
    (x : ArchComplexFiber E.metric w) :
    complexFiberCLM E F φ w x = ArchComplexFiber.of (placeFiberMap w.1.embedding φ x.val) := by rfl

/-- Archimedean operator norm $\lVert \varphi_w \rVert_{\mathrm{op}}$ at `w : InfinitePlace K`. -/
def opNormAt (w : InfinitePlace K) : ℝ := by
  classical exact if hw : w.IsReal then ‖realFiberCLM E F φ ⟨w, hw⟩‖
    else ‖complexFiberCLM E F φ ⟨w, not_isReal_iff_isComplex.mp hw⟩‖

/-- Evaluation of `opNormAt` at a real infinite place. -/
lemma opNormAt_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    opNormAt E F φ w = ‖realFiberCLM E F φ ⟨w, hw⟩‖ := by classical simp [opNormAt, hw]

/-- Evaluation of `opNormAt` at a complex infinite place. -/
lemma opNormAt_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    opNormAt E F φ w = ‖complexFiberCLM E F φ ⟨w, hw⟩‖ := by
  classical simp [opNormAt, not_isReal_iff_isComplex.mpr hw]

/-- Nonnegativity of `opNormAt`. -/
lemma opNormAt_nonneg (w : InfinitePlace K) : 0 ≤ opNormAt E F φ w := by
  by_cases hw : w.IsReal
  · rw [opNormAt_of_isReal E F φ hw]; exact norm_nonneg _
  · rw [opNormAt_of_isComplex E F φ (not_isReal_iff_isComplex.mp hw)]; exact norm_nonneg _

/-- Operator-norm upper bound criterion at an infinite place. -/
lemma opNormAt_le_of_bound {c : InfinitePlace K → ℝ} (hc : ∀ w, 0 ≤ c w)
    (hr : ∀ w x, ‖realFiberCLM E F φ w x‖ ≤ c w.1 * ‖x‖)
    (hcx : ∀ w x, ‖complexFiberCLM E F φ w x‖ ≤ c w.1 * ‖x‖) (w : InfinitePlace K) :
    opNormAt E F φ w ≤ c w := by
  by_cases hw : w.IsReal
  · rw [opNormAt_of_isReal _ _ _ hw]
    exact ContinuousLinearMap.opNorm_le_bound _ (hc w) (hr ⟨w, hw⟩)
  · rw [opNormAt_of_isComplex _ _ _ (not_isReal_iff_isComplex.mp hw)]
    exact ContinuousLinearMap.opNorm_le_bound _ (hc w) (hcx ⟨w, not_isReal_iff_isComplex.mp hw⟩)

/-- Placewise norm inequality `F.placeNorm w (φ v) ≤ opNormAt E F φ w * E.placeNorm w v`. -/
theorem placeNorm_map_le_opNormAt (w : InfinitePlace K) (v : V) :
    F.placeNorm w (φ v) ≤ opNormAt E F φ w * E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [F.placeNorm_of_isReal hw, E.placeNorm_of_isReal hw, opNormAt_of_isReal E F φ hw]
    simpa [realFiberCLM, placeFiberMap_tmul] using
      (realFiberCLM E F φ ⟨w, hw⟩).le_opNorm (ArchRealFiber.of ((1 : _) ⊗ₜ[K] v))
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [F.placeNorm_of_isComplex hc, E.placeNorm_of_isComplex hc, opNormAt_of_isComplex E F φ hc]
    simpa [complexFiberCLM, placeFiberMap_tmul] using
      (complexFiberCLM E F φ ⟨w, hc⟩).le_opNorm (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v))

/-- Every nonzero `K`-linear map has strictly positive operator norm at every infinite place. -/
theorem opNormAt_pos_of_ne_zero {φ : V →ₗ[K] W} (hφ : φ ≠ 0) (w : InfinitePlace K) :
    0 < opNormAt E F φ w := by
  obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  have hpos := lt_of_le_of_ne (F.placeNorm_nonneg w _)
    (Ne.symm ((F.placeNorm_eq_zero_iff w _).ne.mpr hv))
  have hle := placeNorm_map_le_opNormAt E F φ w v; by_contra hle0
  rw [le_antisymm (not_lt.mp hle0) (opNormAt_nonneg E F φ w), zero_mul] at hle; linarith

/-- Unnormalized Arakelov morphism height
$\sum_{w \mid \infty} n_w \log \lVert \varphi_w \rVert_{\mathrm{op}} - \log d_{\mathrm{fin}}$. -/
def arakelovHeight (d_fin : ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * log (opNormAt E F φ w)) - log d_fin

/-- Definitional equation for `arakelovHeight`. -/
lemma arakelovHeight_def (d_fin : ℝ) : arakelovHeight E F φ d_fin =
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log (opNormAt E F φ w)) - log d_fin := by rfl

/-- Field-normalized Arakelov morphism height $[K:\mathbb{Q}]^{-1} h(\varphi; d_{\mathrm{fin}})$. -/
def htMap (d_fin : ℝ) : ℝ := (1 / (finrank ℚ K : ℝ)) * arakelovHeight E F φ d_fin

/-- Definitional equation for `htMap`. -/
lemma htMap_def (d_fin : ℝ) :
    htMap E F φ d_fin = (1 / (finrank ℚ K : ℝ)) * arakelovHeight E F φ d_fin := by rfl

/-- Exact scaling relation between `arakelovHeight` and `htMap`. -/
lemma arakelovHeight_eq_finrank_mul_htMap (d_fin : ℝ) :
    arakelovHeight E F φ d_fin = (finrank ℚ K : ℝ) * htMap E F φ d_fin := by
  rw [htMap, one_div, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_mul]

/-- Field-normalized subspace degree $\widehat{\deg}_K := [K:\mathbb{Q}]^{-1}\widehat{\deg}$. -/
def normSubspaceDegree (U : Submodule K V) : ℝ := (1 / (finrank ℚ K : ℝ)) * E.subspaceDegree U

/-- Field-normalized slope $\widehat{\mu}_K := [K:\mathbb{Q}]^{-1}\widehat{\mu}$. -/
def normMuHat : ℝ := (1 / (finrank ℚ K : ℝ)) * E.muHat

/-- Definitional equation for `normMuHat`. -/
lemma normMuHat_def : E.normMuHat = (1 / (finrank ℚ K : ℝ)) * E.muHat := by rfl

/-- Field-normalized maximal slope $\widehat{\mu}_{K,\max}$. -/
def normMuMax : ℝ := (1 / (finrank ℚ K : ℝ)) * E.muMax

/-- Definitional equation for `normMuMax`. -/
lemma normMuMax_def : E.normMuMax = (1 / (finrank ℚ K : ℝ)) * E.muMax := by rfl

/-- Field-normalized minimal slope $\widehat{\mu}_{K,\min}$. -/
def normMuMin : ℝ := (1 / (finrank ℚ K : ℝ)) * E.muMin

/-- Definitional equation for `normMuMin`. -/
lemma normMuMin_def : E.normMuMin = (1 / (finrank ℚ K : ℝ)) * E.muMin := by rfl

private lemma subspace_comap_arakelovDeg_eq {U₁ U₂ : Submodule K V} (h : U₁ ≤ U₂) :
    ((E.subspace U₂).subspace (U₁.comap U₂.subtype)).arakelovDeg = (E.subspace U₁).arakelovDeg := by
  let e : U₁ ≃ₗ[K] (U₁.comap U₂.subtype : Submodule K U₂) :=
    { toFun := fun u ↦ ⟨⟨u.1, h u.2⟩, u.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heq : ((E.subspace U₂).subspace (U₁.comap U₂.subtype)).comapEquiv e = E.subspace U₁ := by
    ext1
    · ext u; simp only [comapEquiv_lattice, Submodule.mem_comap, mem_subspace_lattice]; rfl
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
      · rw [comapEquiv_metric, comapLinearEquiv_realCore_inner, subspace_metric, subspace_metric,
          subspace_realCore_inner, subspace_metric, subspace_realCore_inner,
          subspace_realCore_inner, placeFiberEquiv_apply_eq_map, placeFiberEquiv_apply_eq_map,
          placeFiberMap_comp_apply, placeFiberMap_comp_apply, placeFiberMap_comp_apply,
          placeFiberMap_comp_apply]; rfl
      · rw [comapEquiv_metric, comapLinearEquiv_complexCore_inner, subspace_metric, subspace_metric,
          subspace_complexCore_inner, subspace_metric, subspace_complexCore_inner,
          subspace_complexCore_inner, placeFiberEquiv_apply_eq_map, placeFiberEquiv_apply_eq_map,
          placeFiberMap_comp_apply, placeFiberMap_comp_apply, placeFiberMap_comp_apply,
          placeFiberMap_comp_apply]; rfl
  rw [← arakelovDeg_comapEquiv _ e, heq]

/-- **Subspace-of-Quotient Degree Compatibility**: `(F.quotient M).subspaceDegree Q` equals
`quotientArakelovDegree F.subspaceDegree M Q`. -/
theorem subspaceDegree_quotient_eq_quotientArakelovDegree (M : Submodule K W)
    (Q : Submodule K (W ⧸ M)) :
    (F.quotient M).subspaceDegree Q = quotientArakelovDegree F.subspaceDegree M Q := by
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  let U := Q.comap M.mkQ; let MU := M.comap U.subtype; let ψ := M.mkQ.comp U.subtype
  have hker : ker ψ = MU := by ext u; dsimp [ψ, MU]; simp
  have hrange : range ψ = Q := by
    ext q; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hq ↦ by
      obtain ⟨w, rfl⟩ := M.mkQ_surjective q; exact ⟨⟨w, hq⟩, rfl⟩⟩
  let e : (↥U ⧸ MU) ≃ₗ[K] Q :=
    ((Submodule.quotEquivOfEq MU _ hker.symm).trans (quotKerEquivRange ψ)).trans
      (LinearEquiv.ofEq _ _ hrange)
  have hcomp : (Q.subtype.comp e.toLinearMap).comp MU.mkQ = M.mkQ.comp U.subtype := by ext; rfl
  have heq : ((F.quotient M).subspace Q).comapEquiv e = (F.subspace U).quotient MU := by
    ext1
    · ext x; rw [comapEquiv_lattice, Submodule.mem_comap, coe_restrictScalars, LinearEquiv.coe_coe,
        mem_subspace_lattice, mem_quotient_lattice, mem_quotient_lattice]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ ⟨⟨w, show M.mkQ w ∈ Q from hwe ▸ (e x).2⟩,
          (mem_subspace_lattice F U _).mpr hw, e.injective (Subtype.ext hwe)⟩,
        fun ⟨u, hu, hux⟩ ↦ ⟨u.1, (mem_subspace_lattice F U u).mp hu, hux ▸ rfl⟩⟩
    · have hM_MU : finrank K M = finrank K MU := (LinearEquiv.ofBijective
        ({ toFun := fun m : M ↦ ⟨⟨m.1, Submodule.le_comap_mkQ M Q m.2⟩, m.2⟩
           map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : M →ₗ[K] MU)
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : MU ↦ z.1.1) h),
         fun u ↦ ⟨⟨u.1.1, u.2⟩, rfl⟩⟩).finrank_eq
      apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
      · let φ_w := w.1.embedding_of_isReal w.2
        let ι : ArchRealFiber (F.subspace U).metric w →ₗᵢ[ℝ] ArchRealFiber F.metric w :=
          ⟨⟨⟨fun a ↦ ArchRealFiber.of (placeFiberMap φ_w U.subtype a.val),
             fun _ _ ↦ ArchRealFiber.ext (map_add ..)⟩,
            fun _ _ ↦ ArchRealFiber.ext (map_smul ..)⟩, norm_subspace_realFiber F U w⟩
        have hmap : ((F.subspace U).metric.quotientRealSub MU w).map ι.toLinearMap =
            F.metric.quotientRealSub M w := Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨a, ha, rfl⟩
              simp only [SetLike.mem_coe, HermitianMetric.mem_quotientRealSub_iff] at ha ⊢
              change placeFiberMap φ_w M.mkQ (placeFiberMap φ_w U.subtype a.val) = 0
              rw [placeFiberMap_comp_apply, ← hcomp, ← placeFiberMap_comp_apply, ha, map_zero])
          (by rw [(Submodule.equivMapOfInjective _ ι.injective _).symm.finrank_eq,
                HermitianMetric.finrank_quotientRealSub, HermitianMetric.finrank_quotientRealSub,
                hM_MU])
        obtain ⟨x', rfl⟩ := placeFiberMap_surjective φ_w MU.mkQ_surjective x
        obtain ⟨y', rfl⟩ := placeFiberMap_surjective φ_w MU.mkQ_surjective y
        have hlift : ∀ z, F.metric.quotientRealEquiv M w (placeFiberMap φ_w Q.subtype
            (placeFiberEquiv φ_w e (placeFiberMap φ_w MU.mkQ z))) =
            Submodule.Quotient.mk (ι (ArchRealFiber.of z)) := fun z ↦ by
          rw [placeFiberEquiv_apply_eq_map, placeFiberMap_comp_apply, placeFiberMap_comp_apply,
            hcomp, ← placeFiberMap_comp_apply, quotientRealEquiv_mkQ]; rfl
        rw [comapEquiv_metric, comapLinearEquiv_realCore_inner, subspace_metric,
          subspace_realCore_inner, quotient_metric, quotient_metric, quotient_realCore_inner,
          quotient_realCore_inner, hlift x', hlift y', quotientRealEquiv_mkQ, quotientRealEquiv_mkQ]
        exact inner_quotientEquivOrthogonal_isometry ι _ _ hmap _ _
      · let φ_w := w.1.embedding
        let ι : ArchComplexFiber (F.subspace U).metric w →ₗᵢ[ℂ] ArchComplexFiber F.metric w :=
          ⟨⟨⟨fun a ↦ ArchComplexFiber.of (placeFiberMap φ_w U.subtype a.val),
             fun _ _ ↦ ArchComplexFiber.ext (map_add ..)⟩,
            fun _ _ ↦ ArchComplexFiber.ext (map_smul ..)⟩, norm_subspace_complexFiber F U w⟩
        have hmap : ((F.subspace U).metric.quotientComplexSub MU w).map ι.toLinearMap =
            F.metric.quotientComplexSub M w := Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨a, ha, rfl⟩
              simp only [SetLike.mem_coe, HermitianMetric.mem_quotientComplexSub_iff] at ha ⊢
              change placeFiberMap φ_w M.mkQ (placeFiberMap φ_w U.subtype a.val) = 0
              rw [placeFiberMap_comp_apply, ← hcomp, ← placeFiberMap_comp_apply, ha, map_zero])
          (by rw [(Submodule.equivMapOfInjective _ ι.injective _).symm.finrank_eq,
                HermitianMetric.finrank_quotientComplexSub,
                HermitianMetric.finrank_quotientComplexSub, hM_MU])
        obtain ⟨x', rfl⟩ := placeFiberMap_surjective φ_w MU.mkQ_surjective x
        obtain ⟨y', rfl⟩ := placeFiberMap_surjective φ_w MU.mkQ_surjective y
        have hlift : ∀ z, F.metric.quotientComplexEquiv M w (placeFiberMap φ_w Q.subtype
            (placeFiberEquiv φ_w e (placeFiberMap φ_w MU.mkQ z))) =
            Submodule.Quotient.mk (ι (ArchComplexFiber.of z)) := fun z ↦ by
          rw [placeFiberEquiv_apply_eq_map, placeFiberMap_comp_apply, placeFiberMap_comp_apply,
            hcomp, ← placeFiberMap_comp_apply, quotientComplexEquiv_mkQ]; rfl
        rw [comapEquiv_metric, comapLinearEquiv_complexCore_inner, subspace_metric,
          subspace_complexCore_inner, quotient_metric, quotient_metric, quotient_complexCore_inner,
          quotient_complexCore_inner, hlift x', hlift y', quotientComplexEquiv_mkQ,
          quotientComplexEquiv_mkQ]
        exact inner_quotientEquivOrthogonal_isometry ι _ _ hmap _ _
  have hdeg := congrArg HermitianLattice.arakelovDeg heq; rw [arakelovDeg_comapEquiv] at hdeg
  have hadd := (F.subspace U).arakelovDeg_add MU
  rw [subspace_comap_arakelovDeg_eq F (Submodule.le_comap_mkQ M Q)] at hadd
  rw [subspaceDegree_def, quotientArakelovDegree_def, subspaceDegree_def, subspaceDegree_def,
    hdeg]; linarith

/-- **Single-Morphism Bost Quotient-Degree Inequality** (unnormalized `HermitianLattice` form). -/
theorem bost_subspaceDegree_quotient_le (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (U : Submodule K V) (S : Submodule K W) :
    E.subspaceDegree U - E.subspaceDegree (U ⊓ ker (S.mkQ.comp φ)) -
        (finrank K ((U.map φ).map S.mkQ) : ℝ) *
          arakelovHeight E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      (F.quotient S).subspaceDegree ((U.map φ).map S.mkQ) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  let M : Submodule K (W ⧸ S) := (U.map φ).map S.mkQ
  by_cases hM_bot : M = ⊥
  · have hker : U ⊓ ker (S.mkQ.comp φ) = U := le_antisymm inf_le_left fun u hu ↦
      ⟨hu, show S.mkQ (φ u) = 0 from (Submodule.mem_bot K).mp
        (hM_bot ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hu))⟩
    change E.subspaceDegree U - E.subspaceDegree (U ⊓ ker (S.mkQ.comp φ)) -
      (finrank K M : ℝ) * _ ≤ (F.quotient S).subspaceDegree M
    rw [hker, sub_self, hM_bot, finrank_bot, Nat.cast_zero, zero_mul, sub_zero, subspaceDegree_bot]
  · have hC_pos : ∀ w, 0 < opNormAt E F φ w :=
      fun w ↦ opNormAt_pos_of_ne_zero E F (fun h0 ↦ hM_bot (by simp [M, h0])) w
    let ψ := (S.mkQ.comp φ).comp U.subtype; let KU := ker ψ
    have hKU_eq : KU = (U ⊓ ker (S.mkQ.comp φ)).comap U.subtype := by ext u; simp [KU, ψ]
    have hrange_eq : range ψ = M := by
      ext q; exact ⟨fun ⟨u, hu⟩ ↦ ⟨φ u.1, ⟨u.1, u.2, rfl⟩, hu⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, hq⟩ ↦ ⟨⟨u, hu⟩, hq⟩⟩
    let e : (↥U ⧸ KU) ≃ₗ[K] M := (quotKerEquivRange ψ).trans (LinearEquiv.ofEq _ _ hrange_eq)
    have hcomp : (M.subtype.comp e.toLinearMap).comp KU.mkQ = (S.mkQ.comp φ).comp U.subtype := rfl
    let Lsrc := (E.subspace U).quotient KU; let Ltgt0 := ((F.quotient S).subspace M).comapEquiv e
    let Ltgt := (Ltgt0.smulFractionalIdeal I).scaleMetric (fun w ↦ (opNormAt E F φ w)⁻¹)
      (fun w ↦ inv_pos.mpr (hC_pos w))
    have hlat : Lsrc.lattice ≤ Ltgt.lattice := fun q hq ↦ by
      obtain ⟨u, hu, rfl⟩ := (mem_quotient_lattice _ _ _).mp hq
      rw [mem_subspace_lattice] at hu; rw [scaleMetric_lattice, smulFractionalIdeal_lattice]
      have heu : e (KU.mkQ u) ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
          ((F.quotient S).subspace M).lattice := by
        rw [subspace_lattice]
        exact (mem_smul_subspace_iff I (F.quotient S).lattice M _).mp
          (smul_mkQ_mem F I S (hint u.1 hu))
      simpa only [e.symm_apply_apply] using Submodule.smul_induction_on
        (p := fun y ↦ e.symm y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • Ltgt0.lattice)
        heu (fun a ha z hz ↦ by
          rw [map_smul]; refine Submodule.smul_mem_smul ha ?_
          rw [comapEquiv_lattice, Submodule.mem_comap, coe_restrictScalars, LinearEquiv.coe_coe,
            e.apply_symm_apply]; exact hz)
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    have hr_core : ∀ (w : {w : InfinitePlace K // w.IsReal})
        (z : PlaceFiber (w.1.embedding_of_isReal w.2) (↥U ⧸ KU)),
        (Ltgt.metric.realCore w).inner z z ≤ (Lsrc.metric.realCore w).inner z z := fun w z ↦ by
      let φ_w := w.1.embedding_of_isReal w.2; let MU := (E.subspace U).metric
      let SrU := MU.quotientRealSub KU w; let SrS := F.metric.quotientRealSub S w
      have _ := FiniteDimensional.completeSpace ℝ SrU
      have _ := FiniteDimensional.completeSpace ℝ SrS
      let v0 := SrU.quotientEquivOrthogonal (MU.quotientRealEquiv KU w z)
      have hx0 : placeFiberMap φ_w KU.mkQ v0.1.val = z := (MU.quotientRealEquiv KU w).injective
        ((quotientRealEquiv_mkQ MU KU w _).trans (by rw [← SrU.quotientEquivOrthogonal_symm_eq_mk
          v0.1 v0.2, LinearIsometryEquiv.symm_apply_apply]))
      let xE : ArchRealFiber E.metric w := ArchRealFiber.of (placeFiberMap φ_w U.subtype v0.1.val)
      have hqF : F.metric.quotientRealEquiv S w (placeFiberMap φ_w M.subtype
          (placeFiberEquiv φ_w e z)) = Submodule.Quotient.mk (p := SrS) (realFiberCLM E F φ w xE) :=
        by rw [← hx0, placeFiberEquiv_apply_eq_map, placeFiberMap_comp_apply,
          placeFiberMap_comp_apply, hcomp, ← placeFiberMap_comp_apply, ← placeFiberMap_comp_apply,
          quotientRealEquiv_mkQ]; rfl
      rw [scaleMetric_metric, scale_realCore_inner, smulFractionalIdeal_metric, comapEquiv_metric,
        comapLinearEquiv_realCore_inner, subspace_metric, subspace_realCore_inner, quotient_metric,
        quotient_metric, quotient_realCore_inner, quotient_realCore_inner, hqF]
      simpa only [RCLike.re_to_real] using inv_sq_mul_quotient_inner_le SrU SrS (hC_pos w.1) v0 _
        (by rw [← norm_subspace_realFiber E U w v0.1, opNormAt_of_isReal E F φ w.2]
            exact (realFiberCLM E F φ w).le_opNorm xE)
    have hc_core : ∀ (w : {w : InfinitePlace K // w.IsComplex})
        (z : PlaceFiber w.1.embedding (↥U ⧸ KU)),
        RCLike.re ((Ltgt.metric.complexCore w).inner z z) ≤
          RCLike.re ((Lsrc.metric.complexCore w).inner z z) := fun w z ↦ by
      let φ_w := w.1.embedding; let MU := (E.subspace U).metric
      let ScU := MU.quotientComplexSub KU w; let ScS := F.metric.quotientComplexSub S w
      have _ := FiniteDimensional.completeSpace ℂ ScU
      have _ := FiniteDimensional.completeSpace ℂ ScS
      let v0 := ScU.quotientEquivOrthogonal (MU.quotientComplexEquiv KU w z)
      have hx0 : placeFiberMap φ_w KU.mkQ v0.1.val = z := (MU.quotientComplexEquiv KU w).injective
        ((quotientComplexEquiv_mkQ MU KU w _).trans (by rw [← ScU.quotientEquivOrthogonal_symm_eq_mk
          v0.1 v0.2, LinearIsometryEquiv.symm_apply_apply]))
      let xE : ArchComplexFiber E.metric w :=
        ArchComplexFiber.of (placeFiberMap φ_w U.subtype v0.1.val)
      have hqF : F.metric.quotientComplexEquiv S w (placeFiberMap φ_w M.subtype
          (placeFiberEquiv φ_w e z)) =
          Submodule.Quotient.mk (p := ScS) (complexFiberCLM E F φ w xE) := by
        rw [← hx0, placeFiberEquiv_apply_eq_map, placeFiberMap_comp_apply, placeFiberMap_comp_apply,
          hcomp, ← placeFiberMap_comp_apply, ← placeFiberMap_comp_apply, quotientComplexEquiv_mkQ]
        rfl
      rw [scaleMetric_metric, scale_complexCore_inner, smulFractionalIdeal_metric,
        comapEquiv_metric, comapLinearEquiv_complexCore_inner, subspace_metric,
        subspace_complexCore_inner, quotient_metric, quotient_metric, quotient_complexCore_inner,
        quotient_complexCore_inner, hqF, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
      simpa only [RCLike.re_eq_complex_re] using inv_sq_mul_quotient_inner_le ScU ScS (hC_pos w.1)
        v0 _ (by rw [← norm_subspace_complexFiber E U w v0.1, opNormAt_of_isComplex E F φ w.2]
                 exact (complexFiberCLM E F φ w).le_opNorm xE)
    have hdeg_le : Lsrc.arakelovDeg ≤ Ltgt.arakelovDeg := by
      rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, rank_def, rank_def]
      linarith [log_le_log Ltgt.covolume_pos (covolume_le_of_core_le hlat hr_core hc_core)]
    have hLsrc_deg : Lsrc.arakelovDeg = E.subspaceDegree U -
        E.subspaceDegree (U ⊓ ker (S.mkQ.comp φ)) := by
      have hadd := (E.subspace U).arakelovDeg_add KU
      rw [hKU_eq, subspace_comap_arakelovDeg_eq E inf_le_left, ← hKU_eq] at hadd
      rw [subspaceDegree_def, subspaceDegree_def]; dsimp only [Lsrc]; linarith
    have hLtgt_deg : Ltgt.arakelovDeg = (F.quotient S).subspaceDegree M + (finrank K M : ℝ) *
        arakelovHeight E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
      dsimp only [Ltgt]; rw [arakelovDeg_scaleMetric, arakelovDeg_smulFractionalIdeal,
        show (Ltgt0.smulFractionalIdeal I).rank = Ltgt0.rank by rw [rank_def, rank_def],
        show Ltgt0.rank = finrank K M by rw [rank_def, e.finrank_eq], arakelovDeg_comapEquiv,
        ← subspaceDegree_def, arakelovHeight]; simp_rw [log_inv, mul_neg, sum_neg_distrib]; ring
    linarith

/-- **Field-Normalized Single-Morphism Bost Quotient-Degree Inequality**. -/
theorem bost_normSubspaceDegree_quotient_le (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (U : Submodule K V) (S : Submodule K W) :
    E.normSubspaceDegree U - E.normSubspaceDegree (U ⊓ ker (S.mkQ.comp φ)) -
        (finrank K ((U.map φ).map S.mkQ) : ℝ) *
          htMap E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      (F.quotient S).normSubspaceDegree ((U.map φ).map S.mkQ) := by
  have hmul := mul_le_mul_of_nonneg_left (bost_subspaceDegree_quotient_le E F φ I hint U S)
    (inv_nonneg.mpr (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))).le)
  simp only [normSubspaceDegree, htMap, one_div] at hmul ⊢; linarith

private lemma arakelovHeight_le_of_fiber {V' W' : Type*} [AddCommGroup V'] [Module K V']
    [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] [AddCommGroup W'] [Module K W']
    [Module (𝓞 K) W'] [IsScalarTower (𝓞 K) K W'] {E' : HermitianLattice K V'}
    {F' : HermitianLattice K W'} {φ' : V' →ₗ[K] W'} (h' : φ' ≠ 0) (d : ℝ)
    (hr : ∀ u x, ‖realFiberCLM E' F' φ' u x‖ ≤ opNormAt E F φ u.1 * ‖x‖)
    (hcx : ∀ u x, ‖complexFiberCLM E' F' φ' u x‖ ≤ opNormAt E F φ u.1 * ‖x‖) :
    arakelovHeight E' F' φ' d ≤ arakelovHeight E F φ d :=
  sub_le_sub_right (sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (log_le_log
    (opNormAt_pos_of_ne_zero _ _ h' w)
    (opNormAt_le_of_bound _ _ _ (opNormAt_nonneg E F φ) hr hcx w)) (Nat.cast_nonneg _)) _

/-- **Bost Minimal-Slope Image Inequality**. -/
theorem muMin_sub_arakelovHeight_le_muMin_range {φ : V →ₗ[K] W} (hφ : φ ≠ 0)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    E.muMin - arakelovHeight E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      (F.subspace (range φ)).muMin := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  have hrange_ne : range φ ≠ ⊥ :=
    fun hbot ↦ hφ (LinearMap.ext fun v ↦ (Submodule.mem_bot K).mp (hbot ▸ mem_range_self φ v))
  obtain ⟨S, hS_lt, hS_eq⟩ := (F.subspace (range φ)).exists_quotient_muHat_eq_muMin
    (by rw [rank_def]; exact one_le_finrank_iff.mpr hrange_ne)
  have hbost := bost_subspaceDegree_quotient_le E (F.subspace (range φ)) φ.rangeRestrict I
    (fun v hv ↦ by
      rw [subspace_lattice]; exact (mem_smul_subspace_iff I F.lattice _ _).mp (hint v hv)) ⊤ S
  have hrr_ne : φ.rangeRestrict ≠ 0 :=
    fun h0 ↦ hφ (LinearMap.ext fun v ↦ congrArg Subtype.val (LinearMap.congr_fun h0 v))
  have hht_le := arakelovHeight_le_of_fiber E F φ hrr_ne
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    (fun u x ↦ by
      rw [← norm_subspace_realFiber F _ u _, opNormAt_of_isReal E F φ u.2,
        show ArchRealFiber.of (M := F.metric) (w := u) (placeFiberMap _ _ _) =
          realFiberCLM E F φ u x from ArchRealFiber.ext (placeFiberMap_comp_apply ..)]
      exact (realFiberCLM E F φ u).le_opNorm x)
    (fun u x ↦ by
      rw [← norm_subspace_complexFiber F _ u _, opNormAt_of_isComplex E F φ u.2,
        show ArchComplexFiber.of (M := F.metric) (w := u) (placeFiberMap _ _ _) =
          complexFiberCLM E F φ u x from ArchComplexFiber.ext (placeFiberMap_comp_apply ..)]
      exact (complexFiberCLM E F φ u).le_opNorm x)
  rw [show ((⊤ : Submodule K V).map φ.rangeRestrict).map S.mkQ = ⊤ by
      rw [Submodule.map_top, range_rangeRestrict, Submodule.map_top, Submodule.range_mkQ],
    top_inf_eq, subspaceDegree_top, subspaceDegree_top, finrank_top,
    ← ((F.subspace (range φ)).quotient S).rank_def, subspaceDegree_def] at hbost
  let Kker := ker (S.mkQ.comp φ.rangeRestrict)
  have _ : Nontrivial (↥(range φ) ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS_lt.ne
  have hrk_pos : 0 < ((F.subspace (range φ)).quotient S).rank := by rw [rank_def]; exact finrank_pos
  have hrk_eq : (E.quotient Kker).rank = ((F.subspace (range φ)).quotient S).rank := by
    rw [rank_def, rank_def, ((S.mkQ.comp φ.rangeRestrict).quotKerEquivOfSurjective
      (S.mkQ_surjective.comp fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩)).finrank_eq]
  have hKker_lt : Kker < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have := finrank_quotient_add_finrank (⊤ : Submodule K V); rw [finrank_top] at this
    have : (E.quotient Kker).rank = 0 := by rw [rank_def, htop]; omega
    omega
  have hadd := E.arakelovDeg_add Kker
  have hrkR : (0 : ℝ) < (((F.subspace (range φ)).quotient S).rank : ℝ) := Nat.cast_pos.mpr hrk_pos
  have hq_le : (E.quotient Kker).muHat - arakelovHeight E F φ (FractionalIdeal.absNorm
      (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ ((F.subspace (range φ)).quotient S).muHat := by
    rw [muHat_def, muHat_def, hrk_eq, sub_le_iff_le_add, div_le_iff₀ hrkR, add_mul,
      div_mul_cancel₀ _ hrkR.ne']; nlinarith
  linarith [E.muMin_le_quotient_muHat hKker_lt, hS_eq]

/-- **Bost Extremal Slope Inequality**: $\widehat{\mu}_{\min}(\overline{E}) - h(\varphi) \le
\widehat{\mu}_{\min}(\varphi(\overline{E})) \le \widehat{\mu}_{\max}(\overline{F})$ (and normalized
form with `htMap`). -/
theorem muMin_sub_arakelovHeight_le_muMax {φ : V →ₗ[K] W} (hφ : φ ≠ 0)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    (E.muMin - arakelovHeight E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
        (F.subspace (range φ)).muMin ∧ (F.subspace (range φ)).muMin ≤ F.muMax) ∧
      (E.normMuMin - htMap E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
        (F.subspace (range φ)).normMuMin ∧ (F.subspace (range φ)).normMuMin ≤ F.normMuMax) := by
  have hbase : E.muMin - arakelovHeight E F φ (FractionalIdeal.absNorm
      (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ (F.subspace (range φ)).muMin ∧
      (F.subspace (range φ)).muMin ≤ F.muMax :=
    ⟨muMin_sub_arakelovHeight_le_muMin_range E F hφ I hint,
      (F.subspace (range φ)).muMin_le_muHat.trans (F.subspace_muHat_le_muMax fun hbot ↦
        hφ (LinearMap.ext fun v ↦ (Submodule.mem_bot K).mp (hbot ▸ mem_range_self φ v)))⟩
  have hd : 0 ≤ (1 / (finrank ℚ K : ℝ)) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  refine ⟨hbase, ?_, mul_le_mul_of_nonneg_left hbase.2 hd⟩
  have := mul_le_mul_of_nonneg_left hbase.1 hd; simp only [normMuMin, htMap] at *; linarith

/-- **Injective Bost Maximal-Slope Inequality**: for injective `φ`,
$\widehat{\mu}_{\max}(\overline{E}) \le \widehat{\mu}_{\max}(\overline{F}) + h(\varphi)$
(both unnormalized and normalized with `htMap`). -/
theorem muMax_le_muMax_add_arakelovHeight_of_injective {φ : V →ₗ[K] W}
    (hinj : Function.Injective φ) (hrk : 0 < E.rank) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    E.muMax ≤ F.muMax +
        arakelovHeight E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ∧
      E.normMuMax ≤ F.normMuMax +
        htMap E F φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  obtain ⟨U, hU_ne, hU_eq⟩ := E.exists_subspace_muHat_eq_muMax hrk
  have hrk_U : 0 < (E.subspace U).rank := by rw [rank_def]; exact one_le_finrank_iff.mpr hU_ne
  have hU_ss : (E.subspace U).IsSemistable :=
    (E.subspace U).isSemistable_iff.mpr ⟨hrk_U, fun S hS ↦ by
      rw [muHat_def, ← Submodule.comap_map_eq_of_injective U.subtype_injective S,
        subspace_comap_arakelovDeg_eq E (Submodule.map_subtype_le U S),
        show ((E.subspace U).subspace ((S.map U.subtype).comap U.subtype)).rank =
          (E.subspace (S.map U.subtype)).rank by
            rw [Submodule.comap_map_eq_of_injective U.subtype_injective S, rank_def, rank_def,
              (Submodule.equivMapOfInjective U.subtype U.subtype_injective S).finrank_eq],
        ← muHat_def, hU_eq]
      exact E.subspace_muHat_le_muMax (fun h0 ↦ hS (by
        rw [← Submodule.comap_map_eq_of_injective U.subtype_injective S, h0, Submodule.comap_bot,
          Submodule.ker_subtype]))⟩
  have hU_len := ((E.subspace U).isSemistable_iff_hnFiltration_length_eq_one hrk_U).mp hU_ss
  have hU_muMin : E.muMax ≤ (E.subspace U).muMin := by
    rw [(E.subspace U).muMin_def hrk_U, show (⟨(E.subspace U).hnFiltration.length - 1, _⟩ :
        Fin (E.subspace U).hnFiltration.length) = ⟨0, (E.subspace U).hnFiltration_length_pos hrk_U⟩
      from Fin.ext (by simp [hU_len]), ← (E.subspace U).muMax_eq_slope_zero hrk_U, ← hU_eq]
    exact (E.subspace U).muHat_le_muMax
  have hφU_ne : φ.comp U.subtype ≠ 0 := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    intro h0; exact hu0 (hinj ((LinearMap.congr_fun h0 ⟨u, hu⟩).trans (map_zero φ).symm))
  have hht_le := arakelovHeight_le_of_fiber E F φ hφU_ne
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    (fun u x ↦ by
      rw [← norm_subspace_realFiber E U u x, opNormAt_of_isReal E F φ u.2,
        show realFiberCLM (E.subspace U) F (φ.comp U.subtype) u x = realFiberCLM E F φ u
          (ArchRealFiber.of (placeFiberMap _ U.subtype x.val)) from
          ArchRealFiber.ext (placeFiberMap_comp_apply ..).symm]
      exact (realFiberCLM E F φ u).le_opNorm _)
    (fun u x ↦ by
      rw [← norm_subspace_complexFiber E U u x, opNormAt_of_isComplex E F φ u.2,
        show complexFiberCLM (E.subspace U) F (φ.comp U.subtype) u x = complexFiberCLM E F φ u
          (ArchComplexFiber.of (placeFiberMap _ U.subtype x.val)) from
          ArchComplexFiber.ext (placeFiberMap_comp_apply ..).symm]
      exact (complexFiberCLM E F φ u).le_opNorm _)
  have hb := (muMin_sub_arakelovHeight_le_muMax (E.subspace U) F hφU_ne I
    (fun u hu ↦ hint u.1 ((E.mem_subspace_lattice U u).mp hu))).1
  have hbase : E.muMax ≤ F.muMax + arakelovHeight E F φ
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_left hbase
    (div_nonneg (zero_le_one (α := ℝ)) (Nat.cast_nonneg (finrank ℚ K)))
  exact ⟨hbase, by simp only [normMuMax, htMap, one_div] at *; linarith⟩

private lemma inner_archEmbed_quotientArchIsometry (S : Submodule K V) (v : V)
    (y : ambientArchSpace (E.quotient S).metric) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    inner ℝ (E.archEmbed v) (quotientArchIsometry E.metric S
        (castArchIsometry (E.quotient_metric S) y)) =
      inner ℝ ((E.quotient S).archEmbed (S.mkQ v)) y := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  dsimp only; rw [ambientArchSpace.inner_eq, ambientArchSpace.inner_eq]
  refine congrArg₂ (· + ·) (sum_congr rfl fun w _ ↦ ?_) (sum_congr rfl fun w _ ↦ ?_)
  · let Sw := E.metric.quotientRealSub S w; have _ := FiniteDimensional.completeSpace ℝ Sw
    let yv := (y.realPart w).val
    rw [archEmbed_realPart, archEmbed_realPart, ArchRealFiber.inner_of_eq]
    change inner ℝ (ArchRealFiber.of (M := E.metric) (w := w) ((1 : _) ⊗ₜ[K] v))
        (Sw.quotientEquivOrthogonal (E.metric.quotientRealEquiv S w
          ((castArchIsometry (E.quotient_metric S) y).realPart w).val) : ArchRealFiber E.metric w) =
      ((E.quotient S).metric.realCore w).inner ((1 : _) ⊗ₜ[K] S.mkQ v) yv
    rw [castArchIsometry_eq_cast, ambientArchSpace.cast_realPart (E.quotient_metric S),
      show ((E.quotient S).metric.realCore w).inner ((1 : _) ⊗ₜ[K] S.mkQ v) yv =
        inner ℝ (Sw.quotientEquivOrthogonal (E.metric.quotientRealEquiv S w
          ((1 : _) ⊗ₜ[K] S.mkQ v))) (Sw.quotientEquivOrthogonal
            (E.metric.quotientRealEquiv S w yv)) by
        rw [E.quotient_metric S, quotient_realCore_inner], E.metric.quotientRealEquiv_tmul_mk]
    exact inner_quotientEquivOrthogonal_mk Sw _ _
  · let Sc := E.metric.quotientComplexSub S w; have _ := FiniteDimensional.completeSpace ℂ Sc
    let yv := (y.complexPart w).val
    rw [archEmbed_complexPart, archEmbed_complexPart, WeightedComplexFiber.inner_of_eq,
      WeightedComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
    change 2 * RCLike.re (inner ℂ (ArchComplexFiber.of (M := E.metric) (w := w) ((1 : _) ⊗ₜ[K] v))
        (Sc.quotientEquivOrthogonal (E.metric.quotientComplexEquiv S w
          ((castArchIsometry (E.quotient_metric S) y).complexPart w).val) :
            ArchComplexFiber E.metric w)) =
      2 * RCLike.re (((E.quotient S).metric.complexCore w).inner ((1 : _) ⊗ₜ[K] S.mkQ v) yv)
    rw [castArchIsometry_eq_cast, ambientArchSpace.cast_complexPart (E.quotient_metric S),
      show ((E.quotient S).metric.complexCore w).inner ((1 : _) ⊗ₜ[K] S.mkQ v) yv =
        inner ℂ (Sc.quotientEquivOrthogonal (E.metric.quotientComplexEquiv S w
          ((1 : _) ⊗ₜ[K] S.mkQ v))) (Sc.quotientEquivOrthogonal
            (E.metric.quotientComplexEquiv S w yv)) by
        rw [E.quotient_metric S, quotient_complexCore_inner], E.metric.quotientComplexEquiv_tmul_mk]
    exact congrArg (fun c ↦ 2 * RCLike.re c) (inner_quotientEquivOrthogonal_mk Sc _ _)

private lemma mem_submodule_of_archEmbed (P : Submodule ℝ (ambientArchSpace E.metric))
    (hP : ∀ v ∈ E.lattice, E.archEmbed v ∈ P) (x : ambientArchSpace E.metric) : x ∈ P :=
  (Submodule.span_le.mpr fun _ hz ↦ by
    obtain ⟨v, hv, rfl⟩ := (mem_realLattice E _).mp hz; exact hP v hv)
      (by rw [(instIsZLatticeRealLattice E).span_top]; exact Submodule.mem_top)

/-- Exact Arakelov degree duality for annihilator sublattices:
$\widehat{\deg}(\overline{E}^\vee \cap S^\perp) = -\widehat{\deg}(\overline{E}/S)$. -/
theorem arakelovDeg_dual_subspace_dualAnnihilator (S : Submodule K V) :
    (E.dual.subspace S.dualAnnihilator).arakelovDeg = -(E.quotient S).arakelovDeg := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let A := S.dualAnnihilator; let EA := E.dual.subspace A; let Q := E.quotient S
  let e : Dual K (V ⧸ S) ≃ₗ[K] A := Submodule.dualQuotEquivDualAnnihilator S
  let ψ₁ : ambientArchSpace EA.metric →ₗᵢ[ℝ] ambientArchSpace E.metric :=
    E.metric.dualArchIsometry.toLinearIsometry.comp ((castArchIsometry E.dual_metric
      ).toLinearIsometry.comp ((E.dual.metric.subspaceArchIsometry A).comp
        (castArchIsometry (E.dual.subspace_metric A)).toLinearIsometry))
  let ψ₂ : ambientArchSpace Q.dual.metric →ₗᵢ[ℝ] ambientArchSpace E.metric :=
    (quotientArchIsometry E.metric S).comp ((castArchIsometry (E.quotient_metric S)
      ).toLinearIsometry.comp (Q.metric.dualArchIsometry.toLinearIsometry.comp
        (castArchIsometry Q.dual_metric).toLinearIsometry))
  have hψ_eq : ∀ f, ψ₁ (EA.archEmbed (e f)) = ψ₂ (Q.dual.archEmbed f) := fun f ↦ by
    have hsub : E.dual.metric.subspaceArchIsometry A (castArchIsometry (E.dual.subspace_metric A)
        (EA.archEmbed (e f))) = E.dual.archEmbed (e f).1 := ambientArchSpace.ext
      (funext fun w ↦ ArchRealFiber.ext (by rw [subspaceArchIsometry_realPart,
        castArchIsometry_eq_cast, ambientArchSpace.cast_realPart (E.dual.subspace_metric A),
        archEmbed_realPart, archEmbed_realPart, placeFiberMap_tmul]; rfl))
      (funext fun w ↦ WeightedComplexFiber.ext (by rw [subspaceArchIsometry_complexPart,
        castArchIsometry_eq_cast, ambientArchSpace.cast_complexPart (E.dual.subspace_metric A),
        archEmbed_complexPart, archEmbed_complexPart, placeFiberMap_tmul]; rfl))
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    refine mem_submodule_of_archEmbed E (ker (innerSL ℝ
      (ψ₁ (EA.archEmbed (e f)) - ψ₂ (Q.dual.archEmbed f))).toLinearMap) (fun v _ ↦ ?_) _
    rw [mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm, inner_sub_right]
    have h1 : inner ℝ (E.archEmbed v) (ψ₁ (EA.archEmbed (e f))) =
        Algebra.trace ℚ K ((e f).1 v) := by
      change inner ℝ _ (E.metric.dualArchIsometry (castArchIsometry E.dual_metric
        (E.dual.metric.subspaceArchIsometry A (castArchIsometry (E.dual.subspace_metric A)
          (EA.archEmbed (e f)))))) = _
      rw [hsub, castArchIsometry_eq_cast, E.inner_archEmbed_dualArchIsometry]
    have h2 : inner ℝ (E.archEmbed v) (ψ₂ (Q.dual.archEmbed f)) =
        Algebra.trace ℚ K (f (S.mkQ v)) := by
      change inner ℝ _ (quotientArchIsometry E.metric S (castArchIsometry (E.quotient_metric S)
        (Q.metric.dualArchIsometry (castArchIsometry Q.dual_metric (Q.dual.archEmbed f))))) = _
      rw [inner_archEmbed_quotientArchIsometry E S v, castArchIsometry_eq_cast,
        Q.inner_archEmbed_dualArchIsometry]
    rw [h1, h2]; exact sub_self _
  have hlat_iff : ∀ f, e f ∈ EA.lattice ↔ f ∈ Q.dual.lattice := fun f ↦ by
    rw [mem_subspace_lattice, mem_dual_lattice, mem_dual_lattice]
    exact ⟨fun hf q hq ↦ by
        obtain ⟨v, hv, rfl⟩ := (E.mem_quotient_lattice S q).mp hq; exact hf v hv,
      fun hf v hv ↦ hf (S.mkQ v) ((E.mem_quotient_lattice S _).mpr ⟨v, hv, rfl⟩)⟩
  have hrange_eq : range ψ₁.toLinearMap = range ψ₂.toLinearMap := le_antisymm
    (by rintro _ ⟨x, rfl⟩; exact mem_submodule_of_archEmbed EA ((range ψ₂.toLinearMap).comap
      ψ₁.toLinearMap) (fun g _ ↦ ⟨Q.dual.archEmbed (e.symm g), by
        change ψ₂ (Q.dual.archEmbed (e.symm g)) = ψ₁ (EA.archEmbed g)
        simpa only [e.apply_symm_apply] using (hψ_eq (e.symm g)).symm⟩) x)
    (by rintro _ ⟨y, rfl⟩; exact mem_submodule_of_archEmbed Q.dual ((range ψ₁.toLinearMap).comap
      ψ₂.toLinearMap) (fun f _ ↦ ⟨EA.archEmbed (e f), hψ_eq f⟩) y)
  let eLin := ((LinearEquiv.ofInjective ψ₁.toLinearMap ψ₁.injective).trans
    (LinearEquiv.ofEq _ _ hrange_eq)).trans
      (LinearEquiv.ofInjective ψ₂.toLinearMap ψ₂.injective).symm
  have heLin_spec : ∀ x, ψ₂ (eLin x) = ψ₁ x := fun x ↦ congrArg Subtype.val
    ((LinearEquiv.ofInjective ψ₂.toLinearMap ψ₂.injective).apply_symm_apply
      ⟨ψ₁ x, hrange_eq ▸ ⟨x, rfl⟩⟩)
  let Ψ : ambientArchSpace EA.metric ≃ₗᵢ[ℝ] ambientArchSpace Q.dual.metric :=
    { eLin with norm_map' := fun x ↦ by rw [← ψ₂.norm_map, heLin_spec x, ψ₁.norm_map] }
  have hΨ_embed : ∀ f, Ψ (EA.archEmbed (e f)) = Q.dual.archEmbed f :=
    fun f ↦ ψ₂.injective ((heLin_spec _).trans (hψ_eq f))
  have hreal_eq : EA.realLattice =
      ZLattice.comap ℝ Q.dual.realLattice Ψ.toContinuousLinearEquiv.toLinearMap := by
    ext x; rw [← SetLike.mem_coe, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
      SetLike.mem_coe, SetLike.mem_coe, mem_realLattice, mem_realLattice]
    exact ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨e.symm g, (hlat_iff _).mp (by simpa using hg), by
        change Q.dual.archEmbed (e.symm g) = Ψ x
        simpa only [← hgx, e.apply_symm_apply] using (hΨ_embed (e.symm g)).symm⟩,
      fun ⟨f, hf, hfx⟩ ↦ ⟨e f, (hlat_iff f).mpr hf, Ψ.injective ((hΨ_embed f).trans hfx)⟩⟩
  have hcov : EA.covolume = Q.dual.covolume := by
    rw [covolume_def, covolume_def, ambientVolume_def, ambientVolume_def, hreal_eq]
    exact ZLattice.covolume_comap Q.dual.realLattice volume volume Ψ.measurePreserving
  rw [show EA.arakelovDeg = Q.dual.arakelovDeg by rw [arakelovDeg_def, arakelovDeg_def, chiHat_def,
    chiHat_def, hcov, show EA.rank = Q.dual.rank by rw [rank_def, rank_def, e.symm.finrank_eq]],
    arakelovDeg_dual]

/-- Exact slope negation for annihilator sublattices of `E.dual`. -/
theorem muHat_dual_subspace_dualAnnihilator (S : Submodule K V) :
    (E.dual.subspace S.dualAnnihilator).muHat = -(E.quotient S).muHat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [muHat_def, muHat_def, arakelovDeg_dual_subspace_dualAnnihilator,
    show (E.dual.subspace S.dualAnnihilator).rank = (E.quotient S).rank by
      rw [rank_def, rank_def, (Submodule.dualQuotEquivDualAnnihilator S).symm.finrank_eq,
        Subspace.dual_finrank_eq], neg_div]

/-- Exact slope negation for quotients of `E.dual` modulo annihilators. -/
theorem muHat_dual_quotient_dualAnnihilator (S : Submodule K V) :
    (E.dual.quotient S.dualAnnihilator).muHat = -(E.subspace S).muHat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hadd_E := E.arakelovDeg_add S; have hadd_D := E.dual.arakelovDeg_add S.dualAnnihilator
  rw [arakelovDeg_dual, arakelovDeg_dual_subspace_dualAnnihilator] at hadd_D
  have _ := finrank_quotient_add_finrank S
  have hrk_D := finrank_quotient_add_finrank S.dualAnnihilator
  rw [Subspace.dual_finrank_eq, (Submodule.dualQuotEquivDualAnnihilator S).symm.finrank_eq,
    Subspace.dual_finrank_eq] at hrk_D
  rw [muHat_def, muHat_def, show (E.dual.quotient S.dualAnnihilator).arakelovDeg =
    -(E.subspace S).arakelovDeg by linarith, show (E.dual.quotient S.dualAnnihilator).rank =
    (E.subspace S).rank by rw [rank_def, rank_def]; omega, neg_div]

/-- Exact ambient slope negation under duality:
$\widehat{\mu}(\overline{E}^\vee) = -\widehat{\mu}(\overline{E})$. -/
@[simp] theorem muHat_dual : E.dual.muHat = -E.muHat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [muHat_def, muHat_def, arakelovDeg_dual,
    show E.dual.rank = E.rank by rw [rank_def, rank_def, Subspace.dual_finrank_eq], neg_div]

private lemma muMax_of_rank_zero (h0 : E.rank = 0) : E.muMax = 0 := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hbot : (⊤ : Submodule K V) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [finrank_top, ← E.rank_def, h0])
  rw [muMax_def, maximalArakelovSlope_def, show {U : Submodule K V | U ≠ ⊥ ∧ U ≤ ⊤} = ∅
    by ext U; simp [le_bot_iff.mp (hbot ▸ (le_top : U ≤ ⊤))], Set.image_empty, sSup_empty]

/-- Exact maximal/minimal slope duality:
$\widehat{\mu}_{\max}(\overline{E}^\vee) = -\widehat{\mu}_{\min}(\overline{E})$. -/
theorem muMax_dual : E.dual.muMax = -E.muMin := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrk_eq : E.dual.rank = E.rank := by rw [rank_def, rank_def, Subspace.dual_finrank_eq]
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.muMin_of_rank_zero h0, neg_zero, muMax_of_rank_zero _ (hrk_eq.trans h0)]
  · refine le_antisymm ?_ ?_
    · obtain ⟨U, hU_ne, hU_eq⟩ := E.dual.exists_subspace_muHat_eq_muMax (hrk_eq ▸ hrk)
      have hSU := Subspace.dualCoannihilator_dualAnnihilator_eq (W := U)
      have hS_lt : U.dualCoannihilator < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
        hU_ne (by rw [← hSU, htop, Submodule.dualAnnihilator_top])
      rw [← hU_eq, ← hSU, E.muHat_dual_subspace_dualAnnihilator]
      linarith [E.muMin_le_quotient_muHat hS_lt]
    · obtain ⟨S, hS_lt, hS_eq⟩ := E.exists_quotient_muHat_eq_muMin hrk
      have hU_ne : S.dualAnnihilator ≠ ⊥ := fun hbot ↦ hS_lt.ne (by
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S), hbot,
          Submodule.dualCoannihilator_bot])
      linarith [hS_eq, E.muHat_dual_subspace_dualAnnihilator S,
        E.dual.subspace_muHat_le_muMax hU_ne]

/-- Exact minimal/maximal slope duality:
$\widehat{\mu}_{\min}(\overline{E}^\vee) = -\widehat{\mu}_{\max}(\overline{E})$. -/
theorem muMin_dual : E.dual.muMin = -E.muMax := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrk_eq : E.dual.rank = E.rank := by rw [rank_def, rank_def, Subspace.dual_finrank_eq]
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.dual.muMin_of_rank_zero (hrk_eq.trans h0), muMax_of_rank_zero E h0, neg_zero]
  · refine le_antisymm ?_ ?_
    · obtain ⟨S, hS_ne, hS_eq⟩ := E.exists_subspace_muHat_eq_muMax hrk
      have hU_lt : S.dualAnnihilator < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hS_ne (by
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S), htop,
          Submodule.dualCoannihilator_top])
      linarith [hS_eq, muHat_dual_quotient_dualAnnihilator E S,
        E.dual.muMin_le_quotient_muHat hU_lt]
    · obtain ⟨U, hU_lt, hU_eq⟩ := E.dual.exists_quotient_muHat_eq_muMin (hrk_eq ▸ hrk)
      have hSU := Subspace.dualCoannihilator_dualAnnihilator_eq (W := U)
      have hS_ne : U.dualCoannihilator ≠ ⊥ := fun hbot ↦ hU_lt.ne (by
        rw [← hSU, hbot, Submodule.dualAnnihilator_bot])
      rw [← hU_eq, ← hSU, muHat_dual_quotient_dualAnnihilator]
      linarith [E.subspace_muHat_le_muMax hS_ne]

/-- Subspace degree of `E.serreDual` as `Submodule.rankShiftDegree` of `E.dual.subspaceDegree`. -/
theorem subspaceDegree_serreDual_eq_rankShiftDegree :
    E.serreDual.subspaceDegree = rankShiftDegree E.dual.subspaceDegree (log |(discr K : ℝ)|) := by
  have hdiff : -log (FractionalIdeal.absNorm
      (inverseDifferentIdeal K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = log |(discr K : ℝ)| := by
    have h1 := (trivial K).arakelovDeg_serreDual
    rw [serreDual_def, arakelovDeg_smulFractionalIdeal, arakelovDeg_dual,
      show (trivial K).dual.rank = 1 by rw [rank_def, Subspace.dual_finrank_eq, finrank_self],
      show (trivial K).rank = 1 by rw [rank_def, finrank_self], Nat.cast_one, one_mul, one_mul]
      at h1
    linarith
  ext U; rw [subspaceDegree_def, rankShiftDegree_def, subspaceDegree_def, serreDual_def,
    smulFractionalIdeal_subspace_eq, arakelovDeg_smulFractionalIdeal, rank_def, ← hdiff]; ring

/-- Ambient slope of the Serre dual lattice in positive rank. -/
theorem muHat_serreDual (hrk : 0 < E.rank) :
    E.serreDual.muHat = -E.muHat + log |(discr K : ℝ)| := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [muHat_def, muHat_def, arakelovDeg_serreDual,
    show E.serreDual.rank = E.rank by rw [rank_def, rank_def, Subspace.dual_finrank_eq],
    add_div, neg_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hrk.ne')]

/-- Maximal slope of the Serre dual lattice in positive rank. -/
theorem muMax_serreDual (hrk : 0 < E.rank) :
    E.serreDual.muMax = -E.muMin + log |(discr K : ℝ)| := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have htop : (⊤ : Submodule K (Dual K V)) ≠ ⊥ := by
    have _ : Nontrivial (Dual K V) :=
      finrank_pos_iff.mp (by rwa [Subspace.dual_finrank_eq, ← E.rank_def])
    exact top_ne_bot
  rw [muMax_def, subspaceDegree_serreDual_eq_rankShiftDegree,
    Submodule.rankShiftDegree_maximalArakelovSlope _ htop, ← muMax_def, muMax_dual]

end HermitianLattice
end MorphismHeightAndBost

/-! ### Section 2: Harder–Narasimhan Layer-Cake Identity and Markov Slope-Excess Corank Share -/

section LayerCake
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable (deg : Submodule K W → ℝ) [IsArakelovDegree deg]
/-- Minimal Harder–Narasimhan slope $\widehat{\mu}_{\min}(W, \deg)$ of `(W, deg)`. -/
def minimalArakelovSlope : ℝ :=
  let F := harderNarasimhanFiltration deg
  if h : 0 < F.length then F.slope ⟨F.length - 1, Nat.sub_lt h zero_lt_one⟩ else 0

/-- Index of the Harder–Narasimhan slope-threshold piece at level `s - τ`. -/
def hnSlopeThresholdIndex (s τ : ℝ) : ℕ :=
  (univ.filter fun i : Fin (harderNarasimhanFiltration deg).length ↦
    s - τ ≤ (harderNarasimhanFiltration deg).slope i).card

/-- Upper bound `hnSlopeThresholdIndex deg s τ ≤ (harderNarasimhanFiltration deg).length`. -/
lemma hnSlopeThresholdIndex_le (s τ : ℝ) :
    hnSlopeThresholdIndex deg s τ ≤ (harderNarasimhanFiltration deg).length :=
  (card_filter_le _ _).trans_eq (by simp)

/-- Initial-segment characterization of `hnSlopeThresholdIndex`: `i < k(s, τ) ↔ s - τ ≤ slope i`. -/
theorem lt_hnSlopeThresholdIndex_iff (s τ : ℝ) (i : Fin (harderNarasimhanFiltration deg).length) :
    i.1 < hnSlopeThresholdIndex deg s τ ↔ s - τ ≤ (harderNarasimhanFiltration deg).slope i := by
  let F := harderNarasimhanFiltration deg
  let A : Finset (Fin F.length) := univ.filter fun j : Fin F.length ↦ s - τ ≤ F.slope j
  have hdown : ∀ a b : Fin F.length, a ≤ b → b ∈ A → a ∈ A := fun a b hab hb ↦
    mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hb).2).trans
      (by simp only [F.slope_def]; exact F.strictAnti_slope.antitone hab)⟩
  have hmem : i ∈ A ↔ i.1 < A.card := ⟨fun hi ↦ by
      have := card_le_card (show Iic i ⊆ A from fun a ha ↦ hdown a i (mem_Iic.mp ha) hi)
      rw [Fin.card_Iic] at this; omega, fun hilt ↦ by
      by_contra hnot
      have := card_le_card (show A ⊆ Iio i from fun a ha ↦ mem_Iio.mpr (by
        by_contra h; exact hnot (hdown i a (not_lt.mp h) ha)))
      rw [Fin.card_Iio] at this; omega⟩
  exact hmem.symm.trans (by simp [A, F])

/-- **Harder–Narasimhan slope-threshold subspace** $W(\tau)$. -/
def hnSlopeSubspace (s τ : ℝ) : Submodule K W :=
  (harderNarasimhanFiltration deg).step
    ⟨hnSlopeThresholdIndex deg s τ, Nat.lt_succ_of_le (hnSlopeThresholdIndex_le deg s τ)⟩

/-- Monotonicity of `hnSlopeSubspace` in `τ`. -/
theorem hnSlopeSubspace_mono (s : ℝ) : Monotone (hnSlopeSubspace deg s) := fun _ _ hτ ↦
  (harderNarasimhanFiltration deg).strictMono.monotone (Fin.mk_le_mk.mpr (card_le_card
    fun _ hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith))

private lemma sum_fin_lt_succ_sub_castSucc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∀ k : Fin (n + 1), ∑ i : Fin n, (if i.1 < k.1 then g i.succ - g i.castSucc else 0) = g k - g 0
  | ⟨0, _⟩ => by simp
  | ⟨m + 1, hk⟩ => by
    let j : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
    have hsplit : ∀ i : Fin n, (if i.1 < m + 1 then g i.succ - g i.castSucc else 0) =
        (if i.1 < m then g i.succ - g i.castSucc else 0) +
        if i = j then g i.succ - g i.castSucc else 0 := fun i ↦ by
      by_cases h1 : i.1 < m <;> by_cases h2 : i = j
      · subst h2; exact absurd h1 (by simp [j])
      · simp [Nat.lt_succ_of_lt h1, h1, h2]
      · subst h2; simp [j]
      · have : ¬i.1 < m + 1 := fun h ↦ h2 (Fin.ext (by dsimp [j]; omega)); simp [this, h1, h2]
    simp_rw [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      sum_fin_lt_succ_sub_castSucc g ⟨m, Nat.lt_of_succ_lt hk⟩]
    change g ⟨m, _⟩ - g 0 + (g ⟨m + 1, hk⟩ - g ⟨m, _⟩) = g ⟨m + 1, hk⟩ - g 0; ring

private lemma sum_fin_succ_sub_castSucc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  simpa only [Fin.val_last, Fin.is_lt, ite_true] using sum_fin_lt_succ_sub_castSucc g (Fin.last n)

private lemma hnStep_slope_mul_rank (i : Fin (harderNarasimhanFiltration deg).length) :
    ((finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
        (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ)) *
        (harderNarasimhanFiltration deg).slope i =
      deg ((harderNarasimhanFiltration deg).step i.succ) -
        deg ((harderNarasimhanFiltration deg).step i.castSucc) := by
  let F := harderNarasimhanFiltration deg
  rw [F.slope_def, quotientArakelovSlope_def, mul_div_cancel₀ _ (sub_pos.mpr (Nat.cast_lt.mpr
    (Submodule.finrank_lt_finrank_of_lt (F.strictMono i.castSucc_lt_succ)))).ne']

/-- Exact step-function formula for the corank $\mathrm{rk}(W) - \mathrm{rk}(W(\tau))$. -/
theorem finrank_sub_hnSlopeSubspace_eq (s τ : ℝ) :
    (finrank K W : ℝ) - (finrank K (hnSlopeSubspace deg s τ) : ℝ) =
      ∑ i : Fin (harderNarasimhanFiltration deg).length,
        if (harderNarasimhanFiltration deg).slope i < s - τ then
          ((finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
            (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ)) else 0 := by
  let F := harderNarasimhanFiltration deg
  have htop := sum_fin_succ_sub_castSucc (fun k ↦ (finrank K (F.step k) : ℝ))
  have hsub := sum_fin_lt_succ_sub_castSucc (fun k ↦ (finrank K (F.step k) : ℝ))
    ⟨hnSlopeThresholdIndex deg s τ, Nat.lt_succ_of_le (hnSlopeThresholdIndex_le deg s τ)⟩
  rw [F.step_last, F.step_zero, finrank_top, finrank_bot, Nat.cast_zero, sub_zero] at htop
  rw [F.step_zero, finrank_bot, Nat.cast_zero, sub_zero] at hsub
  rw [← htop, hnSlopeSubspace, ← hsub, ← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : F.slope i < s - τ
  · rw [ite_eq_right (by rw [lt_hnSlopeThresholdIndex_iff]; exact not_le.mpr hlt),
      ite_eq_left hlt, sub_zero]
  · rw [ite_eq_left ((lt_hnSlopeThresholdIndex_iff deg s τ i).mpr (not_lt.mp hlt)),
      ite_eq_right hlt, sub_self]

/-- Every nonzero subspace of `W ⧸ hnSlopeSubspace deg s τ` has quotient slope `< s - τ`. -/
theorem maximalArakelovSlope_quotient_hnSlopeSubspace_lt (s τ : ℝ)
    (hproper : hnSlopeSubspace deg s τ < ⊤) :
    maximalArakelovSlope (quotientArakelovDegree deg (hnSlopeSubspace deg s τ)) ⊤ < s - τ := by
  let F := harderNarasimhanFiltration deg; let k := hnSlopeThresholdIndex deg s τ
  let M := hnSlopeSubspace deg s τ
  let kf : Fin (F.length + 1) := ⟨k, Nat.lt_succ_of_le (hnSlopeThresholdIndex_le deg s τ)⟩
  have hk_lt : k < F.length := by
    by_contra hge; exact hproper.ne (by
      change F.step kf = ⊤
      rw [show kf = Fin.last F.length from
        Fin.ext (le_antisymm (hnSlopeThresholdIndex_le deg s τ) (not_lt.mp hge)), F.step_last])
  have _ : Nontrivial (W ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hproper.ne
  obtain ⟨Q, hQ_ne, _, hQ_eq⟩ := exists_arakelovSlope_eq_maximalArakelovSlope
    (d := quotientArakelovDegree deg M) top_ne_bot
  rw [← hQ_eq]; let U := Q.comap M.mkQ; have hM_le : M ≤ U := Submodule.le_comap_mkQ _ Q
  have hQ_map : U.map M.mkQ = Q := Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
  have hM_lt : M < U :=
    lt_of_le_of_ne hM_le fun heq ↦ hQ_ne (by rw [← hQ_map, ← heq, Submodule.mkQ_map_self])
  rw [← hQ_map, arakelovSlope_quotientArakelovDegree_map deg hM_lt, quotientArakelovSlope_def]
  let w := fun i : Fin F.length ↦ (finrank K (U ⊓ F.step i.succ : Submodule K W) : ℝ) -
    (finrank K (U ⊓ F.step i.castSucc : Submodule K W) : ℝ)
  let d := fun i : Fin F.length ↦ (finrank K (F.step i.succ) : ℝ) -
    (finrank K (F.step i.castSucc) : ℝ)
  let jk : Fin F.length := ⟨k, hk_lt⟩
  have hpt : ∀ i : Fin F.length, w i * F.slope i ≤ (if i.1 < k then
      deg (F.step i.succ) - deg (F.step i.castSucc) else 0) +
      (w i - if i.1 < k then d i else 0) * F.slope jk := fun i ↦ by
    by_cases hi : i.1 < k
    · have h1 : F.step i.succ ≤ M := F.strictMono.monotone (Nat.succ_le_of_lt hi)
      have hw : w i = d i := by dsimp only [w, d]; rw [inf_eq_right.mpr (h1.trans hM_le),
        inf_eq_right.mpr (((F.strictMono i.castSucc_lt_succ).le.trans h1).trans hM_le)]
      rw [ite_eq_left hi, ite_eq_left hi, hw, sub_self, zero_mul, add_zero, hnStep_slope_mul_rank]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add, sub_zero]
      exact mul_le_mul_of_nonneg_left (by
        rw [F.slope_def, F.slope_def]; exact F.strictAnti_slope.antitone (not_lt.mp hi))
        (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono
          (inf_le_inf_left U (F.strictMono i.castSucc_lt_succ).le))))
  have hsum := (F.le_sum_finrank_inf_mul_slope U).trans (sum_le_sum fun i _ ↦ hpt i)
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_fin_lt_succ_sub_castSucc
    (fun m ↦ deg (F.step m)) kf, F.step_zero, IsArakelovDegree.map_bot (d := deg), sub_zero,
    sum_fin_succ_sub_castSucc (fun m ↦ (finrank K (U ⊓ F.step m : Submodule K W) : ℝ)),
    F.step_last, inf_top_eq, F.step_zero, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero,
    sum_fin_lt_succ_sub_castSucc (fun m ↦ (finrank K (F.step m) : ℝ)) kf, F.step_zero,
    finrank_bot, Nat.cast_zero, sub_zero] at hsum
  have hrk : (0 : ℝ) < (finrank K U : ℝ) - (finrank K M : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt hM_lt))
  rw [div_lt_iff₀ hrk]; exact (sub_le_iff_le_add'.mpr hsum).trans_lt ((mul_lt_mul_of_pos_left
    (not_le.mp fun hge ↦ (lt_irrefl k) ((lt_hnSlopeThresholdIndex_iff deg s τ jk).mpr hge))
    hrk).trans_eq (mul_comm _ _))

private lemma intervalIntegral_step_lt (a H d : ℝ) (hH : 0 ≤ H) :
    ∫ τ in (0 : ℝ)..H, Set.indicator (Set.Iio a) (fun _ ↦ d) τ = d * min H (max 0 a) := by
  rw [intervalIntegral.integral_of_le hH, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul, mul_comm]; congr 1
  by_cases ha : a ≤ H
  · rw [show Set.Ioc (0 : ℝ) H ∩ Set.Iio a = Set.Ioo (0 : ℝ) a by
        ext τ; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans ha⟩, h.2⟩⟩,
      Measure.real_def, volume_Ioo, sub_zero, min_eq_right (max_le hH ha), ENNReal.toReal_ofReal']
    rcases le_or_gt 0 a with h0 | h0
    · simp [h0]
    · simp [h0.le]
  · rw [show Set.Ioc (0 : ℝ) H ∩ Set.Iio a = Set.Ioc (0 : ℝ) H by
        ext τ; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.trans_lt (lt_of_not_ge ha)⟩⟩,
      Measure.real_def, volume_Ioc, sub_zero, ENNReal.toReal_ofReal hH,
      max_eq_right (hH.trans (le_of_not_ge ha)), min_eq_left (le_of_not_ge ha)]

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    simp_rw [sum_insert hx]
    have ht : IntervalIntegrable (fun τ ↦ ∑ i ∈ t, f i τ) volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum t fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (mem_insert_self x t)) ht,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma hnCorank_eq_sum_indicator (s : ℝ) :
    (fun τ : ℝ ↦ (finrank K W : ℝ) - (finrank K (hnSlopeSubspace deg s τ) : ℝ)) =
      fun τ ↦ ∑ i : Fin (harderNarasimhanFiltration deg).length,
        Set.indicator (Set.Iio (s - (harderNarasimhanFiltration deg).slope i))
          (fun _ ↦ (finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
            (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ)) τ := by
  ext τ; rw [finrank_sub_hnSlopeSubspace_eq]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator, Set.mem_Iio]
  by_cases h : (harderNarasimhanFiltration deg).slope i < s - τ
  · rw [ite_eq_left h, ite_eq_left (by linarith)]
  · rw [ite_eq_right h, ite_eq_right (by linarith)]

private lemma intervalIntegrable_hn_ind (s H : ℝ)
    (i : Fin (harderNarasimhanFiltration deg).length) :
    IntervalIntegrable (Set.indicator (Set.Iio (s - (harderNarasimhanFiltration deg).slope i))
      (fun _ ↦ (finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
        (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ))) volume 0 H :=
  ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iio,
   (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iio⟩

/-- Interval integrability of the Harder–Narasimhan threshold corank `τ ↦ rk W - rk W(τ)`. -/
lemma intervalIntegrable_hnCorank (s H : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ (finrank K W : ℝ) - (finrank K (hnSlopeSubspace deg s τ) : ℝ))
      volume 0 H := by
  rw [hnCorank_eq_sum_indicator]
  simpa [Finset.sum_fn] using IntervalIntegrable.sum univ fun i _ ↦
    intervalIntegrable_hn_ind deg s H i

/-- **Exact Harder–Narasimhan Layer-Cake Identity**. -/
theorem hnLayerCake_integral_eq (s : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    ∫ τ in (0 : ℝ)..H, ((finrank K W : ℝ) - (finrank K (hnSlopeSubspace deg s τ) : ℝ)) =
      ∑ i : Fin (harderNarasimhanFiltration deg).length,
        ((finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
          (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ)) *
          min H (max 0 (s - (harderNarasimhanFiltration deg).slope i)) := by
  rw [hnCorank_eq_sum_indicator, intervalIntegral_sum_aux _ _ _ _ fun i _ ↦
    intervalIntegrable_hn_ind deg s H i]
  exact sum_congr rfl fun i _ ↦ intervalIntegral_step_lt _ H _ hH

/-- **Harder–Narasimhan Layer-Cake Inequality**: for $H \ge \max(0, s - \widehat{\mu}_{\min})$,
$\mathrm{rk}(W)(s - \widehat{\mu}(W)) \le
\int_0^H (\mathrm{rk}(W) - \mathrm{rk}(W(\tau)))\,d\tau$. -/
theorem hnLayerCake_le_integral (s H : ℝ) (hH : max 0 (s - minimalArakelovSlope deg) ≤ H) :
    (finrank K W : ℝ) * (s - arakelovSlope deg ⊤) ≤
      ∫ τ in (0 : ℝ)..H, ((finrank K W : ℝ) - (finrank K (hnSlopeSubspace deg s τ) : ℝ)) := by
  let F := harderNarasimhanFiltration deg; have hH0 : 0 ≤ H := (le_max_left _ _).trans hH
  rw [hnLayerCake_integral_eq deg s hH0]
  rcases Nat.eq_zero_or_pos (finrank K W) with h0 | hrk
  · rw [h0, Nat.cast_zero, zero_mul]; exact sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono i.castSucc_lt_succ).le)))
      (le_min hH0 (le_max_left 0 _))
  · have _ : Nontrivial W := finrank_pos_iff.mp hrk; have hlen : 0 < F.length := F.length_pos
    have htop_deg : deg ⊤ = ∑ i : Fin F.length,
        ((finrank K (F.step i.succ) : ℝ) - (finrank K (F.step i.castSucc) : ℝ)) * F.slope i := by
      have h := sum_fin_succ_sub_castSucc (fun m ↦ deg (F.step m))
      rw [F.step_last, F.step_zero, IsArakelovDegree.map_bot (d := deg), sub_zero] at h
      exact h.symm.trans (sum_congr rfl fun i _ ↦ (hnStep_slope_mul_rank deg i).symm)
    have htop_rk : (finrank K W : ℝ) = ∑ i : Fin F.length,
        ((finrank K (F.step i.succ) : ℝ) - (finrank K (F.step i.castSucc) : ℝ)) := by
      have h := sum_fin_succ_sub_castSucc (fun m ↦ (finrank K (F.step m) : ℝ))
      rwa [F.step_last, F.step_zero, finrank_top, finrank_bot, Nat.cast_zero, sub_zero,
        eq_comm] at h
    rw [show (finrank K W : ℝ) * (s - arakelovSlope deg ⊤) = ∑ i : Fin F.length,
        ((finrank K (F.step i.succ) : ℝ) - (finrank K (F.step i.castSucc) : ℝ)) * (s - F.slope i)
      by rw [mul_sub, arakelovSlope_def, finrank_top, mul_div_cancel₀ _ (Nat.cast_pos.mpr hrk).ne',
           htop_rk, sum_mul, htop_deg, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_min ?_ (le_max_right 0 _))
      (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono
        (F.strictMono i.castSucc_lt_succ).le)))
    have hmin : minimalArakelovSlope deg ≤ F.slope i := by
      dsimp only [minimalArakelovSlope]; rw [dite_eq_left hlen, F.slope_def, F.slope_def]
      exact F.strictAnti_slope.antitone (Nat.le_sub_one_of_lt i.isLt)
    exact (sub_le_sub_left hmin s).trans ((le_max_right _ _).trans hH)
end LayerCake
section HermitianLayerCakeAndMarkov
/-- For `deg = E.subspaceDegree`, `minimalArakelovSlope` agrees with `HermitianLattice.muMin`. -/
theorem minimalArakelovSlope_subspaceDegree {K₀ V₀ : Type*} [Field K₀] [NumberField K₀]
    [AddCommGroup V₀] [Module K₀ V₀] [Module (𝓞 K₀) V₀] [IsScalarTower (𝓞 K₀) K₀ V₀]
    (E : HermitianLattice K₀ V₀) :
    let _ : FiniteDimensional K₀ V₀ := Module.Finite.of_isFullLattice E.lattice
    minimalArakelovSlope E.subspaceDegree = E.muMin := by
  have _ : FiniteDimensional K₀ V₀ := Module.Finite.of_isFullLattice E.lattice
  dsimp only [minimalArakelovSlope]; rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · have hlen0 : (harderNarasimhanFiltration E.subspaceDegree).length = 0 := by
      by_contra hne
      have hlt := (harderNarasimhanFiltration E.subspaceDegree).strictMono
        (show (0 : Fin _) < Fin.last _ from Nat.pos_of_ne_zero hne)
      have hbot : (⊤ : Submodule K₀ V₀) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [finrank_top, ← E.rank_def, h0])
      rw [HarderNarasimhanFiltration.step_zero, HarderNarasimhanFiltration.step_last, hbot] at hlt
      exact lt_irrefl _ hlt
    rw [E.muMin_of_rank_zero h0]; simp [hlen0]
  · rw [E.muMin_def hrk]; exact (show ∀ (F₁ F₂ : HarderNarasimhanFiltration E.subspaceDegree),
      F₁ = F₂ → ∀ h2 : 0 < F₂.length, (if h : 0 < F₁.length then F₁.slope ⟨F₁.length - 1,
        Nat.sub_lt h zero_lt_one⟩ else 0) = F₂.slope ⟨F₂.length - 1, Nat.sub_lt h2 zero_lt_one⟩
      by rintro _ F₂ rfl h2; exact dite_eq_left h2) _ _ (E.hnFiltration_unique _)
        (E.hnFiltration_length_pos hrk)

/-- Minimal slope of the Serre dual lattice in positive rank. -/
theorem HermitianLattice.muMin_serreDual {K₀ V₀ : Type*} [Field K₀] [NumberField K₀]
    [AddCommGroup V₀] [Module K₀ V₀] [Module (𝓞 K₀) V₀] [IsScalarTower (𝓞 K₀) K₀ V₀]
    (E : HermitianLattice K₀ V₀) (hrk : 0 < E.rank) :
    E.serreDual.muMin = -E.muMax + log |(discr K₀ : ℝ)| := by
  have _ : FiniteDimensional K₀ V₀ := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial (Dual K₀ V₀) :=
    finrank_pos_iff.mp (by rwa [Subspace.dual_finrank_eq, ← E.rank_def])
  rw [← minimalArakelovSlope_subspaceDegree, ← E.muMin_dual, ← minimalArakelovSlope_subspaceDegree]
  have hcongr : ∀ {d₁ d₂ : Submodule K₀ (Dual K₀ V₀) → ℝ} [IsArakelovDegree d₁]
      [IsArakelovDegree d₂], d₁ = d₂ → minimalArakelovSlope d₁ = minimalArakelovSlope d₂ := by
    rintro _ _ _ _ rfl; rfl
  let _ := Submodule.isArakelovDegree_rankShiftDegree (deg := E.dual.subspaceDegree)
    (log |(discr K₀ : ℝ)|)
  rw [hcongr E.subspaceDegree_serreDual_eq_rankShiftDegree]
  have h1 := (harderNarasimhanFiltration E.dual.subspaceDegree).length_pos
  have h2 : 0 < (harderNarasimhanFiltration
      (rankShiftDegree E.dual.subspaceDegree (log |(discr K₀ : ℝ)|))).length := by
    rwa [rankShiftDegree_harderNarasimhanFiltration_length]
  rw [minimalArakelovSlope, minimalArakelovSlope, dite_eq_left h2, dite_eq_left h1]
  simpa using rankShiftDegree_harderNarasimhanFiltration_slope
    (deg := E.dual.subspaceDegree) (log |(discr K₀ : ℝ)|) ⟨_, Nat.sub_lt h1 zero_lt_one⟩

/-- Over `ℚ`, Serre-duality slope negation is exact. -/
theorem HermitianLattice.muHat_and_muMin_serreDual_rat {W₀ : Type*} [AddCommGroup W₀] [Module ℚ W₀]
    [Module (𝓞 ℚ) W₀] [IsScalarTower (𝓞 ℚ) ℚ W₀] (E : HermitianLattice ℚ W₀) (hrk : 0 < E.rank) :
    E.serreDual.muHat = -E.muHat ∧ E.serreDual.muMin = -E.muMax := by
  have hlog : log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  exact ⟨by rw [E.muHat_serreDual hrk, hlog, add_zero],
    by rw [E.muMin_serreDual hrk, hlog, add_zero]⟩

/-- **Hermitian-Lattice Layer-Cake Inequality**. -/
theorem HermitianLattice.hnLayerCake_le_integral {K₀ V₀ : Type*} [Field K₀] [NumberField K₀]
    [AddCommGroup V₀] [Module K₀ V₀] [Module (𝓞 K₀) V₀] [IsScalarTower (𝓞 K₀) K₀ V₀]
    (E : HermitianLattice K₀ V₀) (s H : ℝ) (hH : max 0 (s - E.muMin) ≤ H) :
    let _ : FiniteDimensional K₀ V₀ := Module.Finite.of_isFullLattice E.lattice
    (E.rank : ℝ) * (s - E.muHat) ≤ ∫ τ in (0 : ℝ)..H,
      ((E.rank : ℝ) - (finrank K₀ (hnSlopeSubspace E.subspaceDegree s τ) : ℝ)) := by
  have _ : FiniteDimensional K₀ V₀ := Module.Finite.of_isFullLattice E.lattice
  dsimp only; rw [← E.arakelovSlope_subspaceDegree_top, E.rank_def]
  exact _root_.PaperLib.AlgebraicGeometry.Hermitian.hnLayerCake_le_integral
    E.subspaceDegree s H (by rwa [minimalArakelovSlope_subspaceDegree])
section Markov
variable {K : Type*} [DivisionRing K] {ι : Type*} [Fintype ι] {V : ι → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
variable (deg : ∀ i, Submodule K (V i) → ℝ) [∀ i, IsArakelovDegree (deg i)]
private lemma finrank_quotient_top_zero (A : Type*) [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] : finrank K (A ⧸ (⊤ : Submodule K A)) = 0 := by
  have := finrank_quotient_add_finrank (⊤ : Submodule K A); rw [finrank_top] at this; omega

/-- **Rank-Weighted Markov Slope-Excess Corank Inequality** (general quotient-rank form). -/
theorem markov_quotientRank_share_le (h : ι → ℝ) (Ksub : ∀ i, Submodule K (V i)) (s u τ : ℝ)
    (hR : 0 < ∑ i : ι, (finrank K (V i) : ℝ))
    (hmean : s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (deg i) ⊤ - h i)) /
      (∑ i : ι, (finrank K (V i) : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i : ι, 0 < finrank K (V i) →
      maximalArakelovSlope (deg i) ⊤ - h i ≤ s + u) (hτ : 0 < τ)
    (hbad : ∀ i : ι, Ksub i < ⊤ → quotientArakelovSlope (deg i) (Ksub i) ⊤ - h i ≤ s - τ) :
    (∑ i : ι, (finrank K (V i ⧸ Ksub i) : ℝ)) / (∑ i : ι, (finrank K (V i) : ℝ)) ≤ u / (u + τ) := by
  have hpoint : ∀ i : ι, (u + τ) * (finrank K (V i ⧸ Ksub i) : ℝ) ≤
      (finrank K (V i) : ℝ) * (s + u - (arakelovSlope (deg i) ⊤ - h i)) := fun i ↦ by
    rcases Nat.eq_zero_or_pos (finrank K (V i)) with h0 | hrk
    · have := finrank_quotient_add_finrank (Ksub i)
      simp [h0, show finrank K (V i ⧸ Ksub i) = 0 by omega]
    · have _ : Nontrivial (V i) := finrank_pos_iff.mp hrk
      have hadd_rk : (finrank K (V i ⧸ Ksub i) : ℝ) + (finrank K (Ksub i) : ℝ) =
          (finrank K (V i) : ℝ) := by exact_mod_cast finrank_quotient_add_finrank _
      have hmul_top : (finrank K (V i) : ℝ) * arakelovSlope (deg i) ⊤ = deg i ⊤ := by
        rw [arakelovSlope_def, finrank_top, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hrk.ne')]
      by_cases htop : Ksub i = ⊤
      · rw [htop, finrank_quotient_top_zero, Nat.cast_zero, mul_zero]
        have hle := arakelovSlope_le_maximalArakelovSlope (d := deg i) top_ne_bot le_rfl
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hspread i hrk, hle])
      · have _ := Submodule.Quotient.nontrivial_iff.mpr htop
        have hq_pos : (0 : ℝ) < (finrank K (V i ⧸ Ksub i) : ℝ) := Nat.cast_pos.mpr finrank_pos
        have hq_deg : deg i ⊤ - deg i (Ksub i) = (finrank K (V i ⧸ Ksub i) : ℝ) *
            quotientArakelovSlope (deg i) (Ksub i) ⊤ := by
          rw [quotientArakelovSlope_def, finrank_top, show (finrank K (V i) : ℝ) -
            (finrank K (Ksub i) : ℝ) = (finrank K (V i ⧸ Ksub i) : ℝ) by linarith,
            mul_div_cancel₀ _ hq_pos.ne']
        have hlin : (finrank K (V i) : ℝ) * (s + u - (arakelovSlope (deg i) ⊤ - h i)) =
            (finrank K (Ksub i) : ℝ) * (s + u + h i) + (finrank K (V i ⧸ Ksub i) : ℝ) *
              (s - τ + h i) - deg i ⊤ + (u + τ) * (finrank K (V i ⧸ Ksub i) : ℝ) := by
          rw [mul_sub, mul_sub, hmul_top, ← hadd_rk]; ring
        linarith [bostDeg_le_finrank_mul_maximalArakelovSlope (deg := deg i) (U := Ksub i) (W := ⊤)
          le_top, mul_le_mul_of_nonneg_left (hspread i hrk) (Nat.cast_nonneg (finrank K (Ksub i))),
          mul_le_mul_of_nonneg_left (hbad i (lt_top_iff_ne_top.mpr htop)) hq_pos.le]
  have hsum : (u + τ) * ∑ i : ι, (finrank K (V i ⧸ Ksub i) : ℝ) ≤
      (s + u) * (∑ i : ι, (finrank K (V i) : ℝ)) -
        ∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (deg i) ⊤ - h i) := by
    rw [mul_sum]; refine (sum_le_sum fun i _ ↦ hpoint i).trans_eq ?_
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hmean' := (le_div_iff₀ hR).mp hmean; rw [div_le_div_iff₀ hR (by linarith)]; linarith

/-- **Rank-Weighted Markov Slope-Excess Bound for Semistable Sources**. -/
theorem markov_semistable_bad_source_share_le (h : ι → ℝ) (s u τ : ℝ)
    (hss : ∀ i : ι, IsSlopeSemistable (deg i) ⊤) (hR : 0 < ∑ i : ι, (finrank K (V i) : ℝ))
    (hmean : s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (deg i) ⊤ - h i)) /
      (∑ i : ι, (finrank K (V i) : ℝ)))
    (hu : 0 ≤ u)
    (hspread : ∀ i : ι, 0 < finrank K (V i) → maximalArakelovSlope (deg i) ⊤ - h i ≤ s + u)
    (hτ : 0 < τ)
    (bad : Finset ι) (hbad : ∀ i ∈ bad, ∃ U : Submodule K (V i), U < ⊤ ∧
      quotientArakelovSlope (deg i) U ⊤ - h i < s - τ) :
    (∑ i ∈ bad, (finrank K (V i) : ℝ)) / (∑ i : ι, (finrank K (V i) : ℝ)) ≤ u / (u + τ) := by
  classical
  let Ksub : ∀ i, Submodule K (V i) := fun i ↦ if i ∈ bad then ⊥ else ⊤
  have hmarkov := markov_quotientRank_share_le deg h Ksub s u τ hR hmean hu hspread hτ
    fun i hi ↦ by
      have hmem : i ∈ bad := by by_contra hnot; simp [Ksub, hnot] at hi
      rw [show Ksub i = ⊥ from ite_eq_left hmem, quotientArakelovSlope_bot_left]
      obtain ⟨U, hU_lt, hU_slope⟩ := hbad i hmem; rcases eq_or_ne U ⊥ with rfl | hU_ne
      · rw [quotientArakelovSlope_bot_left] at hU_slope; exact hU_slope.le
      · linarith [(isSlopeSemistable_iff_le_quotientArakelovSlope.mp (hss i)).2 U hU_ne hU_lt]
  have hsum_eq : ∑ i : ι, (finrank K (V i ⧸ Ksub i) : ℝ) = ∑ i ∈ bad, (finrank K (V i) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ bad), show univ.filter (· ∈ bad) = bad by
        ext; simp, sum_eq_zero (s := univ.filter (· ∉ bad)) fun i hi ↦ by
        rw [show Ksub i = ⊤ from ite_eq_right (mem_filter.mp hi).2, finrank_quotient_top_zero,
          Nat.cast_zero], add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have hadd := finrank_quotient_add_finrank (⊥ : Submodule K (V i))
    rw [finrank_bot, add_zero] at hadd; rw [show Ksub i = ⊥ from ite_eq_left hi]
    exact_mod_cast hadd
  rwa [hsum_eq] at hmarkov
end Markov
end HermitianLayerCakeAndMarkov

end PaperLib.AlgebraicGeometry.Hermitian
