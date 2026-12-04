/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.DoublyWarpedProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature of doubly warped product Riemannian manifolds

Given Riemannian manifolds `(M, g_M)`, `(N, g_N)` and smooth warping functions `f : N → ℝ`,
`h : M → ℝ`, this file computes the Riemann curvature tensor, Ricci tensor, and scalar curvature of
the doubly warped product `M_f ×_h N` with metric
`⟪(u₁, u₂), (v₁, v₂)⟫ = f(y)² ⟪u₁, v₁⟫ + h(x)² ⟪u₂, v₂⟫` at `p = (x, y)`
(`TauCeti.Manifold.IsDoublyWarpedProduct`). Conventions follow `TauCeti`:
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`, `Ric(u, v) = trace (w ↦ R(w, u) v)`,
`Scal = trace_g Ric`, and `Δ = div ∘ grad`.

All six Riemann curvature block formulas and all Ricci tensor formulas hold unconditionally without
nonvanishing assumptions on `f` or `h`. Factor-swapped blocks (`VVV`, `VVH`, `HVV`, and vertical
Ricci) follow from the horizontal and mixed blocks by curvature naturality under the Riemannian
isometry `Prod.swap : M_f ×_h N → N_h ×_f M`.

## Main declarations

* `TauCeti.Manifold.IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal`,
  `tangentSpaceProdEquiv_curvatureTensor_horizontal_horizontal_vertical`,
  `tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal`,
  `tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_vertical`,
  `tangentSpaceProdEquiv_curvatureTensor_vertical_vertical_horizontal`, and
  `tangentSpaceProdEquiv_curvatureTensor_vertical`: all six exact Riemann curvature blocks.
* `TauCeti.Manifold.IsDoublyWarpedProduct.ricciTensor_horizontal`,
  `ricciTensor_horizontal_vertical`, `ricciTensor_vertical_horizontal`, `ricciTensor_vertical`, and
  `ricciTensor_eq`: all Ricci tensor blocks and the full Ricci formula.
* `TauCeti.Manifold.IsDoublyWarpedProduct.scalarCurvature` and
  `Bundle.ContMDiffRiemannianMetric.scalarCurvature_doublyWarpedProdTangentSpace`: scalar curvature
  formulas for installed and bundled smooth doubly warped products.
* `TauCeti.Manifold.doublyWarpedProd_exp_ricci_mixed_witness` and
  `Bundle.ContMDiffRiemannianMetric.doublyWarpedProd_exp_scalarCurvature_witness`: explicit
  curvature computations on `ℝ × EuclideanSpace ℝ (Fin 2)` with `f(y) = exp(y 0)` and
  `h(x) = exp(x)`, yielding mixed Ricci curvature `1` and scalar curvature `-8` at `(0, 0)`.

## References

* B. Ünal, *Doubly warped products*, Differential Geom. Appl. 15 (2001), 253–263.
* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

/-! ### Auxiliary differentiation, product-section, and swap helpers -/

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private theorem symm_mk_zero_eq_prodVectorField (p : M × N) (X : Π x : M, TangentSpace I x) :
    (tangentSpaceProdEquiv (I := I) (J := J) p).symm (X p.1, 0) = prodVectorField X 0 p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl

private theorem symm_zero_mk_eq_prodVectorField (p : M × N) (V : Π y : N, TangentSpace J y) :
    (tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, V p.2) = prodVectorField 0 V p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl

private theorem mdiffAt_prod_mul {p : M × N} {a : M → ℝ} {b : N → ℝ}
    (ha : MDiffAt a p.1) (hb : MDiffAt b p.2) :
    MDifferentiableAt (I.prod J) 𝓘(ℝ) (fun q : M × N ↦ a q.1 * b q.2) p :=
  (ha.comp p mdifferentiableAt_fst).mul (hb.comp p mdifferentiableAt_snd)

private theorem mdiffAt_mvfderiv_div [IsManifold I ∞ M] {g : M → ℝ}
    {W : Π x : M, TangentSpace I x} {x : M}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hW : CMDiff ∞ (T% W)) (hg₀ : g x ≠ 0) :
    MDiffAt (fun y ↦ mvfderiv I g y (W y) / g y) x :=
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  (((hg.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW).mdifferentiable (by simp) x).div
    (hg.mdifferentiable (by simp) x) hg₀

private theorem mvfderiv_div_sq_apply {u g : M → ℝ} {x : M}
    (hu : MDiffAt u x) (hg : MDiffAt g x) (hg₀ : g x ≠ 0) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ u y / g y ^ 2) x v =
      mvfderiv I u x v / g x ^ 2 - 2 * u x * mvfderiv I g x v / g x ^ 3 := by
  have hq := congrArg (fun φ ↦ φ v)
    (hu.hasMFDerivAt.div (hg.pow 2).hasMFDerivAt (pow_ne_zero 2 hg₀)).mfderiv
  have hsq : mvfderiv I (fun y ↦ g y ^ 2) x v = 2 * g x * mvfderiv I g x v := by
    simp only [pow_two, mvfderiv_fun_mul hg hg, add_apply, smul_apply, smul_eq_mul]; ring
  have hdiv : mvfderiv I (fun y ↦ u y / g y ^ 2) x v =
      (1 / g x ^ 2) * mvfderiv I u x v -
        (u x / (g x ^ 2) ^ 2) * mvfderiv I (fun y ↦ g y ^ 2) x v := by
    simp only [mvfderiv_apply_eq_mfderiv_apply]; exact hq
  rw [hdiv, hsq]; field_simp [hg₀]

private theorem mfderiv_swap_apply
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p.swap (mfderiv (I.prod J) (J.prod I) Prod.swap p v) =
      ((tangentSpaceProdEquiv p v).2, (tangentSpaceProdEquiv p v).1) := by
  rw [TauCeti.mfderiv_swap]; simp only [tangentSpaceProdEquiv_apply]; rfl

private theorem mfderiv_swap_symm_fst
    (p : M × N) (u : TangentSpace I p.1) :
    mfderiv (I.prod J) (J.prod I) Prod.swap p ((tangentSpaceProdEquiv p).symm (u, 0)) =
      (tangentSpaceProdEquiv p.swap).symm (0, u) := by
  apply (tangentSpaceProdEquiv p.swap).injective
  rw [mfderiv_swap_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem mfderiv_swap_symm_snd
    (p : M × N) (v : TangentSpace J p.2) :
    mfderiv (I.prod J) (J.prod I) Prod.swap p ((tangentSpaceProdEquiv p).symm (0, v)) =
      (tangentSpaceProdEquiv p.swap).symm (v, 0) := by
  apply (tangentSpaceProdEquiv p.swap).injective
  rw [mfderiv_swap_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem isInvertible_mfderiv_swap (p : M × N) :
    (mfderiv (I.prod J) (J.prod I) Prod.swap p).IsInvertible := by
  refine ⟨((tangentSpaceProdEquiv p).trans (ContinuousLinearEquiv.prodComm ℝ _ _)).trans
    (tangentSpaceProdEquiv p.swap).symm, ?_⟩
  ext v; apply (tangentSpaceProdEquiv p.swap).injective; rw [mfderiv_swap_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply]; rfl

private theorem with_swap_aux [IsManifold I ∞ M] [IsManifold J ∞ N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {f : N → ℝ} {h : M → ℝ}
    (gS : ContMDiffRiemannianMetric (J.prod I) ∞ (F × E)
      (fun q : N × M ↦ TangentSpace (J.prod I) q))
    (hS : ∀ q a b, gS.inner q a b =
      h q.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv q a).1 (tangentSpaceProdEquiv q b).1 +
      f q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q a).2 (tangentSpaceProdEquiv q b).2)
    (hD : IsDoublyWarpedProduct I J f h) (P : Prop)
    (hP : ∀ [RiemannianBundle (fun q : N × M ↦ TangentSpace (J.prod I) q)]
      [IsContMDiffRiemannianBundle (J.prod I) ∞ (F × E)
        (fun q : N × M ↦ TangentSpace (J.prod I) q)],
      IsDoublyWarpedProduct J I h f →
      TauCeti.IsLocalRiemannianIsometry (I.prod J) (J.prod I)
        (Prod.swap : M × N → N × M) → P) : P := by
  let _ : RiemannianBundle (fun q : N × M ↦ TangentSpace (J.prod I) q) :=
    ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (J.prod I) ∞ (F × E)
      (fun q : N × M ↦ TangentSpace (J.prod I) q) := Bundle.instIsContMDiffRiemannianBundle gS
  have hDS : IsDoublyWarpedProduct J I h f := ⟨hS⟩
  refine hP hDS
    ⟨contMDiff_snd.prodMk contMDiff_fst, isInvertible_mfderiv_swap, fun q a b ↦ ?_⟩
  rw [hDS.inner_eq, hD.inner_eq, mfderiv_swap_apply, mfderiv_swap_apply]; exact add_comm _ _

end Helpers

/-! ### Riemann curvature tensor of a doubly warped product -/

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : N → ℝ} {h : M → ℝ}

private theorem IsDoublyWarpedProduct.cov_prodVectorField_smul_horizontal
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiff f) (hh : MDiff h)
    {p : M × N} {a : M → ℝ} {b : N → ℝ} {W : Π x : M, TangentSpace I x}
    (ha : MDiffAt a p.1) (hb : MDiffAt b p.2) (hW : MDiffAt (T% W) p.1)
    (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N)
          ((fun q : M × N ↦ a q.1 * b q.2) • prodVectorField W 0) p v) =
      ((a p.1 * b p.2) • leviCivitaConnection I M W p.1 (tangentSpaceProdEquiv p v).1 +
          (a p.1 * b p.2 * (mvfderiv J f p.2 (tangentSpaceProdEquiv p v).2 / f p.2) +
            mvfderiv I a p.1 (tangentSpaceProdEquiv p v).1 * b p.2 +
            a p.1 * mvfderiv J b p.2 (tangentSpaceProdEquiv p v).2) • W p.1,
        (a p.1 * b p.2 * (mvfderiv I h p.1 (W p.1) / h p.1)) • (tangentSpaceProdEquiv p v).2 -
          (a p.1 * b p.2 *
            (f p.2 / h p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1 (W p.1))) •
            mgradient J f p.2) := by
  have h0N : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) p.2 := mdifferentiableAt_zeroSection ..
  rw [(leviCivitaConnection (I.prod J) (M × N)).covariantDerivative_smul_section_apply
      (mdiffAt_prod_mul ha hb) (mdifferentiableAt_prodVectorField hW h0N) v,
    map_add, map_smul, map_smul,
    hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero (hf p.2) (hh p.1) hW v,
    mvfderiv_comp_fst_mul_comp_snd_apply ha hb v, tangentSpaceProdEquiv_prodVectorField]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_sub, smul_smul, Pi.zero_apply, smul_zero,
    add_zero, tangentSpaceProdEquiv_apply]
  apply Prod.ext <;> module

private theorem IsDoublyWarpedProduct.cov_prodVectorField_smul_vertical
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiff f) (hh : MDiff h)
    {p : M × N} {a : M → ℝ} {b : N → ℝ} {W : Π y : N, TangentSpace J y}
    (ha : MDiffAt a p.1) (hb : MDiffAt b p.2) (hW : MDiffAt (T% W) p.2)
    (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N)
          ((fun q : M × N ↦ a q.1 * b q.2) • prodVectorField 0 W) p v) =
      ((a p.1 * b p.2 * (mvfderiv J f p.2 (W p.2) / f p.2)) • (tangentSpaceProdEquiv p v).1 -
          (a p.1 * b p.2 *
            (h p.1 / f p.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (W p.2))) •
            mgradient I h p.1,
        (a p.1 * b p.2) • leviCivitaConnection J N W p.2 (tangentSpaceProdEquiv p v).2 +
          (a p.1 * b p.2 * (mvfderiv I h p.1 (tangentSpaceProdEquiv p v).1 / h p.1) +
            mvfderiv I a p.1 (tangentSpaceProdEquiv p v).1 * b p.2 +
            a p.1 * mvfderiv J b p.2 (tangentSpaceProdEquiv p v).2) • W p.2) := by
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 := mdifferentiableAt_zeroSection ..
  rw [(leviCivitaConnection (I.prod J) (M × N)).covariantDerivative_smul_section_apply
      (mdiffAt_prod_mul ha hb) (mdifferentiableAt_prodVectorField h0M hW) v,
    map_add, map_smul, map_smul,
    hD.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField (hf p.2) (hh p.1) hW v,
    mvfderiv_comp_fst_mul_comp_snd_apply ha hb v, tangentSpaceProdEquiv_prodVectorField]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_sub, smul_smul, Pi.zero_apply, smul_zero,
    add_zero, tangentSpaceProdEquiv_apply]
  apply Prod.ext <;> module

private theorem IsDoublyWarpedProduct.cov_horizontal_eq
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiff f) (hh : MDiff h)
    {X Y : Π x : M, TangentSpace I x} (hY : MDiff (T% Y)) :
    (fun q : M × N ↦ leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y 0) q
        (prodVectorField X 0 q)) =
      prodVectorField (fun x ↦ leviCivitaConnection I M Y x (X x)) 0 -
        (fun q : M × N ↦ (inner ℝ (X q.1) (Y q.1) / h q.1 ^ 2) * f q.2) •
          prodVectorField 0 (mgradient J f) := by
  funext q; apply (tangentSpaceProdEquiv q).injective
  rw [hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero (hf q.2) (hh q.1)
    (hY q.1)]
  simp only [Pi.sub_apply, Pi.smul_apply', map_sub, map_smul, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, map_zero, zero_div, zero_smul, smul_zero, add_zero, sub_zero, zero_sub,
    Prod.smul_mk, Prod.mk_sub_mk]
  refine Prod.ext rfl ?_
  congr 1; rw [show f q.2 / h q.1 ^ 2 * inner ℝ (X q.1) (Y q.1) =
    inner ℝ (X q.1) (Y q.1) / h q.1 ^ 2 * f q.2 by ring]

private theorem IsDoublyWarpedProduct.cov_mixed_hv_eq
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiff f) (hh : MDiff h)
    {X : Π x : M, TangentSpace I x} {V : Π y : N, TangentSpace J y} (hV : MDiff (T% V)) :
    (fun q : M × N ↦ leviCivitaConnection (I.prod J) (M × N) (prodVectorField 0 V) q
        (prodVectorField X 0 q)) =
      (fun q : M × N ↦ (1 : ℝ) * (mvfderiv J f q.2 (V q.2) / f q.2)) •
          prodVectorField X 0 +
        (fun q : M × N ↦ (mvfderiv I h q.1 (X q.1) / h q.1) * (1 : ℝ)) •
          prodVectorField 0 V := by
  funext q; apply (tangentSpaceProdEquiv q).injective
  rw [hD.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField (hf q.2) (hh q.1)
    (hV q.2)]
  simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, map_zero, inner_zero_left, mul_zero, zero_smul, smul_zero, add_zero, sub_zero,
    zero_add, one_mul, mul_one, Prod.smul_mk, Prod.mk_add_mk]

private theorem IsDoublyWarpedProduct.cov_mixed_vh_eq
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiff f) (hh : MDiff h)
    {X : Π x : M, TangentSpace I x} {V : Π y : N, TangentSpace J y} (hX : MDiff (T% X)) :
    (fun q : M × N ↦ leviCivitaConnection (I.prod J) (M × N) (prodVectorField X 0) q
        (prodVectorField 0 V q)) =
      (fun q : M × N ↦ (1 : ℝ) * (mvfderiv J f q.2 (V q.2) / f q.2)) •
          prodVectorField X 0 +
        (fun q : M × N ↦ (mvfderiv I h q.1 (X q.1) / h q.1) * (1 : ℝ)) •
          prodVectorField 0 V := by
  funext q; apply (tangentSpaceProdEquiv q).injective
  rw [hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero (hf q.2) (hh q.1)
    (hX q.1)]
  simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, map_zero, inner_zero_left, mul_zero, zero_smul, smul_zero, add_zero, sub_zero,
    zero_add, one_mul, mul_one, Prod.smul_mk, Prod.mk_add_mk]

private theorem IsDoublyWarpedProduct.curvatureOperator_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {p : M × N} (hf₀ : f p.2 ≠ 0) (hh₀ : h p.1 ≠ 0)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureOperator
          (prodVectorField X 0) (prodVectorField Y 0) (prodVectorField Z 0) p) =
      ((leviCivitaConnection I M).curvatureOperator X Y Z p.1 -
          (‖mgradient J f p.2‖ ^ 2 / h p.1 ^ 2) •
            (inner ℝ (Y p.1) (Z p.1) • X p.1 - inner ℝ (X p.1) (Z p.1) • Y p.1),
        (f p.2 / h p.1 ^ 2 *
            (inner ℝ (Y p.1) (Z p.1) * (mvfderiv I h p.1 (X p.1) / h p.1) -
              inner ℝ (X p.1) (Z p.1) * (mvfderiv I h p.1 (Y p.1) / h p.1))) •
          mgradient J f p.2) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hfd := hf.mdifferentiable (by simp)
  have hhd := hh.mdifferentiable (by simp)
  have hXd := hX.mdifferentiable (by simp)
  have hYd := hY.mdifferentiable (by simp)
  have hZd := hZ.mdifferentiable (by simp)
  have hgradf : MDiffAt (T% (mgradient J f)) p.2 :=
    mdifferentiable_mgradient (hf.of_le (by simp)) p.2
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 := mdifferentiableAt_zeroSection ..
  have h0N : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) p.2 := mdifferentiableAt_zeroSection ..
  have hstep {U V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
      tangentSpaceProdEquiv p
          (leviCivitaConnection (I.prod J) (M × N)
            (prodVectorField (fun x ↦ leviCivitaConnection I M Z x (V x)) 0 -
              (fun q : M × N ↦ (inner ℝ (V q.1) (Z q.1) / h q.1 ^ 2) * f q.2) •
                prodVectorField 0 (mgradient J f)) p (prodVectorField U 0 p)) =
        (leviCivitaConnection I M (fun x ↦ leviCivitaConnection I M Z x (V x)) p.1 (U p.1) -
            (inner ℝ (V p.1) (Z p.1) / h p.1 ^ 2 * ‖mgradient J f p.2‖ ^ 2) • U p.1,
          (-(f p.2 / h p.1 ^ 2 * inner ℝ (U p.1) (leviCivitaConnection I M Z p.1 (V p.1))) -
            (inner ℝ (V p.1) (Z p.1) / h p.1 ^ 2 * f p.2 * (mvfderiv I h p.1 (U p.1) / h p.1) +
              (mvfderiv I (fun x ↦ inner ℝ (V x) (Z x)) p.1 (U p.1) / h p.1 ^ 2 -
                2 * inner ℝ (V p.1) (Z p.1) * mvfderiv I h p.1 (U p.1) / h p.1 ^ 3) * f p.2)) •
            mgradient J f p.2) := by
    have hVZ : MDiffAt (T% (fun x ↦ leviCivitaConnection I M Z x (V x))) p.1 :=
      ((leviCivitaConnection I M).contMDiff_apply hV hZ).mdifferentiable (by simp) p.1
    have hiVZ : MDiffAt (fun x ↦ inner ℝ (V x) (Z x)) p.1 :=
      mdifferentiableAt_inner (hV.mdifferentiable (by simp) p.1) (hZd p.1)
    have haVZ : MDiffAt (fun x ↦ inner ℝ (V x) (Z x) / h x ^ 2) p.1 :=
      hiVZ.div ((hhd p.1).pow 2) (pow_ne_zero 2 hh₀)
    rw [(leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv.sub
        (mdifferentiableAt_prodVectorField hVZ h0N)
        ((mdiffAt_prod_mul haVZ (hfd p.2)).smul_section
          (mdifferentiableAt_prodVectorField h0M hgradf)),
      sub_apply, map_sub,
      hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero (hfd p.2) (hhd p.1) hVZ,
      hD.cov_prodVectorField_smul_vertical hfd hhd haVZ (hfd p.2) hgradf,
      mvfderiv_div_sq_apply hiVZ (hhd p.1) hh₀]
    have hdf : mvfderiv J f p.2 (mgradient J f p.2) = ‖mgradient J f p.2‖ ^ 2 := by
      rw [← inner_mgradient, real_inner_self_eq_norm_sq]
    simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
      smul_zero, inner_zero_left, mul_zero, add_zero, zero_add, sub_zero, zero_sub, hdf,
      Prod.mk_sub_mk]
    apply Prod.ext
    · rw [show inner ℝ (V p.1) (Z p.1) / h p.1 ^ 2 * f p.2 *
          (‖mgradient J f p.2‖ ^ 2 / f p.2) =
          inner ℝ (V p.1) (Z p.1) / h p.1 ^ 2 * ‖mgradient J f p.2‖ ^ 2 by field_simp [hf₀]]
    · module
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (torsion_eq_zero_iff (leviCivitaConnection I M)).1
    (torsion_leviCivitaConnection_eq_zero I) (hXd p.1) (hYd p.1)
  rw [curvatureOperator_apply, hD.cov_horizontal_eq hfd hhd hZd, hD.cov_horizontal_eq hfd hhd hZd,
    mlieBracket_prodVectorField (hXd p.1) (hYd p.1) h0N h0N, mlieBracket_self]
  simp only [map_sub]
  rw [hstep hY, hstep hX,
    hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      (hfd p.2) (hhd p.1) (hZd p.1)]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
    smul_zero, add_zero, zero_sub, Prod.mk_sub_mk, curvatureOperator_apply]
  apply Prod.ext
  · simp only [smul_sub, smul_smul]; module
  · rw [hm.mvfderiv_inner_eq X (hYd p.1) (hZd p.1), hm.mvfderiv_inner_eq Y (hXd p.1) (hZd p.1),
      ← ht, inner_sub_left]
    simp only [real_inner_comm (Z p.1), sub_neg_eq_add, ← sub_smul, ← add_smul]
    congr 1; field_simp [hh₀]; ring

private theorem IsDoublyWarpedProduct.curvatureOperator_horizontal_horizontal_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {p : M × N} (hf₀ : f p.2 ≠ 0) (hh₀ : h p.1 ≠ 0)
    {X Y : Π x : M, TangentSpace I x} {V : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hV : CMDiff ∞ (T% V)) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureOperator
          (prodVectorField X 0) (prodVectorField Y 0) (prodVectorField 0 V) p) =
      ((mvfderiv J f p.2 (V p.2) / f p.2) •
          ((mvfderiv I h p.1 (Y p.1) / h p.1) • X p.1 -
            (mvfderiv I h p.1 (X p.1) / h p.1) • Y p.1),
        0) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 := mdifferentiableAt_zeroSection ..
  have h0N : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) p.2 := mdifferentiableAt_zeroSection ..
  let bV : N → ℝ := fun y ↦ mvfderiv J f y (V y) / f y
  have hbV : MDiffAt bV p.2 := mdiffAt_mvfderiv_div hf hV hf₀
  have hstep {U W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) :
      tangentSpaceProdEquiv p
          (leviCivitaConnection (I.prod J) (M × N)
            ((fun q : M × N ↦ (1 : ℝ) * bV q.2) • prodVectorField W 0 +
              (fun q : M × N ↦ (mvfderiv I h q.1 (W q.1) / h q.1) * (1 : ℝ)) •
                prodVectorField 0 V) p (prodVectorField U 0 p)) =
        (bV p.2 • leviCivitaConnection I M W p.1 (U p.1) +
            (mvfderiv I h p.1 (W p.1) / h p.1 * bV p.2) • U p.1,
          (mvfderiv I h p.1 (W p.1) / h p.1 * (mvfderiv I h p.1 (U p.1) / h p.1) +
            mvfderiv I (fun x ↦ mvfderiv I h x (W x) / h x) p.1 (U p.1)) • V p.2 -
            (bV p.2 * (f p.2 / h p.1 ^ 2 * inner ℝ (U p.1) (W p.1))) • mgradient J f p.2) := by
    have hWd := hW.mdifferentiable (by simp) p.1
    have haW := mdiffAt_mvfderiv_div hh hW hh₀
    rw [(leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv.add
        ((mdiffAt_prod_mul mdifferentiableAt_const hbV).smul_section
          (mdifferentiableAt_prodVectorField hWd h0N))
        ((mdiffAt_prod_mul haW mdifferentiableAt_const).smul_section
          (mdifferentiableAt_prodVectorField h0M (hV.mdifferentiable (by simp) p.2))),
      add_apply, map_add,
      hD.cov_prodVectorField_smul_horizontal (hf.mdifferentiable (by simp))
        (hh.mdifferentiable (by simp)) mdifferentiableAt_const hbV hWd,
      hD.cov_prodVectorField_smul_vertical (hf.mdifferentiable (by simp))
        (hh.mdifferentiable (by simp)) haW mdifferentiableAt_const
        (hV.mdifferentiable (by simp) p.2)]
    simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
      smul_zero, inner_zero_left, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero,
      zero_sub, mvfderiv_const, zero_apply, Prod.mk_add_mk]
    apply Prod.ext <;> module
  have ht := (torsion_eq_zero_iff (leviCivitaConnection I M)).1
    (torsion_leviCivitaConnection_eq_zero I)
    (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  have hclosed := TauCeti.mvfderiv_div_mvfderiv_sub_eq_mlieBracket (hh p.1) (by simp)
    (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1) hh₀
  rw [curvatureOperator_apply,
    hD.cov_mixed_hv_eq (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))
      (hV.mdifferentiable (by simp)),
    hD.cov_mixed_hv_eq (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))
      (hV.mdifferentiable (by simp)),
    mlieBracket_prodVectorField (hX.mdifferentiable (by simp) p.1)
      (hY.mdifferentiable (by simp) p.1) h0N h0N, mlieBracket_self]
  simp only [map_sub]
  rw [hstep hY, hstep hX,
    hD.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField
      (hf.mdifferentiable (by simp) p.2) (hh.mdifferentiable (by simp) p.1)
      (hV.mdifferentiable (by simp) p.2)]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, inner_zero_left,
    mul_zero, zero_smul, sub_zero, zero_add, Prod.mk_sub_mk]
  apply Prod.ext
  · rw [← ht, smul_sub, sub_sub_sub_comm]; simp only [bV, smul_sub, smul_smul]; module
  · dsimp only
    rw [real_inner_comm (Y p.1) (X p.1), sub_sub_sub_comm, sub_self, sub_zero, ← sub_smul,
      ← sub_smul, show (mvfderiv I h p.1 (Y p.1) / h p.1 * (mvfderiv I h p.1 (X p.1) / h p.1) +
        mvfderiv I (fun x ↦ mvfderiv I h x (Y x) / h x) p.1 (X p.1) -
        (mvfderiv I h p.1 (X p.1) / h p.1 * (mvfderiv I h p.1 (Y p.1) / h p.1) +
          mvfderiv I (fun x ↦ mvfderiv I h x (X x) / h x) p.1 (Y p.1)) -
        mvfderiv I h p.1 (mlieBracket I X Y p.1) / h p.1 : ℝ) = 0 by linear_combination hclosed,
      zero_smul]

private theorem IsDoublyWarpedProduct.curvatureOperator_horizontal_vertical_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {p : M × N} (hf₀ : f p.2 ≠ 0) (hh₀ : h p.1 ≠ 0)
    {X Y : Π x : M, TangentSpace I x} {V : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hV : CMDiff ∞ (T% V)) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureOperator
          (prodVectorField X 0) (prodVectorField 0 V) (prodVectorField Y 0) p) =
      ((mvfderiv J f p.2 (V p.2) / f p.2) •
          ((mvfderiv I h p.1 (Y p.1) / h p.1) • X p.1 -
            (inner ℝ (X p.1) (Y p.1) / h p.1) • mgradient I h p.1),
        (hessian I h p.1 (X p.1) (Y p.1) / h p.1) • V p.2 +
          (f p.2 / h p.1 ^ 2 * inner ℝ (X p.1) (Y p.1)) •
            leviCivitaConnection J N (mgradient J f) p.2 (V p.2)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hgradf : MDiffAt (T% (mgradient J f)) p.2 :=
    mdifferentiable_mgradient (hf.of_le (by simp)) p.2
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 := mdifferentiableAt_zeroSection ..
  have h0N : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) p.2 := mdifferentiableAt_zeroSection ..
  have hXY : MDiffAt (T% (fun x ↦ leviCivitaConnection I M Y x (X x))) p.1 :=
    ((leviCivitaConnection I M).contMDiff_apply hX hY).mdifferentiable (by simp) p.1
  have haXY : MDiffAt (fun x ↦ inner ℝ (X x) (Y x) / h x ^ 2) p.1 :=
    (mdifferentiableAt_inner (hX.mdifferentiable (by simp) p.1)
      (hY.mdifferentiable (by simp) p.1)).div ((hh.mdifferentiable (by simp) p.1).pow 2)
        (pow_ne_zero 2 hh₀)
  have hhess := hessian_div_eq_mvfderiv_add (I := I) (hh.contMDiffAt.of_le (by simp))
    (x := p.1) (hY.mdifferentiable (by simp) p.1) hh₀ X
  rw [curvatureOperator_apply,
    hD.cov_mixed_vh_eq (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))
      (hY.mdifferentiable (by simp)),
    hD.cov_horizontal_eq (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))
      (hY.mdifferentiable (by simp)),
    mlieBracket_prodVectorField_horizontal_vertical (hX.mdifferentiable (by simp) p.1)
      (hV.mdifferentiable (by simp) p.2), map_zero, sub_zero,
    (leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv.add
      ((mdiffAt_prod_mul mdifferentiableAt_const (mdiffAt_mvfderiv_div hf hV hf₀)).smul_section
        (mdifferentiableAt_prodVectorField (hY.mdifferentiable (by simp) p.1) h0N))
      ((mdiffAt_prod_mul (mdiffAt_mvfderiv_div hh hY hh₀) mdifferentiableAt_const).smul_section
        (mdifferentiableAt_prodVectorField h0M (hV.mdifferentiable (by simp) p.2))),
    (leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv.sub
      (mdifferentiableAt_prodVectorField hXY h0N)
      ((mdiffAt_prod_mul haXY (hf.mdifferentiable (by simp) p.2)).smul_section
        (mdifferentiableAt_prodVectorField h0M hgradf))]
  simp only [add_apply, sub_apply, map_add, map_sub]
  rw [hD.cov_prodVectorField_smul_horizontal (hf.mdifferentiable (by simp))
      (hh.mdifferentiable (by simp)) mdifferentiableAt_const (mdiffAt_mvfderiv_div hf hV hf₀)
      (hY.mdifferentiable (by simp) p.1),
    hD.cov_prodVectorField_smul_vertical (hf.mdifferentiable (by simp))
      (hh.mdifferentiable (by simp)) (mdiffAt_mvfderiv_div hh hY hh₀) mdifferentiableAt_const
      (hV.mdifferentiable (by simp) p.2),
    hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      (hf.mdifferentiable (by simp) p.2) (hh.mdifferentiable (by simp) p.1) hXY,
    hD.cov_prodVectorField_smul_vertical (hf.mdifferentiable (by simp))
      (hh.mdifferentiable (by simp)) haXY (hf.mdifferentiable (by simp) p.2) hgradf]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
    smul_zero, inner_zero_left, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero,
    zero_sub, mvfderiv_const, zero_apply, Prod.mk_add_mk, Prod.mk_sub_mk, inner_mgradient_right]
  apply Prod.ext
  · rw [show inner ℝ (X p.1) (Y p.1) / h p.1 ^ 2 * f p.2 *
        (h p.1 / f p.2 ^ 2 * mvfderiv J f p.2 (V p.2)) =
        mvfderiv J f p.2 (V p.2) / f p.2 * (inner ℝ (X p.1) (Y p.1) / h p.1) by
          field_simp [hf₀, hh₀]]
    simp only [smul_sub, smul_smul]; module
  · rw [show inner ℝ (X p.1) (Y p.1) / h p.1 ^ 2 * f p.2 =
        f p.2 / h p.1 ^ 2 * inner ℝ (X p.1) (Y p.1) by ring,
      show mvfderiv J f p.2 (V p.2) / f p.2 * (f p.2 / h p.1 ^ 2 * inner ℝ (X p.1) (Y p.1)) =
        inner ℝ (X p.1) (Y p.1) / h p.1 ^ 2 * mvfderiv J f p.2 (V p.2) by field_simp [hf₀],
      ← hhess]
    simp only [add_smul, sub_smul]; module

variable [T2Space M] [T2Space N]

/-- **Horizontal-horizontal-horizontal curvature** of a doubly warped product `M_f ×_h N`:
`R((u, 0), (v, 0)) (w, 0)` has horizontal part
`R_M(u, v) w - (‖grad_N f‖² / h²) (⟪v, w⟫ u - ⟪u, w⟫ v)` and vertical part
`(f / h²) (⟪v, w⟫ (dh(u) / h) - ⟪u, w⟫ (dh(v) / h)) grad_N f`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v w : TangentSpace I p.1) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (v, 0))
          ((tangentSpaceProdEquiv p).symm (w, 0))) =
      ((leviCivitaConnection I M).curvatureTensor p.1 u v w -
          (‖mgradient J f p.2‖ ^ 2 / h p.1 ^ 2) • (inner ℝ v w • u - inner ℝ u w • v),
        (f p.2 / h p.1 ^ 2 *
            (inner ℝ v w * (mvfderiv I h p.1 u / h p.1) -
              inner ℝ u w * (mvfderiv I h p.1 v / h p.1))) •
          mgradient J f p.2) := by
  rcases eq_or_ne (f p.2) 0 with hf₀ | hf₀
  · have hsub := hD.eq_zero_of_left_warping_eq_zero hf₀
    rw [hsub u, hsub v, hsub w]
    simp only [Prod.mk_zero_zero, map_zero, inner_zero_left, zero_smul, smul_zero, sub_self,
      mul_zero, zero_div]
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have h0N : CMDiff ∞ (T% (0 : Π y : N, TangentSpace J y)) :=
    contMDiff_zeroSection ℝ (TangentSpace J)
  rw [symm_mk_zero_eq_prodVectorField, symm_mk_zero_eq_prodVectorField,
    symm_mk_zero_eq_prodVectorField, curvatureTensor_apply _ p
      (contMDiff_prodVectorField hX h0N) (contMDiff_prodVectorField hY h0N)
      (contMDiff_prodVectorField hZ h0N), curvatureTensor_apply _ p.1 hX hY hZ]
  rcases eq_or_ne (h p.1) 0 with hh₀ | hh₀
  · have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
    have hsub := hD.eq_zero_of_right_warping_eq_zero hh₀
    have : Subsingleton (TangentSpace J p.2) := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
    have hdim : Module.finrank ℝ F = 0 := by
      rw [← TauCeti.finrank_tangentSpace (I := J) p.2]; exact Module.finrank_zero_of_subsingleton
    have hcov (A B : Π x : M, TangentSpace I x) (hB : CMDiff ∞ (T% B)) :
        (fun q : M × N ↦ leviCivitaConnection (I.prod J) (M × N) (prodVectorField B 0) q
            (prodVectorField A 0 q)) =
          prodVectorField (fun x ↦ leviCivitaConnection I M B x (A x)) 0 := by
      funext q; apply (tangentSpaceProdEquiv q).injective
      rw [hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
        (hf.mdifferentiable (by simp) q.2) (hh.mdifferentiable (by simp) q.1)
        (hB.mdifferentiable (by simp) q.1)]
      have : Subsingleton (TangentSpace J q.2) :=
        Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hdim])
      simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div,
        zero_smul, add_zero, Prod.mk.injEq, true_and]
      exact Subsingleton.elim _ _
    rw [curvatureOperator_apply, hcov Y Z hZ, hcov X Z hZ,
      congrFun (hcov X _ ((leviCivitaConnection I M).contMDiff_apply hY hZ)) p,
      congrFun (hcov Y _ ((leviCivitaConnection I M).contMDiff_apply hX hZ)) p,
      mlieBracket_prodVectorField (hX.mdifferentiable (by simp) p.1)
        (hY.mdifferentiable (by simp) p.1) (h0N.mdifferentiable (by simp) p.2)
        (h0N.mdifferentiable (by simp) p.2), mlieBracket_self,
      congrFun (hcov (mlieBracket I X Y) Z hZ) p, curvatureOperator_apply]
    simp only [map_sub, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, Prod.mk_sub_mk,
      sub_self, hsub (mgradient J f p.2), norm_zero, zero_pow two_ne_zero, zero_div, zero_smul,
      smul_zero, sub_zero]
  · exact hD.curvatureOperator_horizontal hf hh hf₀ hh₀ hX hY hZ

/-- **Horizontal-horizontal-vertical curvature** of a doubly warped product `M_f ×_h N`:
`R((u, 0), (v, 0)) (0, w) = ((df(w) / f) ((dh(v) / h) u - (dh(u) / h) v), 0)`.
Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal_horizontal_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v : TangentSpace I p.1) (w : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (v, 0))
          ((tangentSpaceProdEquiv p).symm (0, w))) =
      ((mvfderiv J f p.2 w / f p.2) •
          ((mvfderiv I h p.1 v / h p.1) • u - (mvfderiv I h p.1 u / h p.1) • v),
        0) := by
  rcases eq_or_ne (f p.2) 0 with hf₀ | hf₀
  · have hsub := hD.eq_zero_of_left_warping_eq_zero hf₀
    rw [hsub u, hsub v]
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, smul_zero, sub_self]
  rcases eq_or_ne (h p.1) 0 with hh₀ | hh₀
  · rw [hD.eq_zero_of_right_warping_eq_zero hh₀ w]
    simp only [Prod.mk_zero_zero, map_zero, zero_div, zero_smul]
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq J F ∞ w
  have h0M : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  have h0N : CMDiff ∞ (T% (0 : Π y : N, TangentSpace J y)) :=
    contMDiff_zeroSection ℝ (TangentSpace J)
  rw [symm_mk_zero_eq_prodVectorField, symm_mk_zero_eq_prodVectorField,
    symm_zero_mk_eq_prodVectorField, curvatureTensor_apply _ p
      (contMDiff_prodVectorField hX h0N) (contMDiff_prodVectorField hY h0N)
      (contMDiff_prodVectorField h0M hV)]
  exact hD.curvatureOperator_horizontal_horizontal_vertical hf hh hf₀ hh₀ hX hY hV

/-- **Horizontal-vertical-horizontal curvature** of a doubly warped product `M_f ×_h N`:
`R((u, 0), (0, v)) (w, 0)` has horizontal part
`(df(v) / f) ((dh(w) / h) u - (⟪u, w⟫ / h) grad_M h)` and vertical part
`(Hess_M h(u, w) / h) v + (f / h²) ⟪u, w⟫ ∇^N_v (grad_N f)`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u w : TangentSpace I p.1) (v : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (w, 0))) =
      ((mvfderiv J f p.2 v / f p.2) •
          ((mvfderiv I h p.1 w / h p.1) • u - (inner ℝ u w / h p.1) • mgradient I h p.1),
        (hessian I h p.1 u w / h p.1) • v +
          (f p.2 / h p.1 ^ 2 * inner ℝ u w) •
            leviCivitaConnection J N (mgradient J f) p.2 v) := by
  rcases eq_or_ne (f p.2) 0 with hf₀ | hf₀
  · have hsub := hD.eq_zero_of_left_warping_eq_zero hf₀
    rw [hsub u, hsub w]
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, hessian_zero_left, zero_div,
      zero_smul, inner_zero_left, mul_zero, smul_zero, sub_self, add_zero]
  rcases eq_or_ne (h p.1) 0 with hh₀ | hh₀
  · rw [hD.eq_zero_of_right_warping_eq_zero hh₀ v]
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, zero_div, zero_smul, smul_zero,
      add_zero]
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq J F ∞ v
  have h0M : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  have h0N : CMDiff ∞ (T% (0 : Π y : N, TangentSpace J y)) :=
    contMDiff_zeroSection ℝ (TangentSpace J)
  rw [symm_mk_zero_eq_prodVectorField, symm_zero_mk_eq_prodVectorField,
    symm_mk_zero_eq_prodVectorField, curvatureTensor_apply _ p
      (contMDiff_prodVectorField hX h0N) (contMDiff_prodVectorField h0M hV)
      (contMDiff_prodVectorField hY h0N)]
  exact hD.curvatureOperator_horizontal_vertical_horizontal hf hh hf₀ hh₀ hX hY hV

/-! ### Factor-swap symmetry via `Prod.swap` -/

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [T2Space M] [T2Space N] in
private theorem IsDoublyWarpedProduct.with_swap
    (hD : IsDoublyWarpedProduct I J f h) (P : Prop)
    (hP : ∀ [RiemannianBundle (fun q : N × M ↦ TangentSpace (J.prod I) q)]
      [IsContMDiffRiemannianBundle (J.prod I) ∞ (F × E)
        (fun q : N × M ↦ TangentSpace (J.prod I) q)],
      IsDoublyWarpedProduct J I h f →
      TauCeti.IsLocalRiemannianIsometry (I.prod J) (J.prod I)
        (Prod.swap : M × N → N × M) → P) : P := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I.prod J) (n := ∞) (F := E × F) (V := fun q : M × N ↦ TangentSpace (I.prod J) q)
  let gS := gM.pullback Prod.swap (contMDiff_snd.prodMk contMDiff_fst)
    (fun q ↦ (isInvertible_mfderiv_swap (I := J) (J := I) q).injective)
  refine with_swap_aux gS (fun q a b ↦ ?_) hD P hP
  rw [ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  change inner ℝ (mfderiv (J.prod I) (I.prod J) Prod.swap q a)
    (mfderiv (J.prod I) (I.prod J) Prod.swap q b) = _
  rw [hD.inner_eq, mfderiv_swap_apply, mfderiv_swap_apply]; exact add_comm _ _

/-- **Vertical-vertical-vertical curvature** of a doubly warped product `M_f ×_h N`:
`R((0, u), (0, v)) (0, w)` has horizontal part
`(h / f²) (⟪v, w⟫ (df(u) / f) - ⟪u, w⟫ (df(v) / f)) grad_M h` and vertical part
`R_N(u, v) w - (‖grad_M h‖² / f²) (⟪v, w⟫ u - ⟪u, w⟫ v)`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v w : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u))
          ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (0, w))) =
      ((h p.1 / f p.2 ^ 2 *
            (inner ℝ v w * (mvfderiv J f p.2 u / f p.2) -
              inner ℝ u w * (mvfderiv J f p.2 v / f p.2))) •
          mgradient I h p.1,
        (leviCivitaConnection J N).curvatureTensor p.2 u v w -
          (‖mgradient I h p.1‖ ^ 2 / f p.2 ^ 2) •
            (inner ℝ v w • u - inner ℝ u w • v)) :=
  hD.with_swap _ fun hDS hiso ↦ by
    have hnat := congrArg (tangentSpaceProdEquiv p.swap) (hiso.mfderiv_curvatureTensor p
      ((tangentSpaceProdEquiv p).symm (0, u)) ((tangentSpaceProdEquiv p).symm (0, v))
      ((tangentSpaceProdEquiv p).symm (0, w)))
    rw [mfderiv_swap_apply, mfderiv_swap_symm_snd, mfderiv_swap_symm_snd, mfderiv_swap_symm_snd,
      hDS.tangentSpaceProdEquiv_curvatureTensor_horizontal hh hf p.swap u v w] at hnat
    exact congrArg Prod.swap hnat

/-- **Vertical-vertical-horizontal curvature** of a doubly warped product `M_f ×_h N`:
`R((0, v), (0, w)) (u, 0) = (0, (dh(u) / h) ((df(w) / f) v - (df(v) / f) w))`.
Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_vertical_vertical_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (v w : TangentSpace J p.2) (u : TangentSpace I p.1) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (0, w))
          ((tangentSpaceProdEquiv p).symm (u, 0))) =
      (0,
        (mvfderiv I h p.1 u / h p.1) •
          ((mvfderiv J f p.2 w / f p.2) • v - (mvfderiv J f p.2 v / f p.2) • w)) :=
  hD.with_swap _ fun hDS hiso ↦ by
    have hnat := congrArg (tangentSpaceProdEquiv p.swap) (hiso.mfderiv_curvatureTensor p
      ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (0, w))
      ((tangentSpaceProdEquiv p).symm (u, 0)))
    rw [mfderiv_swap_apply, mfderiv_swap_symm_snd, mfderiv_swap_symm_snd, mfderiv_swap_symm_fst,
      hDS.tangentSpaceProdEquiv_curvatureTensor_horizontal_horizontal_vertical hh hf p.swap v w u]
      at hnat
    exact congrArg Prod.swap hnat

/-- **Horizontal-vertical-vertical curvature** of a doubly warped product `M_f ×_h N`:
`R((u, 0), (0, v)) (0, w)` has horizontal part
`-((Hess_N f(v, w) / f) u + (h / f²) ⟪v, w⟫ ∇^M_u (grad_M h))` and vertical part
`-(dh(u) / h) ((df(w) / f) v - (⟪v, w⟫ / f) grad_N f)`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u : TangentSpace I p.1) (v w : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (0, w))) =
      (-((hessian J f p.2 v w / f p.2) • u +
          (h p.1 / f p.2 ^ 2 * inner ℝ v w) •
            leviCivitaConnection I M (mgradient I h) p.1 u),
        -((mvfderiv I h p.1 u / h p.1) •
            ((mvfderiv J f p.2 w / f p.2) • v -
              (inner ℝ v w / f p.2) • mgradient J f p.2))) := by
  rw [curvatureTensor_antisymm, LinearMap.neg_apply, map_neg]
  refine hD.with_swap _ fun hDS hiso ↦ ?_
  have hnat := congrArg (tangentSpaceProdEquiv p.swap) (hiso.mfderiv_curvatureTensor p
    ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (u, 0))
    ((tangentSpaceProdEquiv p).symm (0, w)))
  rw [mfderiv_swap_apply, mfderiv_swap_symm_snd, mfderiv_swap_symm_fst, mfderiv_swap_symm_snd,
    hDS.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal hh hf p.swap v w u]
    at hnat
  exact congrArg (fun x ↦ -x.swap) hnat

/-! ### Ricci tensor of a doubly warped product -/

/-- **Horizontal Ricci block** of a doubly warped product `M_f ×_h N`:
`Ric((u, 0), (v, 0)) = Ric_M(u, v) - (dim N / h) Hess_M h(u, v)`
`- ((f Δ_N f + (dim M - 1) ‖grad_N f‖²) / h²) ⟪u, v⟫`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.ricciTensor_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0)) =
      (leviCivitaConnection I M).ricciTensor p.1 u v -
        (Module.finrank ℝ F : ℝ) / h p.1 * hessian I h p.1 u v -
        ((f p.2 * laplaceBeltrami J f p.2 +
          ((Module.finrank ℝ E : ℝ) - 1) * ‖mgradient J f p.2‖ ^ 2) / h p.1 ^ 2) *
          inner ℝ u v := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I p.1) with hb
  set c := stdOrthonormalBasis ℝ (TangentSpace J p.2) with hc
  have hv (w : TangentSpace J p.2) :
      (tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, w))
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (v, 0)))).2 =
        -(hessian I h p.1 u v / h p.1) • w -
          (f p.2 / h p.1 ^ 2 * inner ℝ u v) •
            leviCivitaConnection J N (mgradient J f) p.2 w := by
    rw [curvatureTensor_antisymm, LinearMap.neg_apply, map_neg,
      hD.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal hf hh p u v w]
    simp only [Prod.snd_neg, neg_add, ← neg_smul, sub_eq_add_neg]
  rw [ricciTensor_eq_sum_factor_basis, ricciTensor_eq_sum_inner _ p.1 b,
    laplaceBeltrami_eq_sum_hessian J f p.2 c]
  simp only [← hb, ← hc, hD.tangentSpaceProdEquiv_curvatureTensor_horizontal hf hh p, hv,
    inner_sub_right, real_inner_smul_right, b.inner_eq_one, c.inner_eq_one, mul_one,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  have hs₁ : ∑ i, inner ℝ (b i) v * inner ℝ (b i) u = inner ℝ u v := by
    simpa only [real_inner_comm v] using b.sum_inner_mul_inner v u
  have hs₂ : ∑ j, inner ℝ (c j) (leviCivitaConnection J N (mgradient J f) p.2 (c j)) =
      ∑ j, hessian J f p.2 (c j) (c j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hessian_def, real_inner_comm]
  rw [hs₁, hs₂]; ring

/-- **Vertical Ricci block** of a doubly warped product `M_f ×_h N`:
`Ric((0, u), (0, v)) = Ric_N(u, v) - (dim M / f) Hess_N f(u, v)`
`- ((h Δ_M h + (dim N - 1) ‖grad_M h‖²) / f²) ⟪u, v⟫`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.ricciTensor_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v : TangentSpace J p.2) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      (leviCivitaConnection J N).ricciTensor p.2 u v -
        (Module.finrank ℝ E : ℝ) / f p.2 * hessian J f p.2 u v -
        ((h p.1 * laplaceBeltrami I h p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I h p.1‖ ^ 2) / f p.2 ^ 2) *
          inner ℝ u v :=
  hD.with_swap _ fun hDS hiso ↦ by
    rw [← hiso.ricciTensor_mfderiv p, mfderiv_swap_symm_snd, mfderiv_swap_symm_snd,
      hDS.ricciTensor_horizontal hh hf p.swap u v]; rfl

/-- **Mixed horizontal-vertical Ricci block** of a doubly warped product `M_f ×_h N`:
`Ric((u, 0), (0, v)) = (dim M + dim N - 2) (dh(u) / h) (df(v) / f)`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.ricciTensor_horizontal_vertical
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u : TangentSpace I p.1) (v : TangentSpace J p.2) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ) - 2) *
        (mvfderiv I h p.1 u / h p.1) * (mvfderiv J f p.2 v / f p.2) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I p.1) with hb
  set c := stdOrthonormalBasis ℝ (TangentSpace J p.2) with hc
  have hv (w : TangentSpace J p.2) :
      (tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, w))
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v)))).2 =
        (mvfderiv I h p.1 u / h p.1) •
          ((mvfderiv J f p.2 v / f p.2) • w - (inner ℝ w v / f p.2) • mgradient J f p.2) := by
    rw [curvatureTensor_antisymm, LinearMap.neg_apply, map_neg,
      hD.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_vertical hf hh p u w v]
    simp only [Prod.snd_neg, neg_neg]
  rw [ricciTensor_eq_sum_factor_basis]
  simp only [← hb, ← hc,
    hD.tangentSpaceProdEquiv_curvatureTensor_horizontal_horizontal_vertical hf hh p, hv,
    inner_sub_right, real_inner_smul_right, b.inner_eq_one, c.inner_eq_one, mul_one,
    inner_mgradient_right, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  have hs₁ : ∑ i, mvfderiv I h p.1 (b i) / h p.1 * inner ℝ (b i) u =
      mvfderiv I h p.1 u / h p.1 := by
    have hsum : ∑ i, inner ℝ (b i) (mgradient I h p.1) * inner ℝ (b i) u =
        inner ℝ (mgradient I h p.1) u := by
      simpa only [real_inner_comm (mgradient I h p.1)] using
        b.sum_inner_mul_inner (mgradient I h p.1) u
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← inner_mgradient_right, hsum,
      inner_mgradient]
  have hs₂ : ∑ j, inner ℝ (c j) v / f p.2 * mvfderiv J f p.2 (c j) =
      mvfderiv J f p.2 v / f p.2 := by
    have hsum : ∑ j, inner ℝ (c j) v * inner ℝ (c j) (mgradient J f p.2) =
        inner ℝ (mgradient J f p.2) v := by
      simpa only [real_inner_comm v] using c.sum_inner_mul_inner v (mgradient J f p.2)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← inner_mgradient_right, hsum,
      inner_mgradient]
  rw [hs₁, hs₂]; ring

/-- **Mixed vertical-horizontal Ricci block** of a doubly warped product `M_f ×_h N`:
`Ric((0, u), (v, 0)) = (dim M + dim N - 2) (dh(v) / h) (df(u) / f)`. Holds unconditionally. -/
theorem IsDoublyWarpedProduct.ricciTensor_vertical_horizontal
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u : TangentSpace J p.2) (v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (v, 0)) =
      ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ) - 2) *
        (mvfderiv I h p.1 v / h p.1) * (mvfderiv J f p.2 u / f p.2) := by
  rw [CovariantDerivative.IsMetricCompatible.ricciTensor_comm
    (leviCivitaConnection (I.prod J) (M × N))
    (isMetricCompatible_leviCivitaConnection (I.prod J))
    (torsion_leviCivitaConnection_eq_zero (I.prod J))]
  exact hD.ricciTensor_horizontal_vertical hf hh p v u

/-- **Full Ricci tensor formula** of a doubly warped product `M_f ×_h N` on arbitrary tangent
vectors `u, v`, assembling the horizontal, vertical, and both mixed blocks. Holds
unconditionally. -/
theorem IsDoublyWarpedProduct.ricciTensor_eq
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p u v =
      (leviCivitaConnection I M).ricciTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 -
        (Module.finrank ℝ F : ℝ) / h p.1 *
          hessian I h p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 -
        ((f p.2 * laplaceBeltrami J f p.2 +
          ((Module.finrank ℝ E : ℝ) - 1) * ‖mgradient J f p.2‖ ^ 2) / h p.1 ^ 2) *
          inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
      ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ) - 2) *
        ((mvfderiv I h p.1 (tangentSpaceProdEquiv p u).1 / h p.1) *
            (mvfderiv J f p.2 (tangentSpaceProdEquiv p v).2 / f p.2) +
          (mvfderiv I h p.1 (tangentSpaceProdEquiv p v).1 / h p.1) *
            (mvfderiv J f p.2 (tangentSpaceProdEquiv p u).2 / f p.2)) +
      (leviCivitaConnection J N).ricciTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 -
        (Module.finrank ℝ E : ℝ) / f p.2 *
          hessian J f p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 -
        ((h p.1 * laplaceBeltrami I h p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I h p.1‖ ^ 2) / f p.2 ^ 2) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  have hsplit (w : TangentSpace (I.prod J) p) :
      w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := by rw [← map_add]; simp
  conv_lhs => rw [hsplit u, hsplit v]
  simp only [map_add, LinearMap.add_apply, e,
    hD.ricciTensor_horizontal hf hh p, hD.ricciTensor_vertical hf hh p,
    hD.ricciTensor_horizontal_vertical hf hh p, hD.ricciTensor_vertical_horizontal hf hh p]
  ring

/-! ### Scalar curvature of a doubly warped product -/

/-- **Scalar curvature of a doubly warped product** `M_f ×_h N` at a point `p = (x, y)` where
`f p.2 ≠ 0` and `h p.1 ≠ 0`, expressed in terms of the unscaled factor curvatures, Laplacians
(`Δ = div ∘ grad`), and gradients of `f` and `h`. -/
theorem IsDoublyWarpedProduct.scalarCurvature
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (p : M × N) (hf₀ : f p.2 ≠ 0) (hh₀ : h p.1 ≠ 0) :
    (leviCivitaConnection (I.prod J) (M × N)).scalarCurvature p =
      (leviCivitaConnection I M).scalarCurvature p.1 / f p.2 ^ 2 +
        (leviCivitaConnection J N).scalarCurvature p.2 / h p.1 ^ 2 -
        2 * (Module.finrank ℝ E : ℝ) * laplaceBeltrami J f p.2 / (h p.1 ^ 2 * f p.2) -
        2 * (Module.finrank ℝ F : ℝ) * laplaceBeltrami I h p.1 / (f p.2 ^ 2 * h p.1) -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
          ‖mgradient J f p.2‖ ^ 2 / (h p.1 ^ 2 * f p.2 ^ 2) -
        (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1) *
          ‖mgradient I h p.1‖ ^ 2 / (f p.2 ^ 2 * h p.1 ^ 2) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let c := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  let B := (b.prod c).map (hD.tangentSpaceProdLinearIsometryEquiv p hf₀ hh₀).symm
  have hB₁ (i) : B (Sum.inl i) = (tangentSpaceProdEquiv p).symm ((f p.2)⁻¹ • b i, 0) := by
    simp only [B, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply,
      IsDoublyWarpedProduct.tangentSpaceProdLinearIsometryEquiv_symm_apply, smul_zero]
  have hB₂ (j) : B (Sum.inr j) = (tangentSpaceProdEquiv p).symm (0, (h p.1)⁻¹ • c j) := by
    simp only [B, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply,
      IsDoublyWarpedProduct.tangentSpaceProdLinearIsometryEquiv_symm_apply, smul_zero]
  rw [scalarCurvature_eq_sum _ p B, scalarCurvature_eq_sum _ p.1 b,
    scalarCurvature_eq_sum _ p.2 c, laplaceBeltrami_eq_sum_hessian I h p.1 b,
    laplaceBeltrami_eq_sum_hessian J f p.2 c, Fintype.sum_sum_type]
  simp only [hB₁, hB₂, hD.ricciTensor_horizontal hf hh p, hD.ricciTensor_vertical hf hh p,
    map_smul, LinearMap.smul_apply, smul_eq_mul, hessian_smul_left, hessian_smul_right,
    real_inner_smul_left, real_inner_smul_right, b.inner_eq_one, c.inner_eq_one, mul_one,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  rw [laplaceBeltrami_eq_sum_hessian J f p.2 c, laplaceBeltrami_eq_sum_hessian I h p.1 b]
  field_simp [hf₀, hh₀]; ring

end Curvature

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- **Scalar curvature of a bundled smooth doubly warped product**: expresses
`(g₁.doublyWarpedProdTangentSpace ...).scalarCurvature p` in terms of `g₁.scalarCurvature`,
`g₂.scalarCurvature`, and the unscaled Laplacians and gradients of `f` and `h`. -/
theorem scalarCurvature_doublyWarpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf₀ : ∀ y, f y ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh₀ : ∀ x, h x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (p : M × N) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    (g₁.doublyWarpedProdTangentSpace f hf hf₀ h hh hh₀ g₂).scalarCurvature p =
      g₁.scalarCurvature p.1 / f p.2 ^ 2 + g₂.scalarCurvature p.2 / h p.1 ^ 2 -
        2 * (Module.finrank ℝ E : ℝ) * laplaceBeltrami J f p.2 / (h p.1 ^ 2 * f p.2) -
        2 * (Module.finrank ℝ F : ℝ) * laplaceBeltrami I h p.1 / (f p.2 ^ 2 * h p.1) -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
          ‖mgradient J f p.2‖ ^ 2 / (h p.1 ^ 2 * f p.2 ^ 2) -
        (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 1) *
          ‖mgradient I h p.1‖ ^ 2 / (f p.2 ^ 2 * h p.1 ^ 2) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    ⟨(g₁.doublyWarpedProdTangentSpace f hf hf₀ h hh hh₀ g₂).toRiemannianMetric⟩
  have hD : IsDoublyWarpedProduct I J f h :=
    isDoublyWarpedProduct_of_eq hf₀ hh₀ (doublyWarpedProdTangentSpace_toRiemannianMetric ..)
  rw [scalarCurvature_def, scalarCurvature_def, scalarCurvature_def]
  exact hD.scalarCurvature hf hh p (hf₀ p.2) (hh₀ p.1)

end Bundle.ContMDiffRiemannianMetric

/-! ### Concrete non-vacuity and sign witnesses -/

section Witness

private theorem hasFDerivAt_exp_coord0 (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0))
      (Real.exp (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).exp

private theorem gradient_exp_coord0 (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0)) y =
      Real.exp (y 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
  have hfd := hasFDerivAt_exp_coord0 y
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (Real.exp (y 0) • EuclideanSpace.single (0 : Fin 2) 1) =
        Real.exp (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [← hdual] at hfd; simpa using hfd.hasGradientAt.gradient

private theorem laplacian_exp_coord0_zero :
    Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0)) 0 = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0)) :=
    Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hfd_eq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0)) =
      fun z ↦ Real.exp (z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
    funext fun z ↦ (hasFDerivAt_exp_coord0 z).fderiv
  have hd : DifferentiableAt ℝ
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0))) 0 :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd]
  have hterm (i : Fin 2) :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (w 0)) z (b i)) 0 (b i) =
        if i = 0 then 1 else 0 := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (w 0)) z (b i)) =
        fun z ↦ Real.exp (z 0) * b i 0 := funext fun z ↦ by rw [hfd_eq]; simp
    rw [hfun, ((hasFDerivAt_exp_coord0 0).mul_const (b i 0)).fderiv]
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  simp [hterm]

namespace TauCeti.Manifold

/-- **Non-vacuity and sign witness (mixed Ricci)**: on the smooth doubly warped product
`ℝ_{exp(y₀)} ×_{exp(x)} ℝ²` with standard Euclidean factor metrics, the off-diagonal Ricci
curvature at `(0, 0)` evaluated on `(1, 0)` and `(0, e₀)` equals `1`. -/
theorem doublyWarpedProd_exp_ricci_mixed_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (y 0)
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f :=
      (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contMDiff
    have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
    let g₁ := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    let g₂ := (riemannianMetricVectorSpace
      (EuclideanSpace ℝ (Fin 2))).ofLE (m := ∞) le_top
    let g := g₁.doublyWarpedProdTangentSpace f hf (fun _ ↦ Real.exp_ne_zero _)
      Real.exp hh Real.exp_ne_zero g₂
    let _ : RiemannianBundle (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 1
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor
      ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).symm ((1 : ℝ), 0))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).symm
          (0, EuclideanSpace.single (0 : Fin 2) 1)) = 1 := by
  intro f hf hh g₁ g₂ g _ _ _
  have hD : IsDoublyWarpedProduct 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f Real.exp :=
    ⟨fun p u v ↦ by
      change g.inner p u v = _
      rw [ContMDiffRiemannianMetric.doublyWarpedProdTangentSpace_inner]
      simp [g₁, g₂]; rfl⟩
  change _ = 1
  rw [hD.ricciTensor_horizontal_vertical hf hh
    ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) (1 : ℝ) (EuclideanSpace.single (0 : Fin 2) 1)]
  have hdh : mvfderiv 𝓘(ℝ) Real.exp (0 : ℝ) (1 : ℝ) = 1 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (f := Real.exp) (x := (0 : ℝ)) (v := (1 : ℝ)),
      (Real.hasDerivAt_exp 0).hasFDerivAt.fderiv]; simp
  have hdf : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0
      (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (f := f)
      (x := (0 : EuclideanSpace ℝ (Fin 2))) (v := EuclideanSpace.single (0 : Fin 2) 1),
      (hasFDerivAt_exp_coord0 0).fderiv]; simp
  dsimp only; rw [hdh, hdf]; simp [f]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

/-- **Non-vacuity and sign witness (scalar curvature)**: on the doubly warped product
`ℝ_{exp(y₀)} ×_{exp(x)} ℝ²` with standard Euclidean factor metrics, the scalar curvature at `(0, 0)`
equals `-8` (confirming both the factor-Laplacian and squared-gradient signs). -/
theorem doublyWarpedProd_exp_scalarCurvature_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (y 0)
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f :=
      (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contMDiff
    have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
    let g₁ := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    let g₂ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE (m := ∞) le_top
    (g₁.doublyWarpedProdTangentSpace f hf (fun _ ↦ Real.exp_ne_zero _)
      Real.exp hh Real.exp_ne_zero g₂).scalarCurvature (0, 0) = -8 := by
  intro f hf hh g₁ g₂
  rw [scalarCurvature_doublyWarpedProdTangentSpace]
  have hm₁ := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace ℝ) (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  have hm₂ := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))) (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  have hsc₁ : g₁.scalarCurvature (0 : ℝ) = 0 := by
    rw [scalarCurvature_eq_scalarCurvature_leviCivitaConnection _ (by rw [hm₁]; rfl),
      scalarCurvature_leviCivitaConnection_model_space]
  have hsc₂ : g₂.scalarCurvature (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [scalarCurvature_eq_scalarCurvature_leviCivitaConnection _ (by rw [hm₂]; rfl),
      scalarCurvature_leviCivitaConnection_model_space]
  have hlap₁ : (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
        ⟨g₁.toRiemannianMetric⟩
      laplaceBeltrami 𝓘(ℝ) Real.exp (0 : ℝ)) = 1 := by
    have hgrad : DifferentiableAt ℝ (gradient Real.exp) (0 : ℝ) := by
      rw [show gradient Real.exp = Real.exp from funext fun x ↦ by
        rw [gradient_eq_deriv', Real.deriv_exp]]
      exact Real.differentiableAt_exp
    rw [laplaceBeltrami_eq_laplacian_of_eq (inst := ⟨g₁.toRiemannianMetric⟩) hm₁ hgrad,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real]
    simp [iteratedDeriv_eq_iterate]
  have hlap₂ : (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) := ⟨g₂.toRiemannianMetric⟩
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0) = 1 := by
    have hgrad : DifferentiableAt ℝ (gradient f) 0 := by
      rw [funext gradient_exp_coord0]
      exact (hasFDerivAt_exp_coord0 0).differentiableAt.smul_const _
    rw [laplaceBeltrami_eq_laplacian_of_eq (inst := ⟨g₂.toRiemannianMetric⟩) hm₂ hgrad]
    exact laplacian_exp_coord0_zero
  have hng₁ : (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
        ⟨g₁.toRiemannianMetric⟩
      ‖mgradient 𝓘(ℝ) Real.exp (0 : ℝ)‖) = 1 := by
    rw [norm_mgradient_eq_norm_gradient_of_eq (inst := ⟨g₁.toRiemannianMetric⟩) hm₁,
      gradient_eq_deriv', Real.deriv_exp]; simp
  have hng₂ : (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) := ⟨g₂.toRiemannianMetric⟩
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0‖) = 1 := by
    rw [norm_mgradient_eq_norm_gradient_of_eq (inst := ⟨g₂.toRiemannianMetric⟩) hm₂,
      gradient_exp_coord0]; simp
  rw [hsc₁, hsc₂, hlap₁, hlap₂, hng₁, hng₂]; simp [f]; norm_num

end Bundle.ContMDiffRiemannianMetric

end Witness

end
