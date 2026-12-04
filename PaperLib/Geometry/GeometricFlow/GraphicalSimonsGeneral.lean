/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlow.GraphicalMCFSimons

import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Trace

/-!
# General-Point Simons Parabolic Inequality for Graphical Mean Curvature Flow

This module extends the flat-gradient Simons parabolic differential inequality from
`PaperLib.Geometry.GeometricFlow.GraphicalMCFSimons` to arbitrary points of a `C⁴` graphical mean
curvature flow by rigidly rotating the tangent hyperplane at the base point to horizontal and
applying the inverse function theorem locally in space-time.

## Main results

* `PaperLib.GeometricFlow.contDiffAt_graphSecondFFNormSq_joint`: joint `C²` regularity of
  `(t, x) ↦ |A_{w(t)}(x)|²` for a `C⁴` graphical family `w`.
* `PaperLib.GeometricFlow.two_mul_graphSecondFFNormSq_mul_parabolicOp_le`: Simons-type parabolic
  inequality `2 |A_w|² L_w(|A_w|²) + |∇(|A_w|²)|²_{g⁻¹(∇ w)} ≤ 4 |A_w|⁶` at an arbitrary point
  of a `C⁴` graphical mean curvature flow.

## References

* K. Ecker and G. Huisken, *Interior estimates for hypersurfaces moving by mean curvature*,
  Invent. Math. **105** (1991), no. 3, 547–569, Lemma 2.1 and Theorem 3.1.
* G. Huisken, *Flow by mean curvature of convex surfaces into spheres*,
  J. Differential Geom. **20** (1984), no. 1, 237–266.
* J. Simons, *Minimal varieties in Riemannian manifolds*,
  Ann. of Math. (2) **88** (1968), no. 1, 62–105.
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix Metric Set TauCeti Topology TranslatingSoliton
open scoped ContDiff Gradient Matrix RealInnerProductSpace

private lemma contDiffAt_time_slice'' {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (w t) x :=
  hw.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_space_slice'' {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (fun s ↦ w s x) t :=
  hw.comp t (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_graphImmersion_joint {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphImmersion (w p.1) p.2) (t, x) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphImmersion (w p.1) p.2) =
      fun p ↦ (∑ i : Fin n, (p.2 i) • EuclideanSpace.single i.castSucc (1 : ℝ)) +
        Function.uncurry w p • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    ext p j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [graphImmersion_last, Fin.castSucc_ne_last, Function.uncurry]
    · simp [graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
  rw [heq]
  refine (ContDiffAt.sum fun i _ ↦ ?_).add (hw.smul contDiffAt_const)
  exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (t, x) contDiffAt_snd)).smul contDiffAt_const

lemma invMetricGradNormSq_eq_sum {n : ℕ} (p ξ : EuclideanSpace ℝ (Fin n)) :
    invMetricGradNormSq p ξ =
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j := by
  rw [invMetricGradNormSq_eq_norm_sq_sub, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [invGraphMetricMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    dotProduct, star_trivial, sq, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma contDiffAt_graphSecondFFNormSq_joint {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      graphSecondFFNormSq (w p.1) p.2) (t, x) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := Function.uncurry w
  let ex : Fin n → ℝ × EuclideanSpace ℝ (Fin n) := fun k ↦ (0, EuclideanSpace.single k 1)
  have hF1 : ContDiffAt ℝ 3 (fderiv ℝ F) (t, x) := hw.fderiv_right (m := 3) (by norm_num)
  have hF2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ F)) (t, x) :=
    hF1.fderiv_right (m := 2) (by norm_num)
  have hgrad_ev (k : Fin n) :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (∇ (w p.1) p.2) k) =ᶠ[𝓝 (t, x)]
      fun p ↦ fderiv ℝ F p (ex k) := by
    filter_upwards [hw.eventually (by simp)] with ⟨s₀, y₀⟩ hp
    have h : HasFDerivAt (w s₀) _ y₀ :=
      (hp.differentiableAt (by norm_num)).hasFDerivAt.comp y₀
        ((hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id y₀))
    rw [gradient_euclidean_apply, h.fderiv]; rfl
  have hgrad_cd (k : Fin n) :
      ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (∇ (w p.1) p.2) k) (t, x) :=
    (((ContinuousLinearMap.apply ℝ ℝ (ex k)).contDiff.contDiffAt.comp (t, x) hF1).of_le
      (by norm_num)).congr_of_eventuallyEq (hgrad_ev k)
  have hhess_ev (a b : Fin n) :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphHessianMatrix (w p.1) p.2 a b) =ᶠ[𝓝 (t, x)]
      fun p ↦ fderiv ℝ (fderiv ℝ F) p (ex b) (ex a) := by
    have h1 := (hw.eventually (by simp)).and (hgrad_ev a).eventually_nhds
    filter_upwards [h1] with ⟨s₀, y₀⟩ ⟨hp, hda⟩
    have hwp2 : ContDiffAt ℝ 2 (w s₀) y₀ := (contDiffAt_time_slice'' hp).of_le (by norm_num)
    have hslice : (fun z ↦ fderiv ℝ (w s₀) z (EuclideanSpace.single a 1)) =ᶠ[𝓝 y₀]
        fun z ↦ fderiv ℝ F (s₀, z) (ex a) := by
      have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (s₀, z)) y₀ :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.tendsto.eventually hda] with z hz
      simpa [gradient_euclidean_apply] using hz
    have hstep : graphHessianMatrix (w s₀) y₀ a b =
        fderiv ℝ (fun z ↦ fderiv ℝ (w s₀) z (EuclideanSpace.single a 1)) y₀
          (EuclideanSpace.single b 1) := by
      rw [graphHessianMatrix_symm_apply hwp2 a b, graphHessianMatrix_apply]
      have hfd :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp y₀
          ((hwp2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd.fderiv).symm
    rw [hstep, hslice.fderiv_eq]
    have hfp1 : DifferentiableAt ℝ (fderiv ℝ F) (s₀, y₀) :=
      (hp.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)
    have hfd := ((ContinuousLinearMap.apply ℝ ℝ (ex a)).hasFDerivAt.comp y₀
      (hfp1.hasFDerivAt.comp y₀
        ((hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id y₀))))
    simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd.fderiv
  have hhess_cd (a b : Fin n) :
      ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphHessianMatrix (w p.1) p.2 a b) (t, x) := by
    have h1 : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ (fderiv ℝ F) p (ex b)) (t, x) :=
      (ContinuousLinearMap.apply ℝ (ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (ex b)).contDiff.contDiffAt.comp (t, x) hF2
    have hcd : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ (fderiv ℝ F) p (ex b) (ex a)) (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ (ex a)).contDiff.contDiffAt.comp (t, x) h1
    exact hcd.congr_of_eventuallyEq (hhess_ev a b)
  have hinvV2_cd : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖∇ (w p.1) p.2‖ ^ 2)⁻¹) (t, x) := by
    have heq :
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 + ‖∇ (w p.1) p.2‖ ^ 2)⁻¹) =
        fun p ↦ (1 + ∑ k : Fin n, ((∇ (w p.1) p.2) k) ^ 2)⁻¹ :=
      funext fun p ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    refine (contDiffAt_const.add (ContDiffAt.sum fun k _ ↦ (hgrad_cd k).pow 2)).inv ?_
    rw [← EuclideanSpace.real_norm_sq_eq]; positivity
  have hG_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      invGraphMetricMatrix (∇ (w p.1) p.2) i j) (t, x) := by
    have heq :
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ invGraphMetricMatrix (∇ (w p.1) p.2) i j) =
        fun p ↦ (if i = j then (1 : ℝ) else 0) -
          ((∇ (w p.1) p.2) i * (∇ (w p.1) p.2) j) * (1 + ‖∇ (w p.1) p.2‖ ^ 2)⁻¹ :=
      funext fun p ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
    rw [heq]
    exact contDiffAt_const.sub (((hgrad_cd i).mul (hgrad_cd j)).mul hinvV2_cd)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphSecondFFNormSq (w p.1) p.2) =
      fun p ↦ (1 + ‖∇ (w p.1) p.2‖ ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (invGraphMetricMatrix (∇ (w p.1) p.2) i k *
            invGraphMetricMatrix (∇ (w p.1) p.2) j l) *
            (graphHessianMatrix (w p.1) p.2 k j * graphHessianMatrix (w p.1) p.2 l i) :=
    funext fun p ↦ graphSecondFFNormSq_eq_expanded_sum (w p.1) p.2
  rw [heq]
  exact hinvV2_cd.mul (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
      ((hG_cd i k).mul (hG_cd j l)).mul ((hhess_cd k j).mul (hhess_cd l i)))

/-! ### 2. Rotation to horizontal and full Simons parabolic inequality -/

private lemma graphSecondFFNormSq_eq_of_isometry_reparam {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hu' : ContDiffAt ℝ 2 u' (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hL_bij : Function.Bijective (fderiv ℝ φ x))
    (heq : ∀ᶠ z in 𝓝 x, Q (graphImmersion u z) = graphImmersion u' (φ z)) :
    graphSecondFFNormSq u x = graphSecondFFNormSq u' (φ x) := by
  let X := graphImmersion u
  let X' := graphImmersion u'
  let ν := graphUpwardNormal u x
  let ν' := graphUpwardNormal u' (φ x)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ φ x
  have hX_cd : ContDiffAt ℝ 2 X x := by
    have hrep : X =
        fun z ↦ (∑ i : Fin n, (z i) • EuclideanSpace.single i.castSucc (1 : ℝ)) +
          u z • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext z j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [X, graphImmersion_last, Fin.castSucc_ne_last]
      · simp [X, graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
    rw [hrep]
    exact (ContDiffAt.sum fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt).smul
        contDiffAt_const).add (hu.smul contDiffAt_const)
  have hX'_cd : ContDiffAt ℝ 2 X' (φ x) := by
    have hrep : X' =
        fun z ↦ (∑ i : Fin n, (z i) • EuclideanSpace.single i.castSucc (1 : ℝ)) +
          u' z • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext z j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [X', graphImmersion_last, Fin.castSucc_ne_last]
      · simp [X', graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
    rw [hrep]
    exact (ContDiffAt.sum fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt).smul
        contDiffAt_const).add (hu'.smul contDiffAt_const)
  have hq_ev : (Q ∘ X) =ᶠ[𝓝 x] (X' ∘ φ) := heq
  have hfd_eq : Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ X x) =
      (fderiv ℝ X' (φ x)).comp L := by
    have h1 := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hX_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (hX'_cd.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hφ.differentiableAt (by norm_num)).hasFDerivAt
    exact h1.fderiv.symm.trans (hq_ev.fderiv_eq.trans h2.fderiv)
  have hQ_apply (v : EuclideanSpace ℝ (Fin n)) :
      Q (fderiv ℝ X x v) = fderiv ℝ X' (φ x) (L v) :=
    congrArg (fun M ↦ M v) hfd_eq
  have hQν_orth : Q ν ∈ (fderiv ℝ X' (φ x)).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := hL_bij.2 w
    change ⟪fderiv ℝ X' (φ x) (L v), Q ν⟫_ℝ = 0
    rw [← hQ_apply v, Q.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp
      (graphUpwardNormal_mem_orthogonal (hu.differentiableAt (by norm_num))) _ ⟨v, rfl⟩
  let σ : ℝ := ⟪ν', Q ν⟫_ℝ
  have hQν_eq : Q ν = σ • ν' :=
    (mem_orthogonal_fderiv_graphImmersion_iff (hu'.differentiableAt (by norm_num))).mp hQν_orth
  have hσ_sq : σ ^ 2 = 1 := by
    have h1 : ‖Q ν‖ = 1 := by rw [Q.norm_map]; exact norm_graphUpwardNormal_eq_one u x
    rw [hQν_eq, norm_smul, Real.norm_eq_abs, norm_graphUpwardNormal_eq_one u' (φ x),
      mul_one] at h1
    nlinarith [sq_abs σ]
  have hQsymm_ν' : Q.symm ν' = σ • ν := by
    apply Q.injective
    rw [Q.apply_symm_apply, map_smul, hQν_eq, smul_smul, ← sq, hσ_sq, one_smul]
  let Le : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective L.toLinearMap hL_bij
  let S : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := shapeOperator X x ν
  let S' : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := shapeOperator X' (φ x) ν'
  have hX_inj : Function.Injective (fderiv ℝ X x) :=
    injective_fderiv_graphImmersion (hu.differentiableAt (by norm_num))
  have hX'_inj : Function.Injective (fderiv ℝ X' (φ x)) :=
    injective_fderiv_graphImmersion (hu'.differentiableAt (by norm_num))
  have hconj : Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap) = σ • S := by
    have htarget : (Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap)) =
        shapeOperator X x (σ • ν) := by
      rw [eq_shapeOperator_iff hX_inj]
      intro v w
      have hLv : Le v = L v := rfl
      have hLsymm (z : EuclideanSpace ℝ (Fin n)) : L (Le.symm z) = z := Le.apply_symm_apply z
      have h1 : ⟪fderiv ℝ X x (Le.symm (S' (Le v))), fderiv ℝ X x w⟫_ℝ =
          ⟪fderiv ℝ X' (φ x) (S' (L v)), fderiv ℝ X' (φ x) (L w)⟫_ℝ := by
        rw [← Q.inner_map_map, hQ_apply, hQ_apply, hLsymm, hLv]
      change ⟪fderiv ℝ X x (Le.symm (S' (Le v))), fderiv ℝ X x w⟫_ℝ = _
      rw [h1, inner_fderiv_shapeOperator_apply hX'_inj ν' (L v) (L w),
        ← hX'_cd.secondFundamentalForm_comp hφ hL_bij.2 v w]
      have hsf_eq : secondFundamentalForm ℝ (X' ∘ φ) x v w =
          secondFundamentalForm ℝ (Q ∘ X) x v w := by
        rw [secondFundamentalForm_apply, secondFundamentalForm_apply]
        have hf1 : fderiv ℝ (X' ∘ φ) x = fderiv ℝ (Q ∘ X) x := hq_ev.symm.fderiv_eq
        have hf2 : fderiv ℝ (fderiv ℝ (X' ∘ φ)) x = fderiv ℝ (fderiv ℝ (Q ∘ X)) x :=
          (Filter.EventuallyEq.fderiv hq_ev.symm).fderiv_eq
        simp only [hf1, hf2]
      rw [hsf_eq]
      have hν'_orth : ν' ∈ (fderiv ℝ (Q ∘ X) x).rangeᗮ := by
        have hf1 : fderiv ℝ (Q ∘ X) x = (fderiv ℝ X' (φ x)).comp L := by
          have hq := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
            (hX_cd.differentiableAt (by norm_num)).hasFDerivAt
          exact hq.fderiv.trans hfd_eq
        rw [hf1, Submodule.mem_orthogonal]
        rintro _ ⟨z, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp
          (graphUpwardNormal_mem_orthogonal (hu'.differentiableAt (by norm_num))) _ ⟨L z, rfl⟩
      rw [inner_secondFundamentalForm_apply_of_mem_orthogonal hν'_orth v w]
      have h2fderiv : fderiv ℝ (fderiv ℝ (Q ∘ X)) x v w =
          Q (fderiv ℝ (fderiv ℝ X) x v w) := by
        have hQX_d : fderiv ℝ (Q ∘ X) =ᶠ[𝓝 x]
            fun z ↦ Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ X z) := by
          filter_upwards [hX_cd.eventually (by simp)] with z hz
          exact (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
            (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
        let Lcomp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
          Q.toContinuousLinearEquiv.toContinuousLinearMap
        have hfd := Lcomp.hasFDerivAt.comp x
          ((hX_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        rw [hQX_d.fderiv_eq]
        have hfd' : fderiv ℝ (fun z ↦ Lcomp (fderiv ℝ X z)) x =
            Lcomp.comp (fderiv ℝ (fderiv ℝ X) x) := hfd.fderiv
        exact congrArg (fun M ↦ M v w) hfd'
      rw [h2fderiv, ← Q.symm.inner_map_map, Q.symm_apply_apply, hQsymm_ν']
      have hσν_orth : σ • ν ∈ (fderiv ℝ X x).rangeᗮ :=
        Submodule.smul_mem _ σ
          (graphUpwardNormal_mem_orthogonal (hu.differentiableAt (by norm_num)))
      rw [← inner_secondFundamentalForm_apply_of_mem_orthogonal hσν_orth v w]
    rw [htarget, shapeOperator_smul]
  have hsq : Le.symm.toLinearMap.comp ((S' ∘ₗ S').comp Le.toLinearMap) = S ∘ₗ S := by
    have hmul : (Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap)) ∘ₗ
        (Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap)) = (σ • S) ∘ₗ (σ • S) := by
      rw [hconj]
    have hlhs : (Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap)) ∘ₗ
        (Le.symm.toLinearMap.comp (S'.comp Le.toLinearMap)) =
        Le.symm.toLinearMap.comp ((S' ∘ₗ S').comp Le.toLinearMap) := by
      ext v; simp
    have hrhs : (σ • S) ∘ₗ (σ • S) = S ∘ₗ S := by
      ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [← sq, hσ_sq, one_smul]
    rw [← hlhs, hmul, hrhs]
  rw [graphSecondFFNormSq_eq_trace_sq_shapeOperator hu,
    graphSecondFFNormSq_eq_trace_sq_shapeOperator hu', ← hsq]
  exact LinearMap.trace_conj' (S' ∘ₗ S') Le.symm

private lemma graphicalParabolicOp_linear_graphImmersion {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hpde : deriv (fun s ↦ w s x) t = graphAreaElement (w t) x * graphMeanCurvature (w t) x)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    graphicalParabolicOp w (fun s z ↦ L (graphImmersion (w s) z)) t x = 0 := by
  have hwt2 : ContDiffAt ℝ 2 (w t) x := contDiffAt_time_slice'' hw
  have hws2 : ContDiffAt ℝ 2 (fun s ↦ w s x) t := contDiffAt_space_slice'' hw
  have hrep (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      L (graphImmersion (w s) z) =
        (∑ k : Fin n, z k * L (EuclideanSpace.single k.castSucc 1)) +
        L (EuclideanSpace.single (Fin.last n) 1) * w s z := by
    have hX : graphImmersion (w s) z =
        (∑ k : Fin n, (z k) • EuclideanSpace.single k.castSucc (1 : ℝ)) +
          w s z • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [graphImmersion_last, Fin.castSucc_ne_last]
      · simp [graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
    rw [hX, map_add, map_sum, map_smul, smul_eq_mul, mul_comm (w s z)]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  let c : ℝ := L (EuclideanSpace.single (Fin.last n) 1)
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ k : Fin n, L (EuclideanSpace.single k.castSucc 1) • EuclideanSpace.proj k
  have hrep' (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      L (graphImmersion (w s) z) = A z + c * w s z := by
    rw [hrep]
    simp only [A, c, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      change z k * L (EuclideanSpace.single k.castSucc 1) =
        L (EuclideanSpace.single k.castSucc 1) * z k
      ring
  have hdt : deriv (fun s ↦ L (graphImmersion (w s) x)) t = c * deriv (fun s ↦ w s x) t := by
    simp_rw [hrep']
    have h := ((hws2.differentiableAt (by norm_num)).hasDerivAt.const_mul c).const_add (A x)
    exact h.deriv
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun z ↦ L (graphImmersion (w t) z)) x i j =
        c * graphHessianMatrix (w t) x i j := by
    have heq : (fun z ↦ L (graphImmersion (w t) z)) =
        fun z ↦ (c * w t z) - (-(A z)) := funext fun z ↦ by rw [hrep']; ring
    rw [heq, graphHessianMatrix_sub (contDiffAt_const.mul hwt2) A.contDiff.contDiffAt.neg i j,
      graphHessianMatrix_mul contDiffAt_const hwt2 i j, graphHessianMatrix_const]
    have hA_hess : graphHessianMatrix (fun z ↦ -(A z)) x i j = 0 := by
      have hf1 : fderiv ℝ (fun z ↦ -(A z)) = fun _ ↦ -A :=
        funext fun z ↦ ((-A).hasFDerivAt (x := z)).fderiv
      rw [graphHessianMatrix_apply, hf1]; simp
    rw [hA_hess, sub_zero]
    simp only [fderiv_const_apply, zero_apply, zero_mul, add_zero, zero_add]
  rw [graphicalParabolicOp_eq, hdt]
  simp_rw [hhess, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
  have hzero : graphicalParabolicOp w w t x = 0 := by
    rw [graphicalParabolicOp_eq, hpde, graphMeanCurvature_eq_sum hwt2,
      mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w t) x)]
    simp only [graphHessianMatrix_apply]; ring
  rw [graphicalParabolicOp_eq] at hzero
  calc c * deriv (fun s ↦ w s x) t -
        c * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (w t) x i j
      = c * (deriv (fun s ↦ w s x) t -
        ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (w t) x i j) := by ring
    _ = 0 := by rw [hzero, mul_zero]

private lemma graphicalParabolicOp_comp_map {n : ℕ}
    {w w' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (t, x))
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, Φ t x))
    (hLΦ : ∀ a : Fin n, graphicalParabolicOp w (fun s z ↦ Φ s z a) t x = 0)
    (hmetric : ∀ a b : Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun z ↦ Φ t z a) x (EuclideanSpace.single i 1) *
        invGraphMetricMatrix (∇ (w t) x) i j *
        fderiv ℝ (fun z ↦ Φ t z b) x (EuclideanSpace.single j 1) =
        invGraphMetricMatrix (∇ (w' t) (Φ t x)) a b) :
    graphicalParabolicOp w (fun s z ↦ F s (Φ s z)) t x =
      graphicalParabolicOp w' F t (Φ t x) ∧
    invMetricGradNormSq (∇ (w t) x) (∇ (fun z ↦ F t (Φ t z)) x) =
      invMetricGradNormSq (∇ (w' t) (Φ t x)) (∇ (F t) (Φ t x)) := by
  let y := Φ t x
  let φ := Φ t
  let f := F t
  have hφ2 : ContDiffAt ℝ 2 φ x := hΦ.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hf2 : ContDiffAt ℝ 2 f y := hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hΦs2 : ContDiffAt ℝ 2 (fun s ↦ Φ s x) t :=
    hΦ.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hφa2 (a : Fin n) : ContDiffAt ℝ 2 (fun z ↦ φ z a) x :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hφ2
  have hgrad_comp (i : Fin n) :
      fderiv ℝ (fun z ↦ f (φ z)) x (EuclideanSpace.single i 1) =
        ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
          fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1) := by
    have hfd := (hf2.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hφ2.differentiableAt (by norm_num)).hasFDerivAt
    have hfd' : fderiv ℝ (fun z ↦ f (φ z)) x = (fderiv ℝ f y).comp (fderiv ℝ φ x) :=
      hfd.fderiv
    rw [hfd', ContinuousLinearMap.comp_apply]
    have hvec : fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∑ a : Fin n, ((fderiv ℝ φ x (EuclideanSpace.single i 1)) a) •
          EuclideanSpace.single a (1 : ℝ) := by
      ext b; simp [Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    have hpa := (EuclideanSpace.proj a).hasFDerivAt.comp x
      (hφ2.differentiableAt (by norm_num)).hasFDerivAt
    exact (congrArg (fun M ↦ M (EuclideanSpace.single i 1)) hpa.fderiv).symm
  have hgrad_norm : invMetricGradNormSq (∇ (w t) x) (∇ (fun z ↦ f (φ z)) x) =
      invMetricGradNormSq (∇ (w' t) y) (∇ f y) := by
    rw [invMetricGradNormSq_eq_sum, invMetricGradNormSq_eq_sum]
    simp_rw [gradient_euclidean_apply, hgrad_comp]
    have hlhs : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
        (∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
            fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1)) *
         (∑ b : Fin n, fderiv ℝ f y (EuclideanSpace.single b 1) *
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1))) =
        ∑ a : Fin n, ∑ b : Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1) *
            invGraphMetricMatrix (∇ (w t) x) i j *
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1)) *
          fderiv ℝ f y (EuclideanSpace.single a 1) *
            fderiv ℝ f y (EuclideanSpace.single b 1) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hmetric a b]
  -- Time derivative chain rule.
  have hdt : deriv (fun s ↦ F s (Φ s x)) t =
      deriv (fun s ↦ F s y) t +
        ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
          deriv (fun s ↦ Φ s x a) t := by
    have hγ : HasDerivAt (fun s ↦ (s, Φ s x)) (1, deriv (fun s ↦ Φ s x) t) t := by
      have h := ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk
        (hΦs2.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt).hasDerivAt
      simpa using h
    have hcomp := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ
    rw [show (fun s ↦ F s (Φ s x)) = Function.uncurry F ∘ fun s ↦ (s, Φ s x) from rfl,
      hcomp.deriv]
    let v := deriv (fun s ↦ Φ s x) t
    have hvec : ((1 : ℝ), v) =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ a : Fin n, (v a) • ((0 : ℝ), EuclideanSpace.single a (1 : ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext b; simp [Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_add, map_sum]
    have h1 : fderiv ℝ (Function.uncurry F) (t, y) (1, 0) = deriv (fun s ↦ F s y) t := by
      have h := ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t))).hasDerivAt
      exact h.deriv.symm
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    have h2 : fderiv ℝ (Function.uncurry F) (t, y) (0, EuclideanSpace.single a 1) =
        fderiv ℝ f y (EuclideanSpace.single a 1) := by
      have h : HasFDerivAt f _ y := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp y
        ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y))
      rw [h.fderiv]; rfl
    have h3 : v a = deriv (fun s ↦ Φ s x a) t := by
      have hpa := (EuclideanSpace.proj a).hasFDerivAt.comp_hasDerivAt t
        (hΦs2.differentiableAt (by norm_num)).hasDerivAt
      exact hpa.deriv.symm
    rw [h2, h3]
  -- Spatial Hessian chain rule.
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun z ↦ f (φ z)) x i j =
        (∑ a : Fin n, ∑ b : Fin n,
          graphHessianMatrix f y a b *
            fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1)) +
        ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
          graphHessianMatrix (fun z ↦ φ z a) x i j := by
    have hev :
        (fun z ↦ fderiv ℝ (fun u ↦ f (φ u)) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun z ↦ ∑ a : Fin n, fderiv ℝ f (φ z) (EuclideanSpace.single a 1) *
          fderiv ℝ (fun u ↦ φ u a) z (EuclideanSpace.single i 1) := by
      filter_upwards [hφ2.eventually (by simp),
        (hφ2.continuousAt.tendsto.eventually (hf2.eventually (by simp)))] with z hz hfz
      have hfd := (hfz.differentiableAt (by norm_num)).hasFDerivAt.comp z
        (hz.differentiableAt (by norm_num)).hasFDerivAt
      have hfd' :
          fderiv ℝ (fun u ↦ f (φ u)) z = (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) :=
        hfd.fderiv
      rw [hfd', ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ φ z (EuclideanSpace.single i 1) =
          ∑ a : Fin n, ((fderiv ℝ φ z (EuclideanSpace.single i 1)) a) •
            EuclideanSpace.single a (1 : ℝ) := by
        ext b; simp [Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      have hpa := (EuclideanSpace.proj a).hasFDerivAt.comp z
        (hz.differentiableAt (by norm_num)).hasFDerivAt
      exact (congrArg (fun M ↦ M (EuclideanSpace.single i 1)) hpa.fderiv).symm
    have hstep : graphHessianMatrix (fun z ↦ f (φ z)) x i j =
        fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ f (φ u)) z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := by
      change graphHessianMatrix (f ∘ φ) x i j = _
      rw [graphHessianMatrix_symm_apply (hf2.comp x hφ2) i j, graphHessianMatrix_apply]
      have h1 :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
          (((hf2.comp x hφ2).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h1.fderiv).symm
    have hd1 (a : Fin n) :
        DifferentiableAt ℝ (fun z ↦ fderiv ℝ f (φ z) (EuclideanSpace.single a 1)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp y
        ((hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).comp x
        (hφ2.differentiableAt (by norm_num))
    have hd2 (a : Fin n) :
        DifferentiableAt ℝ
          (fun z ↦ fderiv ℝ (fun u ↦ φ u a) z (EuclideanSpace.single i 1)) x :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).differentiableAt.comp x
        (((hφa2 a).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hfd_sum := HasFDerivAt.fun_sum (u := Finset.univ) fun (a : Fin n) _ ↦
      (hd1 a).hasFDerivAt.fun_mul (hd2 a).hasFDerivAt
    rw [hstep, hev.fderiv_eq, hfd_sum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hchain : fderiv ℝ (fun z ↦ fderiv ℝ f (φ z) (EuclideanSpace.single a 1)) x
          (EuclideanSpace.single j 1) =
          ∑ b : Fin n, graphHessianMatrix f y a b *
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1) := by
        have hfa :=
          (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp y
            ((hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have hcomp := hfa.comp x (hφ2.differentiableAt (by norm_num)).hasFDerivAt
        have hcomp' : fderiv ℝ (fun z ↦ fderiv ℝ f (φ z) (EuclideanSpace.single a 1)) x =
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ f) y)).comp (fderiv ℝ φ x) := hcomp.fderiv
        rw [hcomp', ContinuousLinearMap.comp_apply]
        have hvec : fderiv ℝ φ x (EuclideanSpace.single j 1) =
            ∑ b : Fin n, ((fderiv ℝ φ x (EuclideanSpace.single j 1)) b) •
              EuclideanSpace.single b (1 : ℝ) := by
          ext c; simp [Pi.single_apply]
        conv_lhs => rw [hvec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        have hpa := (EuclideanSpace.proj b).hasFDerivAt.comp x
          (hφ2.differentiableAt (by norm_num)).hasFDerivAt
        have hpb : (fderiv ℝ φ x (EuclideanSpace.single j 1)) b =
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1) :=
          (congrArg (fun M ↦ M (EuclideanSpace.single j 1)) hpa.fderiv).symm
        rw [hpb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          graphHessianMatrix_symm_apply hf2 a b, graphHessianMatrix_apply]
      rw [hchain, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hstep_a :
          fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ φ u a) z (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) = graphHessianMatrix (fun z ↦ φ z a) x i j := by
        rw [graphHessianMatrix_symm_apply (hφa2 a) i j, graphHessianMatrix_apply]
        have h1 :=
          (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
            (((hφa2 a).fderiv_right (m := 1) (by norm_num)).differentiableAt
              one_ne_zero).hasFDerivAt
        simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h1.fderiv
      rw [hstep_a]
  refine ⟨?_, hgrad_norm⟩
  rw [graphicalParabolicOp_eq, graphicalParabolicOp_eq, hdt]
  have hhess' (i j : Fin n) :
      graphHessianMatrix (fun z ↦ F t (Φ t z)) x i j =
        (∑ a : Fin n, ∑ b : Fin n,
          graphHessianMatrix f y a b *
            fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1)) +
        ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
          graphHessianMatrix (fun z ↦ φ z a) x i j := hhess i j
  simp_rw [hhess', mul_add, Finset.sum_add_distrib]
  have hpart1 : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
      ∑ a : Fin n, ∑ b : Fin n,
        graphHessianMatrix f y a b *
          fderiv ℝ (fun z ↦ φ z a) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ φ z b) x (EuclideanSpace.single j 1)) =
      ∑ a : Fin n, ∑ b : Fin n,
        invGraphMetricMatrix (∇ (w' t) y) a b * graphHessianMatrix f y a b := by
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hmetric a b, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpart2 : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
      ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
        graphHessianMatrix (fun z ↦ φ z a) x i j) =
      ∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
        ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
          graphHessianMatrix (fun z ↦ φ z a) x i j := by
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpart1, hpart2]
  have hcancel : (∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
      deriv (fun s ↦ Φ s x a) t) -
      (∑ a : Fin n, fderiv ℝ f y (EuclideanSpace.single a 1) *
        ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
          graphHessianMatrix (fun z ↦ φ z a) x i j) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have h0 := hLΦ a
    rw [graphicalParabolicOp_eq] at h0
    have heq : fderiv ℝ f y (EuclideanSpace.single a 1) * deriv (fun s ↦ Φ s x a) t -
        fderiv ℝ f y (EuclideanSpace.single a 1) *
          ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
            graphHessianMatrix (fun z ↦ φ z a) x i j =
        fderiv ℝ f y (EuclideanSpace.single a 1) *
          (deriv (fun s ↦ Φ s x a) t -
            ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ (w t) x) i j *
              graphHessianMatrix (fun z ↦ φ z a) x i j) := by ring
    rw [heq, h0, mul_zero]
  linarith

/-- **Simons parabolic differential inequality for graphical mean curvature flow**: at any
space-time point `(t₁, x₁)` where `w` is `C⁴` and solves graphical mean curvature flow on a
spatial neighborhood of `x₁` at time `t₁`,
`2 |A_w|² L_w(|A_w|²) + |∇(|A_w|²)|²_{g⁻¹(∇ w)} ≤ 4 |A_w|⁶`. -/
theorem two_mul_graphSecondFFNormSq_mul_parabolicOp_le {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₁ : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t₁, x₁))
    (hpde : ∀ᶠ y in 𝓝 x₁,
      deriv (fun s ↦ w s y) t₁ = graphAreaElement (w t₁) y * graphMeanCurvature (w t₁) y) :
    2 * graphSecondFFNormSq (w t₁) x₁ *
        graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t₁ x₁ +
      invMetricGradNormSq (∇ (w t₁) x₁) (∇ (graphSecondFFNormSq (w t₁)) x₁) ≤
      4 * graphSecondFFNormSq (w t₁) x₁ ^ 3 := by
  let ν₁ : EuclideanSpace ℝ (Fin (n + 1)) := graphUpwardNormal (w t₁) x₁
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  let Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ℝ ∙ (ν₁ - eLast))ᗮ.reflection
  have hQν : Q ν₁ = eLast := by
    refine Submodule.reflection_sub ?_
    rw [norm_graphUpwardNormal_eq_one, PiLp.norm_single, norm_one]
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun s z ↦ horizontalProj (Q (graphImmersion (w s) z))
  let Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (p.1, Φ p.1 p.2)
  have hΦ_cd : ContDiffAt ℝ 4 (Function.uncurry Φ) (t₁, x₁) :=
    (horizontalProj.comp Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contDiffAt.comp
      _ (contDiffAt_graphImmersion_joint hw)
  have hΨ_cd : ContDiffAt ℝ 4 Ψ (t₁, x₁) := contDiffAt_fst.prodMk hΦ_cd
  have hwt1_cd : ContDiffAt ℝ 4 (w t₁) x₁ := contDiffAt_time_slice'' hw
  have hX1_diff : DifferentiableAt ℝ (graphImmersion (w t₁)) x₁ :=
    (contDiffAt_graphImmersion_joint hw).differentiableAt (by norm_num) |>.comp x₁
      ((differentiableAt_const t₁).prodMk differentiableAt_id)
  have hDxΦ_inj : Function.Injective (fderiv ℝ (Φ t₁) x₁) := by
    have hfd : fderiv ℝ (Φ t₁) x₁ =
        (horizontalProj.comp Q.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (fderiv ℝ (graphImmersion (w t₁)) x₁) :=
      ((horizontalProj.comp Q.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp x₁
        hX1_diff.hasFDerivAt).fderiv
    intro v₁ v₂ hv
    have hv' : fderiv ℝ (Φ t₁) x₁ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [hfd] at hv'
    set u := Q (fderiv ℝ (graphImmersion (w t₁)) x₁ (v₁ - v₂))
    have hu_eq : u = (u (Fin.last n)) • eLast := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [eLast]
      · have hi : horizontalProj u i = 0 := by simpa [u] using congrArg (fun z ↦ z i) hv'
        rw [horizontalProj_apply_coord] at hi
        simp [eLast, hi, Fin.castSucc_ne_last]
    have hQinv :
        fderiv ℝ (graphImmersion (w t₁)) x₁ (v₁ - v₂) = (u (Fin.last n)) • ν₁ := by
      apply Q.injective; rw [map_smul, hQν]; exact hu_eq
    have hinner : ⟪fderiv ℝ (graphImmersion (w t₁)) x₁ (v₁ - v₂), ν₁⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp
        (graphUpwardNormal_mem_orthogonal (hwt1_cd.differentiableAt (by norm_num))) _
        ⟨v₁ - v₂, rfl⟩
    rw [hQinv, inner_smul_left, real_inner_self_eq_norm_sq, norm_graphUpwardNormal_eq_one,
      one_pow, mul_one, RCLike.conj_to_real] at hinner
    have hz : fderiv ℝ (graphImmersion (w t₁)) x₁ (v₁ - v₂) = 0 := by
      rw [hQinv, hinner, zero_smul]
    have h0 := injective_fderiv_graphImmersion (hwt1_cd.differentiableAt (by norm_num))
      (hz.trans (map_zero _).symm)
    exact sub_eq_zero.mp h0
  have hDΨ_inj : Function.Injective (fderiv ℝ Ψ (t₁, x₁)) := by
    have hfd : fderiv ℝ Ψ (t₁, x₁) =
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod
          (fderiv ℝ (Function.uncurry Φ) (t₁, x₁)) :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk
        (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    intro ⟨τ₁, v₁⟩ ⟨τ₂, v₂⟩ h
    have hsub : fderiv ℝ Ψ (t₁, x₁) (τ₁ - τ₂, v₁ - v₂) = 0 := by
      have : (τ₁ - τ₂, v₁ - v₂) = (τ₁, v₁) - (τ₂, v₂) := rfl
      rw [this, map_sub, h, sub_self]
    rw [hfd] at hsub
    have hτ : τ₁ - τ₂ = 0 := congrArg Prod.fst hsub
    have hΦ0 : fderiv ℝ (Function.uncurry Φ) (t₁, x₁) (0, v₁ - v₂) = 0 := by
      rw [← hτ]; exact congrArg Prod.snd hsub
    have hslice : fderiv ℝ (Φ t₁) x₁ (v₁ - v₂) = 0 := by
      have hs : HasFDerivAt (Φ t₁) _ x₁ :=
        (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp x₁
          ((hasFDerivAt_const (𝕜 := ℝ) t₁ x₁).prodMk (hasFDerivAt_id x₁))
      rw [hs.fderiv]; exact hΦ0
    have hv : v₁ - v₂ = 0 := hDxΦ_inj (hslice.trans (map_zero _).symm)
    exact Prod.ext (sub_eq_zero.mp hτ) (sub_eq_zero.mp hv)
  have hDΨ_bij : Function.Bijective (fderiv ℝ Ψ (t₁, x₁)) :=
    ⟨hDΨ_inj, LinearMap.injective_iff_surjective.mp hDΨ_inj⟩
  let eΨ : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ (t₁, x₁)).toLinearMap hDΨ_bij).toContinuousLinearEquiv
  have hΨ_fderiv : HasFDerivAt Ψ (eΨ : _ →L[ℝ] _) (t₁, x₁) := by
    have heq : (eΨ : _ →L[ℝ] _) = fderiv ℝ Ψ (t₁, x₁) := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [heq]
    exact (hΨ_cd.differentiableAt (by norm_num)).hasFDerivAt
  let Ψinv := hΨ_cd.localInverse hΨ_fderiv (by norm_num)
  let y₁ : EuclideanSpace ℝ (Fin n) := Φ t₁ x₁
  have hΨinv_cd : ContDiffAt ℝ 4 Ψinv (t₁, y₁) :=
    hΨ_cd.to_localInverse hΨ_fderiv (by norm_num)
  have hΨinv_left : ∀ᶠ p in 𝓝 (t₁, x₁), Ψinv (Ψ p) = p :=
    (hΨ_cd.hasStrictFDerivAt hΨ_fderiv (by norm_num)).eventually_left_inverse
  have hΨinv_right : ∀ᶠ q in 𝓝 (t₁, y₁), Ψ (Ψinv q) = q :=
    (hΨ_cd.hasStrictFDerivAt hΨ_fderiv (by norm_num)).eventually_right_inverse
  have hΨinv_at : Ψinv (t₁, y₁) = (t₁, x₁) :=
    hΨ_cd.localInverse_apply_image hΨ_fderiv (by norm_num)
  let w' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y ↦ (Q (graphImmersion (w s) (Ψinv (s, y)).2)) (Fin.last n)
  have hw'_cd : ContDiffAt ℝ 4 (Function.uncurry w') (t₁, y₁) := by
    have hcomp : ContDiffAt ℝ 4
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          graphImmersion (w q.1) (Ψinv q).2) (t₁, y₁) := by
      have hmap : ContDiffAt ℝ 4
          (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1, (Ψinv q).2)) (t₁, y₁) :=
        contDiffAt_fst.prodMk (contDiffAt_snd.comp (t₁, y₁) hΨinv_cd)
      have hval : (t₁, (Ψinv (t₁, y₁)).2) = (t₁, x₁) := by rw [hΨinv_at]
      have hgi : ContDiffAt ℝ 4
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphImmersion (w p.1) p.2)
          (t₁, (Ψinv (t₁, y₁)).2) := by
        rw [hval]; exact contDiffAt_graphImmersion_joint hw
      exact hgi.comp (t₁, y₁) hmap
    exact ((EuclideanSpace.proj (Fin.last n)).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contDiffAt.comp _ hcomp
  have hgraph_eq : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₁, x₁),
      Q (graphImmersion (w p.1) p.2) = graphImmersion (w' p.1) (Φ p.1 p.2) := by
    filter_upwards [hΨinv_left] with ⟨s, z⟩ hinv
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [graphImmersion_last]
      have hz : (Ψinv (s, Φ s z)).2 = z := congrArg Prod.snd hinv
      simp only [w', hz]
    · rw [graphImmersion_castSucc, horizontalProj_apply_coord]
  -- Gradient of `w' t₁` vanishes at `y₁`.
  have hgrad'_zero : ∇ (w' t₁) y₁ = 0 := by
    have hX1'_diff : DifferentiableAt ℝ (graphImmersion (w' t₁)) y₁ :=
      (contDiffAt_graphImmersion_joint hw'_cd).differentiableAt (by norm_num) |>.comp y₁
        ((differentiableAt_const t₁).prodMk differentiableAt_id)
    have hΦ1_diff : DifferentiableAt ℝ (Φ t₁) x₁ :=
      (hΦ_cd.differentiableAt (by norm_num)).comp x₁
        ((differentiableAt_const t₁).prodMk differentiableAt_id)
    have hslice : (fun z ↦ Q (graphImmersion (w t₁) z)) =ᶠ[𝓝 x₁]
        fun z ↦ graphImmersion (w' t₁) (Φ t₁ z) := by
      have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (t₁, z)) x₁ :=
        continuousAt_const.prodMk continuousAt_id
      exact hc.tendsto.eventually hgraph_eq
    have hfd_eq : Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (graphImmersion (w t₁)) x₁) =
        (fderiv ℝ (graphImmersion (w' t₁)) y₁).comp (fderiv ℝ (Φ t₁) x₁) := by
      have h1 := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x₁
        hX1_diff.hasFDerivAt
      have h2 := hX1'_diff.hasFDerivAt.comp x₁ hΦ1_diff.hasFDerivAt
      exact h1.fderiv.symm.trans (hslice.fderiv_eq.trans h2.fderiv)
    have hDxΦ_surj : Function.Surjective (fderiv ℝ (Φ t₁) x₁) :=
      LinearMap.injective_iff_surjective.mp hDxΦ_inj
    ext i
    obtain ⟨v, hv⟩ := hDxΦ_surj (EuclideanSpace.single i (1 : ℝ))
    have h0 :
        ⟪fderiv ℝ (graphImmersion (w' t₁)) y₁ (EuclideanSpace.single i 1), eLast⟫_ℝ = 0 := by
      rw [← hv, ← ContinuousLinearMap.comp_apply, ← hfd_eq, ContinuousLinearMap.comp_apply,
        ← hQν]
      change ⟪Q (fderiv ℝ (graphImmersion (w t₁)) x₁ v), Q ν₁⟫_ℝ = 0
      rw [Q.inner_map_map]
      exact (Submodule.mem_orthogonal _ _).mp
        (graphUpwardNormal_mem_orthogonal (hwt1_cd.differentiableAt (by norm_num))) _ ⟨v, rfl⟩
    rw [fderiv_graphImmersion ((contDiffAt_time_slice'' hw'_cd).differentiableAt (by norm_num))]
      at h0
    simp only [eLast, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
      Fin.snoc_last] at h0
    rw [gradient_euclidean_apply, PiLp.zero_apply]
    exact h0
  -- Metric transformation `J * g_w⁻¹ * Jᵀ = g_{w'}⁻¹` near `(t₁, x₁)`.
  have hDxΦ_bij_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₁, x₁),
      Function.Bijective (fderiv ℝ (Φ p.1) p.2) := by
    have h1 := hΨinv_left.eventually_nhds
    have h2 := hΦ_cd.eventually (by simp)
    have h3 := (hΨ_cd.continuousAt.tendsto.eventually (hΨinv_cd.eventually (by simp)))
    filter_upwards [h1, h2, h3] with ⟨s, z⟩ hinv hΦp hΨinv_p
    have hslice_inv : (fun u ↦ (Ψinv (s, Φ s u)).2) =ᶠ[𝓝 z] id := by
      have hc : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (s, u)) z :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.tendsto.eventually hinv] with u hu
      exact congrArg Prod.snd hu
    have hΦs_diff : DifferentiableAt ℝ (Φ s) z :=
      (hΦp.differentiableAt (by norm_num)).comp z
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have hψs_diff : DifferentiableAt ℝ (fun y ↦ (Ψinv (s, y)).2) (Φ s z) :=
      (differentiableAt_snd.comp (s, Φ s z)
        (hΨinv_p.differentiableAt (by norm_num))).comp (Φ s z)
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have hcomp : (fderiv ℝ (fun y ↦ (Ψinv (s, y)).2) (Φ s z)).comp (fderiv ℝ (Φ s) z) =
        ContinuousLinearMap.id ℝ _ := by
      have hfd := hψs_diff.hasFDerivAt.comp z hΦs_diff.hasFDerivAt
      exact hfd.fderiv.symm.trans (hslice_inv.fderiv_eq.trans fderiv_id)
    have hinj : Function.Injective (fderiv ℝ (Φ s) z) := by
      intro u₁ u₂ hu
      have h1' := congrArg (fun M ↦ M u₁) hcomp
      have h2' := congrArg (fun M ↦ M u₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1' h2'
      rw [← h1', ← h2', hu]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hmetric_ev : ∀ᶠ z in 𝓝 x₁, ∀ a b : Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun u ↦ Φ t₁ u a) z (EuclideanSpace.single i 1) *
        invGraphMetricMatrix (∇ (w t₁) z) i j *
        fderiv ℝ (fun u ↦ Φ t₁ u b) z (EuclideanSpace.single j 1) =
        invGraphMetricMatrix (∇ (w' t₁) (Φ t₁ z)) a b := by
    have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (t₁, z)) x₁ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.tendsto.eventually hDxΦ_bij_ev,
      hc.tendsto.eventually hgraph_eq.eventually_nhds,
      hwt1_cd.eventually (by simp),
      (hc.tendsto.eventually (hΦ_cd.eventually (by simp))),
      (hc.tendsto.eventually (hΨ_cd.continuousAt.tendsto.eventually
        (hw'_cd.eventually (by simp))))] with z hbij hgeq hwu hΦz hw'z
    have hΦ1_diff : DifferentiableAt ℝ (Φ t₁) z :=
      (hΦz.differentiableAt (by norm_num)).comp z
        ((differentiableAt_const t₁).prodMk differentiableAt_id)
    have hwz_diff : DifferentiableAt ℝ (w t₁) z := hwu.differentiableAt (by norm_num)
    have hw'z_diff : DifferentiableAt ℝ (w' t₁) (Φ t₁ z) :=
      (contDiffAt_time_slice'' hw'z).differentiableAt (by norm_num)
    have hslice : (fun u ↦ Q (graphImmersion (w t₁) u)) =ᶠ[𝓝 z]
        fun u ↦ graphImmersion (w' t₁) (Φ t₁ u) := by
      have hc' : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (t₁, u)) z :=
        continuousAt_const.prodMk continuousAt_id
      exact hc'.tendsto.eventually hgeq
    have hX_diff : DifferentiableAt ℝ (graphImmersion (w t₁)) z := by
      have hrep : graphImmersion (w t₁) = fun u ↦
          (∑ i : Fin n, (u i) • EuclideanSpace.single i.castSucc (1 : ℝ)) +
            w t₁ u • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
        ext u j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [graphImmersion_last, Fin.castSucc_ne_last]
        · simp [graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
      rw [hrep]
      exact (DifferentiableAt.fun_sum fun i _ ↦
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt).smul
          (differentiableAt_const _)).add (hwz_diff.smul (differentiableAt_const _))
    have hX'_diff : DifferentiableAt ℝ (graphImmersion (w' t₁)) (Φ t₁ z) := by
      have hrep : graphImmersion (w' t₁) = fun u ↦
          (∑ i : Fin n, (u i) • EuclideanSpace.single i.castSucc (1 : ℝ)) +
            w' t₁ u • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
        ext u j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [graphImmersion_last, Fin.castSucc_ne_last]
        · simp [graphImmersion_castSucc, Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
      rw [hrep]
      exact (DifferentiableAt.fun_sum fun i _ ↦
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt).smul
          (differentiableAt_const _)).add (hw'z_diff.smul (differentiableAt_const _))
    have hfd_eq : Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (graphImmersion (w t₁)) z) =
        (fderiv ℝ (graphImmersion (w' t₁)) (Φ t₁ z)).comp (fderiv ℝ (Φ t₁) z) := by
      have h1 := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
        hX_diff.hasFDerivAt
      have h2 := hX'_diff.hasFDerivAt.comp z hΦ1_diff.hasFDerivAt
      exact h1.fderiv.symm.trans (hslice.fderiv_eq.trans h2.fderiv)
    let J : Matrix (Fin n) (Fin n) ℝ := fun a i ↦
      fderiv ℝ (fun u ↦ Φ t₁ u a) z (EuclideanSpace.single i 1)
    let Gw : Matrix (Fin n) (Fin n) ℝ := graphMetricMatrix (∇ (w t₁) z)
    let Gw' : Matrix (Fin n) (Fin n) ℝ := graphMetricMatrix (∇ (w' t₁) (Φ t₁ z))
    let Giw : Matrix (Fin n) (Fin n) ℝ := invGraphMetricMatrix (∇ (w t₁) z)
    let Giw' : Matrix (Fin n) (Fin n) ℝ := invGraphMetricMatrix (∇ (w' t₁) (Φ t₁ z))
    have hJ_vec (i : Fin n) : fderiv ℝ (Φ t₁) z (EuclideanSpace.single i 1) =
        ∑ a : Fin n, J a i • EuclideanSpace.single a (1 : ℝ) := by
      ext a
      have hpa := (EuclideanSpace.proj a).hasFDerivAt.comp z hΦ1_diff.hasFDerivAt
      have hcoord : (fderiv ℝ (Φ t₁) z (EuclideanSpace.single i 1)) a = J a i :=
        (congrArg (fun M ↦ M (EuclideanSpace.single i 1)) hpa.fderiv).symm
      simp [Pi.single_apply, hcoord]
    have hJT_G'_J : Jᵀ * Gw' * J = Gw := by
      ext i j
      have hinner : ⟪fderiv ℝ (graphImmersion (w t₁)) z (EuclideanSpace.single i 1),
          fderiv ℝ (graphImmersion (w t₁)) z (EuclideanSpace.single j 1)⟫_ℝ =
          ⟪fderiv ℝ (graphImmersion (w' t₁)) (Φ t₁ z)
              (fderiv ℝ (Φ t₁) z (EuclideanSpace.single i 1)),
            fderiv ℝ (graphImmersion (w' t₁)) (Φ t₁ z)
              (fderiv ℝ (Φ t₁) z (EuclideanSpace.single j 1))⟫_ℝ := by
        rw [← Q.inner_map_map]
        have hi := congrArg (fun M ↦ M (EuclideanSpace.single i 1)) hfd_eq
        have hj := congrArg (fun M ↦ M (EuclideanSpace.single j 1)) hfd_eq
        exact congrArg₂ (inner ℝ) hi hj
      have hinner_single (p q : Fin n) :
          ⟪EuclideanSpace.single p (1 : ℝ), EuclideanSpace.single q (1 : ℝ)⟫_ℝ =
            if p = q then (1 : ℝ) else 0 := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have hlhs : ⟪fderiv ℝ (graphImmersion (w t₁)) z (EuclideanSpace.single i 1),
          fderiv ℝ (graphImmersion (w t₁)) z (EuclideanSpace.single j 1)⟫_ℝ = Gw i j := by
        rw [inner_fderiv_graphImmersion hwz_diff, ← gradient_euclidean_apply,
          ← gradient_euclidean_apply, hinner_single]
        simp only [Gw, graphMetricMatrix_apply]
      have hrhs : ⟪fderiv ℝ (graphImmersion (w' t₁)) (Φ t₁ z)
            (fderiv ℝ (Φ t₁) z (EuclideanSpace.single i 1)),
          fderiv ℝ (graphImmersion (w' t₁)) (Φ t₁ z)
            (fderiv ℝ (Φ t₁) z (EuclideanSpace.single j 1))⟫_ℝ = (Jᵀ * Gw' * J) i j := by
        rw [hJ_vec i, hJ_vec j, map_sum, map_sum, sum_inner]
        simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right,
          inner_fderiv_graphImmersion hw'z_diff, ← gradient_euclidean_apply, hinner_single]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Gw', graphMetricMatrix_apply, RCLike.conj_to_real]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hab : a = b <;> simp [hab] <;> ring
      rw [← hrhs, ← hinner, hlhs]
    -- Invertibility of `J` from `hbij`.
    let Le : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofBijective (fderiv ℝ (Φ t₁) z).toLinearMap hbij
    let Jinv : Matrix (Fin n) (Fin n) ℝ := fun i a ↦ (Le.symm (EuclideanSpace.single a 1)) i
    have hJ_Jinv : J * Jinv = 1 := by
      ext a b
      have heq1 : fderiv ℝ (Φ t₁) z (Le.symm (EuclideanSpace.single b 1)) =
          EuclideanSpace.single b 1 := Le.apply_symm_apply _
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a) heq1
      have hvec : Le.symm (EuclideanSpace.single b 1) =
          ∑ i : Fin n, Jinv i b • EuclideanSpace.single i (1 : ℝ) := by
        ext i; simp [Jinv, Pi.single_apply]
      rw [hvec, map_sum] at hcoord
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul] at hcoord
      have hterm (i : Fin n) : (fderiv ℝ (Φ t₁) z (EuclideanSpace.single i 1)) a = J a i := by
        have hpa := (EuclideanSpace.proj a).hasFDerivAt.comp z hΦ1_diff.hasFDerivAt
        exact (congrArg (fun M ↦ M (EuclideanSpace.single i 1)) hpa.fderiv).symm
      have hcoord' : (∑ i : Fin n, Jinv i b * J a i) = if a = b then (1 : ℝ) else 0 := by
        simpa [hterm, Pi.single_apply, eq_comm] using hcoord
      rw [Matrix.mul_apply, Matrix.one_apply, ← hcoord']
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hmat_id : J * Giw * Jᵀ = Giw' := by
      calc J * Giw * Jᵀ
          = J * Giw * Jᵀ * (Gw' * Giw') := by
              rw [graphMetricMatrix_mul_invGraphMetricMatrix, Matrix.mul_one]
        _ = J * Giw * Jᵀ * Gw' * (1 * Giw') := by simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = J * Giw * Jᵀ * Gw' * ((J * Jinv) * Giw') := by rw [hJ_Jinv]
        _ = J * Giw * (Jᵀ * Gw' * J) * Jinv * Giw' := by simp only [Matrix.mul_assoc]
        _ = J * (Giw * Gw) * Jinv * Giw' := by rw [hJT_G'_J]; simp only [Matrix.mul_assoc]
        _ = J * Jinv * Giw' := by
              rw [invGraphMetricMatrix_mul_graphMetricMatrix, Matrix.mul_one]
        _ = Giw' := by rw [hJ_Jinv, Matrix.one_mul]
    intro a b
    have hab : (J * Giw * Jᵀ) a b = Giw' a b := congrFun (congrFun hmat_id a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hab
    rw [Finset.sum_comm] at hab
    exact hab
  -- `w'` satisfies graphical MCF near `y₁` at time `t₁`.
  have hpde' : ∀ᶠ y in 𝓝 y₁,
      deriv (fun s ↦ w' s y) t₁ =
        graphAreaElement (w' t₁) y * graphMeanCurvature (w' t₁) y := by
    have hψ_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (Ψinv (t₁, y)).2) y₁ :=
      (continuousAt_snd.comp (hΨinv_cd.continuousAt)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hψ_at : (Ψinv (t₁, y₁)).2 = x₁ := congrArg Prod.snd hΨinv_at
    have h1 := hψ_cont.tendsto.eventually (by rw [hψ_at]; exact hpde)
    have h2 := hψ_cont.tendsto.eventually (by rw [hψ_at]; exact hmetric_ev)
    have h3 : ∀ᶠ y in 𝓝 y₁, ContDiffAt ℝ 4 (Function.uncurry w) (t₁, (Ψinv (t₁, y)).2) := by
      have hc : ContinuousAt (fun y ↦ (t₁, (Ψinv (t₁, y)).2)) y₁ :=
        continuousAt_const.prodMk hψ_cont
      exact hc.tendsto.eventually (by rw [hψ_at]; exact hw.eventually (by simp))
    have h4 : ∀ᶠ y in 𝓝 y₁, ContDiffAt ℝ 4 (Function.uncurry Φ) (t₁, (Ψinv (t₁, y)).2) := by
      have hc : ContinuousAt (fun y ↦ (t₁, (Ψinv (t₁, y)).2)) y₁ :=
        continuousAt_const.prodMk hψ_cont
      exact hc.tendsto.eventually (by rw [hψ_at]; exact hΦ_cd.eventually (by simp))
    have h5 : ∀ᶠ y in 𝓝 y₁, ∀ᶠ p in 𝓝 (t₁, (Ψinv (t₁, y)).2),
        Q (graphImmersion (w p.1) p.2) = graphImmersion (w' p.1) (Φ p.1 p.2) := by
      have hc : ContinuousAt (fun y ↦ (t₁, (Ψinv (t₁, y)).2)) y₁ :=
        continuousAt_const.prodMk hψ_cont
      exact hc.tendsto.eventually (by rw [hψ_at]; exact hgraph_eq.eventually_nhds)
    have hc_y : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t₁, y)) y₁ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [h1, h2, h3, h4, h5, hc_y.tendsto.eventually hΨinv_right,
      hc_y.tendsto.eventually (hw'_cd.eventually (by simp))]
      with y hpde_x hmet_x hw_x hΦ_x hgeq_x hrinv hw'_y
    set x := (Ψinv (t₁, y)).2
    have hΦx : Φ t₁ x = y := by
      have h1' : (Ψinv (t₁, y)).1 = t₁ := congrArg Prod.fst hrinv
      have h2' : Φ (Ψinv (t₁, y)).1 (Ψinv (t₁, y)).2 = y := congrArg Prod.snd hrinv
      rwa [h1'] at h2'
    have hLΦ (a : Fin n) : graphicalParabolicOp w (fun s z ↦ Φ s z a) t₁ x = 0 := by
      have heq : (fun s z ↦ Φ s z a) =
          fun s z ↦ ((EuclideanSpace.proj a.castSucc).comp
            Q.toContinuousLinearEquiv.toContinuousLinearMap) (graphImmersion (w s) z) := by
        ext s z; exact horizontalProj_apply_coord _ a
      rw [heq]
      exact graphicalParabolicOp_linear_graphImmersion (hw_x.of_le (by norm_num)) hpde_x _
    have hcomp := (graphicalParabolicOp_comp_map (w := w) (w' := w') (Φ := Φ) (F := w')
      (hΦ_x.of_le (by norm_num)) (by rw [hΦx]; exact hw'_y.of_le (by norm_num))
      hLΦ hmet_x).1
    rw [hΦx] at hcomp
    have hLw'_zero : graphicalParabolicOp w' w' t₁ y = 0 := by
      rw [← hcomp]
      have hev_s : (fun s ↦ w' s (Φ s x)) =ᶠ[𝓝 t₁]
          fun s ↦ (Q (graphImmersion (w s) x)) (Fin.last n) := by
        have hc : ContinuousAt (fun s : ℝ ↦ (s, x)) t₁ :=
          continuousAt_id.prodMk continuousAt_const
        filter_upwards [hc.tendsto.eventually hgeq_x] with s hs
        have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (Fin.last n)) hs
        simpa [graphImmersion_last] using hlast.symm
      have hev_z : (fun z ↦ w' t₁ (Φ t₁ z)) =ᶠ[𝓝 x]
          fun z ↦ (Q (graphImmersion (w t₁) z)) (Fin.last n) := by
        have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (t₁, z)) x :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hc.tendsto.eventually hgeq_x] with z hz
        have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (Fin.last n)) hz
        simpa [graphImmersion_last] using hlast.symm
      have heq_op : graphicalParabolicOp w (fun s z ↦ w' s (Φ s z)) t₁ x =
          graphicalParabolicOp w
            (fun s z ↦ ((EuclideanSpace.proj (Fin.last n)).comp
              Q.toContinuousLinearEquiv.toContinuousLinearMap) (graphImmersion (w s) z)) t₁ x := by
        rw [graphicalParabolicOp_eq, graphicalParabolicOp_eq, hev_s.deriv_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
          (Filter.EventuallyEq.fderiv hev_z).fderiv_eq]
        rfl
      rw [heq_op]
      exact graphicalParabolicOp_linear_graphImmersion (hw_x.of_le (by norm_num)) hpde_x _
    rw [graphicalParabolicOp_eq] at hLw'_zero
    have hH_sum := graphMeanCurvature_eq_sum ((contDiffAt_time_slice'' hw'_y).of_le (by norm_num))
    rw [hH_sum, mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w' t₁) y)]
    simp only [graphHessianMatrix_apply] at hLw'_zero ⊢
    linarith
  -- Invariance of `|A|²` near `(t₁, x₁)`.
  have hA2_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₁, x₁),
      graphSecondFFNormSq (w p.1) p.2 = graphSecondFFNormSq (w' p.1) (Φ p.1 p.2) := by
    filter_upwards [hw.eventually (by simp), hΦ_cd.eventually (by simp),
      hΨ_cd.continuousAt.tendsto.eventually (hw'_cd.eventually (by simp)),
      hDxΦ_bij_ev, hgraph_eq.eventually_nhds] with ⟨s, z⟩ hwp hΦp hw'p hbij hgeq
    have hslice : ∀ᶠ u in 𝓝 z, Q (graphImmersion (w s) u) = graphImmersion (w' s) (Φ s u) := by
      have hc : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (s, u)) z :=
        continuousAt_const.prodMk continuousAt_id
      exact hc.tendsto.eventually hgeq
    exact graphSecondFFNormSq_eq_of_isometry_reparam Q
      ((contDiffAt_time_slice'' hwp).of_le (by norm_num))
      ((contDiffAt_time_slice'' hw'p).of_le (by norm_num))
      ((hΦp.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num))
      hbij hslice
  -- Transfer Simons inequality from `(t₁, y₁)` back to `(t₁, x₁)`.
  have hsimons' := two_mul_graphSecondFFNormSq_mul_parabolicOp_le_at_grad_zero hw'_cd hpde'
    hgrad'_zero
  have hLΦ1 (a : Fin n) : graphicalParabolicOp w (fun s z ↦ Φ s z a) t₁ x₁ = 0 := by
    have heq : (fun s z ↦ Φ s z a) =
        fun s z ↦ ((EuclideanSpace.proj a.castSucc).comp
          Q.toContinuousLinearEquiv.toContinuousLinearMap) (graphImmersion (w s) z) := by
      ext s z; exact horizontalProj_apply_coord _ a
    rw [heq]
    exact graphicalParabolicOp_linear_graphImmersion (hw.of_le (by norm_num)) hpde.self_of_nhds _
  have hcomp_A2 := graphicalParabolicOp_comp_map (w := w) (w' := w') (Φ := Φ)
    (F := fun s y ↦ graphSecondFFNormSq (w' s) y) (hΦ_cd.of_le (by norm_num))
    (contDiffAt_graphSecondFFNormSq_joint hw'_cd) hLΦ1 hmetric_ev.self_of_nhds
  have hA2_at : graphSecondFFNormSq (w t₁) x₁ = graphSecondFFNormSq (w' t₁) y₁ :=
    hA2_ev.self_of_nhds
  have hev_s : (fun s ↦ graphSecondFFNormSq (w s) x₁) =ᶠ[𝓝 t₁]
      fun s ↦ graphSecondFFNormSq (w' s) (Φ s x₁) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hA2_ev
  have hev_z : (fun z ↦ graphSecondFFNormSq (w t₁) z) =ᶠ[𝓝 x₁]
      fun z ↦ graphSecondFFNormSq (w' t₁) (Φ t₁ z) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hA2_ev
  have hL_eq : graphicalParabolicOp w (fun s z ↦ graphSecondFFNormSq (w s) z) t₁ x₁ =
      graphicalParabolicOp w' (fun s y ↦ graphSecondFFNormSq (w' s) y) t₁ y₁ := by
    rw [← hcomp_A2.1, graphicalParabolicOp_eq, graphicalParabolicOp_eq, hev_s.deriv_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
      (Filter.EventuallyEq.fderiv hev_z).fderiv_eq]
  have hgrad_eq : invMetricGradNormSq (∇ (w t₁) x₁) (∇ (graphSecondFFNormSq (w t₁)) x₁) =
      invMetricGradNormSq (∇ (w' t₁) y₁) (∇ (graphSecondFFNormSq (w' t₁)) y₁) := by
    rw [← hcomp_A2.2]
    have hge : ∇ (graphSecondFFNormSq (w t₁)) x₁ =
        ∇ (fun z ↦ graphSecondFFNormSq (w' t₁) (Φ t₁ z)) x₁ := by
      ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply, hev_z.fderiv_eq]
    rw [hge]
  rw [hA2_at, hL_eq, hgrad_eq]
  exact hsimons'


end PaperLib.GeometricFlow
