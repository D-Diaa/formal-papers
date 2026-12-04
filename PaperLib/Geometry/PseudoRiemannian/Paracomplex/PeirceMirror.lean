/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Paracomplex.ProductConnection
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Totally Geodesic Factor Embeddings and Peirce Mirror Symmetry

Totally geodesic factor submanifolds of Riemannian products under product connections and the
Levi-Civita connection, together with the smooth involutive Peirce mirror diffeomorphism and
Riemannian isometry $\tau(x, y) = (y, x)$ on $M \times M$.

## Main declarations

* `PaperLib.Paracomplex.alongCurve_prod_inl`,
  `PaperLib.Paracomplex.alongCurve_prod_inl_eq_zero_iff`,
  `PaperLib.Paracomplex.alongCurve_prod_inr`,
  `PaperLib.Paracomplex.alongCurve_prod_inr_eq_zero_iff`,
  `PaperLib.Paracomplex.isGeodesicCurveOn_prod_inl_iff`,
  `PaperLib.Paracomplex.isGeodesicCurveOn_prod_inr_iff`,
  `PaperLib.Paracomplex.isGeodesicCurve_prod_inl_iff`,
  `PaperLib.Paracomplex.isGeodesicCurve_prod_inr_iff`.
* `PaperLib.Paracomplex.peirceMirrorDiffeomorph`,
  `PaperLib.Paracomplex.peirceMirrorDiffeomorph_image_inl`,
  `PaperLib.Paracomplex.peirceMirrorDiffeomorph_image_inr`,
  `PaperLib.Paracomplex.mfderiv_swap_apply`,
  `PaperLib.Paracomplex.mfderiv_swap_prod_prodVectorField`,
  `PaperLib.Paracomplex.peirceMirrorIsometry`.

## References

* V. Cruceanu, P. Fortuny, and P. M. Gadea, *A Survey on Paracomplex Geometry*, Rocky Mountain J.
  Math. **26** (1996), no. 1, 83–115, DOI: `10.1216/rmjm/1181072105`.
* D. V. Alekseevsky, C. Medori, and A. Tomassini, *Homogeneous para-Kähler Einstein manifolds*,
  Russian Math. Surveys **64** (2009), no. 1, 1–43, DOI: `10.1070/rm2009v064n01abeh004591`.
* K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996, DOI: `10.1007/978-94-017-2089-2`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, New York, 2012,
  DOI: `10.1007/978-1-4419-9982-5`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PaperLib Set
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace PaperLib.Paracomplex

section TotallyGeodesicFactors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]

omit [IsManifold I 2 M] [IsManifold J 2 N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma trivializationAt_prod_apply_snd_pm
    [IsManifold I 1 M] [IsManifold J 1 N]
    {p q : M × N} (hq : q ∈ (extChartAt (I.prod J) p).source)
    (v : TangentSpace (I.prod J) q) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) p ⟨q, v⟩).2 =
      ((trivializationAt E (TangentSpace I) p.1
          ⟨q.1, (tangentSpaceProdEquiv q v).1⟩).2,
        (trivializationAt F (TangentSpace J) p.2
          ⟨q.2, (tangentSpaceProdEquiv q v).2⟩).2) := by
  have hq' : q ∈ (extChartAt (I.prod J) q).source ∩ (extChartAt (I.prod J) p).source :=
    ⟨mem_extChartAt_source q, hq⟩
  rw [TangentBundle.trivializationAt_apply_tangentCoordChange,
    TangentBundle.trivializationAt_apply_tangentCoordChange,
    TangentBundle.trivializationAt_apply_tangentCoordChange,
    tangentCoordChange_prod hq']
  simp only [tangentSpaceProdEquiv_apply]; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma trivializationAt_prod_snd_eventuallyEq_pm
    {σ : Π p : M × N, TangentSpace (I.prod J) p} (p : M × N) :
    ∀ᶠ q in 𝓝 p,
      (trivializationAt (E × F) (TangentSpace (I.prod J)) p ⟨q, σ q⟩).2 =
        ((trivializationAt E (TangentSpace I) p.1
            ⟨q.1, (tangentSpaceProdEquiv q (σ q)).1⟩).2,
          (trivializationAt F (TangentSpace J) p.2
            ⟨q.2, (tangentSpaceProdEquiv q (σ q)).2⟩).2) := by
  filter_upwards [(isOpen_extChartAt_source (I := I.prod J) (x := p)).mem_nhds
    (mem_extChartAt_source p)] with q hq
  exact trivializationAt_prod_apply_snd_pm hq (σ q)

private lemma mdifferentiableAt_zeroSection_pm {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀] (x : M₀) :
    MDiffAt (T% (0 : Π x' : M₀, TangentSpace I₀ x')) x :=
  (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace I₀) (n := 1)).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma derivWithin_prod_const_right {f : ℝ → E} (c : F) (s : Set ℝ) :
    derivWithin (fun t ↦ (f t, c)) s = fun t ↦ (derivWithin f s t, (0 : F)) := by
  funext t; by_cases hu : UniqueDiffWithinAt ℝ s t
  · by_cases hd : DifferentiableWithinAt ℝ f s t
    · exact (hd.hasDerivWithinAt.prodMk (hasDerivWithinAt_const t s c)).derivWithin hu
    · simp only [derivWithin_zero_of_not_differentiableWithinAt hd,
        derivWithin_zero_of_not_differentiableWithinAt
          (fun h : DifferentiableWithinAt ℝ (fun t ↦ (f t, c)) s t ↦ hd h.fst)]; rfl
  · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hu]; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma derivWithin_prod_const_left (c : E) {g : ℝ → F} (s : Set ℝ) :
    derivWithin (fun t ↦ (c, g t)) s = fun t ↦ ((0 : E), derivWithin g s t) := by
  funext t; by_cases hu : UniqueDiffWithinAt ℝ s t
  · by_cases hd : DifferentiableWithinAt ℝ g s t
    · exact ((hasDerivWithinAt_const t s c).prodMk hd.hasDerivWithinAt).derivWithin hu
    · simp only [derivWithin_zero_of_not_differentiableWithinAt hd,
        derivWithin_zero_of_not_differentiableWithinAt
          (fun h : DifferentiableWithinAt ℝ (fun t ↦ (c, g t)) s t ↦ hd h.snd)]; rfl
  · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hu]; rfl

/-- Along $t \mapsto (\gamma(t), x_0)$ in $M \times \{x_0\}$, the covariant derivative of
$(V(t), 0)$ with respect to `PaperLib.CovariantDerivative.prod cov₁ cov₂` equals
$(D_t^{\mathrm{cov}_1} V(t), 0)$. -/
theorem alongCurve_prod_inl
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (x₀ : N) (t : ℝ) :
    alongCurve (PaperLib.CovariantDerivative.prod cov₁ cov₂) (fun r ↦ (γ r, x₀))
        (fun r ↦ (tangentSpaceProdEquiv (γ r, x₀)).symm (V r, 0)) t =
      (tangentSpaceProdEquiv (γ t, x₀)).symm (alongCurve cov₁ γ V t, 0) := by
  let e₁ := trivializationAt E (TangentSpace I) (γ t)
  let e₂ := trivializationAt F (TangentSpace J) x₀
  have hγt : γ t ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hx₀ : x₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) x₀
  apply (tangentSpaceProdEquiv (γ t, x₀)).injective
  rw [alongCurve_apply, alongCurve_apply]; dsimp only
  rw [tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := J) ⟨hγt, hx₀⟩,
    ContinuousLinearEquiv.apply_symm_apply]
  have hsec_coord :
      sectionCoord ℝ (F := E × F) (V := TangentSpace (I.prod J)) (fun r ↦ (γ r, x₀))
        (fun r ↦ (tangentSpaceProdEquiv (γ r, x₀)).symm (V r, 0)) (γ t, x₀) =
        fun r ↦ (sectionCoord ℝ (F := E) (V := TangentSpace I) γ V (γ t) r, (0 : F)) := by
    funext r
    simp only [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    by_cases hr : γ r ∈ e₁.baseSet
    · have hrProd : (γ r, x₀) ∈
          (trivializationAt (E × F) (TangentSpace (I.prod J)) (γ t, x₀)).baseSet := by
        simpa [e₁, e₂] using And.intro hr hx₀
      have hr_ext : (γ r, x₀) ∈ (extChartAt (I.prod J) (γ t, x₀)).source := by
        rw [extChartAt_prod]; exact ⟨by simpa [e₁] using hr, by simp⟩
      simp only [hrProd, show γ r ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet from hr,
        ↓reduceIte]
      rw [trivializationAt_prod_apply_snd_pm hr_ext, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext rfl
        ((congrFun (e₂.coe_linearMapAt_of_mem (R := ℝ) hx₀) 0).symm.trans (map_zero _))
    · have hrProd : (γ r, x₀) ∉
          (trivializationAt (E × F) (TangentSpace (I.prod J)) (γ t, x₀)).baseSet := by
        simpa [e₁, e₂, hx₀] using hr
      simp only [hrProd, show γ r ∉ (trivializationAt E (TangentSpace I) (γ t)).baseSet from hr,
        ↓reduceIte]; rfl
  have hcurve_coord : extChartAt (I.prod J) (γ t, x₀) ∘ (fun r ↦ (γ r, x₀)) =
      fun r ↦ ((extChartAt I (γ t) ∘ γ) r, extChartAt J x₀ x₀) := rfl
  simp only [alongCurveInChartWithin_apply, hsec_coord, hcurve_coord,
    derivWithin_prod_const_right, PaperLib.CovariantDerivative.christoffelMap_prod]
  exact Prod.ext rfl (by simp; rfl)

/-- Vanishing equivalence for parallel transport along $M \times \{x_0\}$ under
`PaperLib.CovariantDerivative.prod cov₁ cov₂`. -/
theorem alongCurve_prod_inl_eq_zero_iff
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (x₀ : N) (t : ℝ) :
    alongCurve (PaperLib.CovariantDerivative.prod cov₁ cov₂) (fun r ↦ (γ r, x₀))
        (fun r ↦ (tangentSpaceProdEquiv (γ r, x₀)).symm (V r, 0)) t = 0 ↔
      alongCurve cov₁ γ V t = 0 := by
  rw [alongCurve_prod_inl, map_eq_zero_iff _ (tangentSpaceProdEquiv (γ t, x₀)).symm.injective]
  simp

/-- Along $t \mapsto (x_0, \gamma(t))$ in $\{x_0\} \times N$, the covariant derivative of
$(0, W(t))$ with respect to `PaperLib.CovariantDerivative.prod cov₁ cov₂` equals
$(0, D_t^{\mathrm{cov}_2} W(t))$. -/
theorem alongCurve_prod_inr
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x₀ : M) (γ : ℝ → N) (W : ∀ t, TangentSpace J (γ t)) (t : ℝ) :
    alongCurve (PaperLib.CovariantDerivative.prod cov₁ cov₂) (fun r ↦ (x₀, γ r))
        (fun r ↦ (tangentSpaceProdEquiv (x₀, γ r)).symm (0, W r)) t =
      (tangentSpaceProdEquiv (x₀, γ t)).symm (0, alongCurve cov₂ γ W t) := by
  let e₁ := trivializationAt E (TangentSpace I) x₀
  let e₂ := trivializationAt F (TangentSpace J) (γ t)
  have hx₀ : x₀ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hγt : γ t ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (γ t)
  apply (tangentSpaceProdEquiv (x₀, γ t)).injective
  rw [alongCurve_apply, alongCurve_apply]; dsimp only
  rw [tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := J) ⟨hx₀, hγt⟩,
    ContinuousLinearEquiv.apply_symm_apply]
  have hsec_coord :
      sectionCoord ℝ (F := E × F) (V := TangentSpace (I.prod J)) (fun r ↦ (x₀, γ r))
        (fun r ↦ (tangentSpaceProdEquiv (x₀, γ r)).symm (0, W r)) (x₀, γ t) =
        fun r ↦ ((0 : E), sectionCoord ℝ (F := F) (V := TangentSpace J) γ W (γ t) r) := by
    funext r
    simp only [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    by_cases hr : γ r ∈ e₂.baseSet
    · have hrProd : (x₀, γ r) ∈
          (trivializationAt (E × F) (TangentSpace (I.prod J)) (x₀, γ t)).baseSet := by
        simpa [e₁, e₂] using And.intro hx₀ hr
      have hr_ext : (x₀, γ r) ∈ (extChartAt (I.prod J) (x₀, γ t)).source := by
        rw [extChartAt_prod]; exact ⟨by simp, by simpa [e₂] using hr⟩
      simp only [hrProd, show γ r ∈ (trivializationAt F (TangentSpace J) (γ t)).baseSet from hr,
        ↓reduceIte]
      rw [trivializationAt_prod_apply_snd_pm hr_ext, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext
        ((congrFun (e₁.coe_linearMapAt_of_mem (R := ℝ) hx₀) 0).symm.trans (map_zero _)) rfl
    · have hrProd : (x₀, γ r) ∉
          (trivializationAt (E × F) (TangentSpace (I.prod J)) (x₀, γ t)).baseSet := by
        simpa [e₁, e₂, hx₀] using hr
      simp only [hrProd, show γ r ∉ (trivializationAt F (TangentSpace J) (γ t)).baseSet from hr,
        ↓reduceIte]; rfl
  have hcurve_coord : extChartAt (I.prod J) (x₀, γ t) ∘ (fun r ↦ (x₀, γ r)) =
      fun r ↦ (extChartAt I x₀ x₀, (extChartAt J (γ t) ∘ γ) r) := rfl
  simp only [alongCurveInChartWithin_apply, hsec_coord, hcurve_coord,
    derivWithin_prod_const_left, PaperLib.CovariantDerivative.christoffelMap_prod]
  exact Prod.ext (by simp; rfl) rfl

/-- Vanishing equivalence for parallel transport along $\{x_0\} \times N$ under
`PaperLib.CovariantDerivative.prod cov₁ cov₂`. -/
theorem alongCurve_prod_inr_eq_zero_iff
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x₀ : M) (γ : ℝ → N) (W : ∀ t, TangentSpace J (γ t)) (t : ℝ) :
    alongCurve (PaperLib.CovariantDerivative.prod cov₁ cov₂) (fun r ↦ (x₀, γ r))
        (fun r ↦ (tangentSpaceProdEquiv (x₀, γ r)).symm (0, W r)) t = 0 ↔
      alongCurve cov₂ γ W t = 0 := by
  rw [alongCurve_prod_inr, map_eq_zero_iff _ (tangentSpaceProdEquiv (x₀, γ t)).symm.injective,
    Prod.mk_eq_zero]; simp

section RiemannianGeodesicSlice
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

private lemma leviCivitaConnection_prod_apply_of_mdifferentiableAt
    {σ : Π p : M × N, TangentSpace (I.prod J) p} {q : M × N}
    (hσ : MDiffAt (T% σ) q) (v : TangentSpace (I.prod J) q) :
    leviCivitaConnection (I.prod J) (M × N) σ q v =
      ((leviCivitaConnection I M).prod (leviCivitaConnection J N)) σ q v := by
  classical
  have hI1 : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hJ1 : IsManifold J 1 N := IsManifold.of_le (n := 2) (by norm_num)
  have h0Prod : MDiffAt (T% (0 : Π z : M × N, TangentSpace (I.prod J) z)) q :=
    (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace (I.prod J)) (n := 1)).mdifferentiableAt
      one_ne_zero
  let e₁ := trivializationAt E (TangentSpace I) q.1
  let e₂ := trivializationAt F (TangentSpace J) q.2
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) q
  have hq₁ : q.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q.1
  have hq₂ : q.2 ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) q.2
  have hqProd : q ∈ eProd.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
  let b₁ := Module.Basis.ofVectorSpace ℝ E
  let b₂ := Module.Basis.ofVectorSpace ℝ F
  let U := e₁.baseSet ×ˢ e₂.baseSet
  have hU : IsOpen U := e₁.open_baseSet.prod e₂.open_baseSet
  have hqU : q ∈ U := ⟨hq₁, hq₂⟩
  let c₁ (i : _) (z : M × N) : ℝ := b₁.coord i (e₁ ⟨z.1, (tangentSpaceProdEquiv z (σ z)).1⟩).2
  let c₂ (j : _) (z : M × N) : ℝ := b₂.coord j (e₂ ⟨z.2, (tangentSpaceProdEquiv z (σ z)).2⟩).2
  let s₁ (i : _) : Π z : M × N, TangentSpace (I.prod J) z := prodVectorField (e₁.localFrame b₁ i) 0
  let s₂ (j : _) : Π z : M × N, TangentSpace (I.prod J) z := prodVectorField 0 (e₂.localFrame b₂ j)
  have hsec_coord :
      MDifferentiableAt (I.prod J) 𝓘(ℝ, E × F) (fun z : M × N ↦ (eProd ⟨z, σ z⟩).2) q :=
    (eProd.mdifferentiableAt_section_iff (I.prod J) σ hqProd).mp hσ
  dsimp only [eProd] at hsec_coord
  have hc₁_diff (i : _) : MDiffAt (c₁ i) q :=
    ((b₁.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
      (by decide : (1 : ℕ∞ω) ≠ 0)).comp q
      (((ContinuousLinearMap.fst ℝ E F).mdifferentiableAt.comp q hsec_coord
        ).congr_of_eventuallyEq ((trivializationAt_prod_snd_eventuallyEq_pm (σ := σ) q).mono
          fun z hz ↦ (congrArg Prod.fst hz).symm))
  have hc₂_diff (j : _) : MDiffAt (c₂ j) q :=
    ((b₂.coord j).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
      (by decide : (1 : ℕ∞ω) ≠ 0)).comp q
      (((ContinuousLinearMap.snd ℝ E F).mdifferentiableAt.comp q hsec_coord
        ).congr_of_eventuallyEq ((trivializationAt_prod_snd_eventuallyEq_pm (σ := σ) q).mono
          fun z hz ↦ (congrArg Prod.snd hz).symm))
  have hf₁ (i : _) : MDiffAt (T% (e₁.localFrame b₁ i)) q.1 :=
    (e₁.contMDiffOn_localFrame_baseSet 1 b₁ i q.1 hq₁).mdifferentiableWithinAt one_ne_zero
      |>.mdifferentiableAt (e₁.open_baseSet.mem_nhds hq₁)
  have hf₂ (j : _) : MDiffAt (T% (e₂.localFrame b₂ j)) q.2 :=
    (e₂.contMDiffOn_localFrame_baseSet 1 b₂ j q.2 hq₂).mdifferentiableWithinAt one_ne_zero
      |>.mdifferentiableAt (e₂.open_baseSet.mem_nhds hq₂)
  have hs₁_diff (i : _) : MDiffAt (T% (s₁ i)) q :=
    mdifferentiableAt_prodVectorField (hf₁ i) (mdifferentiableAt_zeroSection_pm q.2)
  have hs₂_diff (j : _) : MDiffAt (T% (s₂ j)) q :=
    mdifferentiableAt_prodVectorField (mdifferentiableAt_zeroSection_pm q.1) (hf₂ j)
  let sum₁ : Π z : M × N, TangentSpace (I.prod J) z := ∑ i, c₁ i • s₁ i
  let sum₂ : Π z : M × N, TangentSpace (I.prod J) z := ∑ j, c₂ j • s₂ j
  have hlocal_eq : ∀ z ∈ U, σ z = (sum₁ + sum₂) z := by
    intro z hz; apply (tangentSpaceProdEquiv z).injective
    dsimp only [sum₁, sum₂, Pi.add_apply, s₁, s₂]
    simp only [Finset.sum_apply, Pi.smul_apply']
    conv_rhs => rw [map_add, map_sum, map_sum]
    have ht1 (i : _) : tangentSpaceProdEquiv z
        (c₁ i z • prodVectorField (e₁.localFrame b₁ i) (0 : Π y : N, TangentSpace J y) z) =
        (c₁ i z • e₁.symmL ℝ z.1 (b₁ i), 0) := by
      rw [map_smul, tangentSpaceProdEquiv_prodVectorField]
      simp only [Bundle.Trivialization.localFrame, hz.1, ↓reduceDIte, Pi.zero_apply, smul_zero,
        Prod.smul_mk]
      rw [basisAt_apply b₁ hz.1 i]
    have ht2 (j : _) : tangentSpaceProdEquiv z
        (c₂ j z • prodVectorField (0 : Π x : M, TangentSpace I x) (e₂.localFrame b₂ j) z) =
        (0, c₂ j z • e₂.symmL ℝ z.2 (b₂ j)) := by
      rw [map_smul, tangentSpaceProdEquiv_prodVectorField]
      simp only [Bundle.Trivialization.localFrame, hz.2, ↓reduceDIte, Pi.zero_apply, smul_zero,
        Prod.smul_mk]
      rw [basisAt_apply b₂ hz.2 j]
    simp_rw [ht1, ht2]
    have hsum1_eq : (∑ x, (c₁ x z • e₁.symmL ℝ z.1 (b₁ x), (0 : TangentSpace J z.2))) =
        (∑ x, c₁ x z • e₁.symmL ℝ z.1 (b₁ x), 0) := by
      induction (Finset.univ : Finset (Basis.ofVectorSpaceIndex ℝ E))
          using Finset.cons_induction with
      | empty => rfl
      | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Prod.mk_add_mk, add_zero]
    have hsum2_eq : (∑ x, ((0 : TangentSpace I z.1), c₂ x z • e₂.symmL ℝ z.2 (b₂ x))) =
        (0, ∑ x, c₂ x z • e₂.symmL ℝ z.2 (b₂ x)) := by
      induction (Finset.univ : Finset (Basis.ofVectorSpaceIndex ℝ F))
          using Finset.cons_induction with
      | empty => rfl
      | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Prod.mk_add_mk, zero_add]
    rw [hsum1_eq, hsum2_eq, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext ?_ ?_
    · symm
      calc ∑ i, c₁ i z • e₁.symmL ℝ z.1 (b₁ i)
          = ∑ i, e₁.symmL ℝ z.1
              (b₁.repr (e₁ ⟨z.1, (tangentSpaceProdEquiv z (σ z)).1⟩).2 i • b₁ i) :=
            Finset.sum_congr rfl fun i _ ↦ ((e₁.symmL ℝ z.1).map_smul _ _).symm
        _ = e₁.symmL ℝ z.1 (e₁ ⟨z.1, (tangentSpaceProdEquiv z (σ z)).1⟩).2 := by
            rw [← map_sum, b₁.sum_repr]
        _ = (tangentSpaceProdEquiv z (σ z)).1 := by
            rw [← e₁.continuousLinearMapAt_apply_of_mem (R := ℝ) hz.1,
              e₁.symmL_continuousLinearMapAt hz.1]
    · symm
      calc ∑ j, c₂ j z • e₂.symmL ℝ z.2 (b₂ j)
          = ∑ j, e₂.symmL ℝ z.2
              (b₂.repr (e₂ ⟨z.2, (tangentSpaceProdEquiv z (σ z)).2⟩).2 j • b₂ j) :=
            Finset.sum_congr rfl fun j _ ↦ ((e₂.symmL ℝ z.2).map_smul _ _).symm
        _ = e₂.symmL ℝ z.2 (e₂ ⟨z.2, (tangentSpaceProdEquiv z (σ z)).2⟩).2 := by
            rw [← map_sum, b₂.sum_repr]
        _ = (tangentSpaceProdEquiv z (σ z)).2 := by
            rw [← e₂.continuousLinearMapAt_apply_of_mem (R := ℝ) hz.2,
              e₂.symmL_continuousLinearMapAt hz.2]
  have hadd_sec {τ₁ τ₂ : Π z : M × N, TangentSpace (I.prod J) z}
      (h₁ : MDiffAt (T% τ₁) q) (h₂ : MDiffAt (T% τ₂) q) : MDiffAt (T% (τ₁ + τ₂)) q := by
    refine (eProd.mdifferentiableAt_section_iff (I.prod J) _ hqProd).mpr ?_
    refine (((eProd.mdifferentiableAt_section_iff (I.prod J) _ hqProd).mp h₁).add
      ((eProd.mdifferentiableAt_section_iff (I.prod J) _ hqProd).mp h₂)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hqProd) fun z hz ↦
        (eProd.linear ℝ hz).map_add (τ₁ z) (τ₂ z))
  have hsum1 : MDiffAt (T% sum₁) q := by
    dsimp only [sum₁]
    induction (Finset.univ : Finset (Basis.ofVectorSpaceIndex ℝ E))
        using Finset.induction_on with
    | empty => simpa using h0Prod
    | @insert a _ ha ih =>
      rw [Finset.sum_insert ha]; exact hadd_sec ((hc₁_diff a).smul_section (hs₁_diff a)) ih
  have hsum2 : MDiffAt (T% sum₂) q := by
    dsimp only [sum₂]
    induction (Finset.univ : Finset (Basis.ofVectorSpaceIndex ℝ F))
        using Finset.induction_on with
    | empty => simpa using h0Prod
    | @insert a _ ha ih =>
      rw [Finset.sum_insert ha]; exact hadd_sec ((hc₂_diff a).smul_section (hs₂_diff a)) ih
  let hlc := (leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv
  let hpr :=
    ((leviCivitaConnection I M).prod (leviCivitaConnection J N)).isCovariantDerivativeOnUniv
  have hloc := Filter.eventually_of_mem (hU.mem_nhds hqU) hlocal_eq
  rw [hlc.congr_of_eventuallyEq hσ (hadd_sec hsum1 hsum2) Filter.univ_mem hloc,
    hpr.congr_of_eventuallyEq hσ (hadd_sec hsum1 hsum2) Filter.univ_mem hloc,
    hlc.add hsum1 hsum2 (mem_univ q), hpr.add hsum1 hsum2 (mem_univ q)]
  dsimp only [sum₁, sum₂]
  rw [covariantDerivative_sum hlc (τ := fun i ↦ c₁ i • s₁ i) (mem_univ q)
      (fun i _ ↦ (hc₁_diff i).smul_section (hs₁_diff i)),
    covariantDerivative_sum hlc (τ := fun j ↦ c₂ j • s₂ j) (mem_univ q)
      (fun j _ ↦ (hc₂_diff j).smul_section (hs₂_diff j)),
    covariantDerivative_sum hpr (τ := fun i ↦ c₁ i • s₁ i) (mem_univ q)
      (fun i _ ↦ (hc₁_diff i).smul_section (hs₁_diff i)),
    covariantDerivative_sum hpr (τ := fun j ↦ c₂ j • s₂ j) (mem_univ q)
      (fun j _ ↦ (hc₂_diff j).smul_section (hs₂_diff j))]
  simp only [add_apply, sum_apply]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariantDerivative_smul_section_apply (leviCivitaConnection (I.prod J) (M × N))
        (hc₁_diff i) (hs₁_diff i) v,
      covariantDerivative_smul_section_apply
        ((leviCivitaConnection I M).prod (leviCivitaConnection J N)) (hc₁_diff i) (hs₁_diff i) v]
    congr 2; apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (hf₁ i)
      (mdifferentiableAt_zeroSection_pm q.2),
      PaperLib.CovariantDerivative.prod_prodVectorField_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariantDerivative_smul_section_apply (leviCivitaConnection (I.prod J) (M × N))
        (hc₂_diff j) (hs₂_diff j) v,
      covariantDerivative_smul_section_apply
        ((leviCivitaConnection I M).prod (leviCivitaConnection J N)) (hc₂_diff j) (hs₂_diff j) v]
    congr 2; apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (mdifferentiableAt_zeroSection_pm q.1) (hf₂ j),
      PaperLib.CovariantDerivative.prod_prodVectorField_apply]

private lemma christoffelMap_leviCivita_prod_eq (q : M × N) (u w : E × F) :
    christoffelMap (Module.finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
        (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) q).baseSet)) q u w =
    christoffelMap (Module.finBasis ℝ (E × F))
      ((PaperLib.CovariantDerivative.prod (leviCivitaConnection I M)
        (leviCivitaConnection J N)).isCovariantDerivativeOn
        (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) q).baseSet)) q u w := by
  let bProd := Module.finBasis ℝ (E × F)
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) q
  have hbase : q ∈ eProd.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
  rw [christoffelMap_apply bProd _, christoffelMap_apply bProd _,
    christoffelForm_apply bProd _ hbase, christoffelForm_apply bProd _ hbase]
  congr 1; simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; ext v
  exact leviCivitaConnection_prod_apply_of_mdifferentiableAt
    ((eProd.contMDiffOn_localFrame_baseSet 1 bProd i q hbase).mdifferentiableWithinAt
      one_ne_zero |>.mdifferentiableAt (eProd.open_baseSet.mem_nhds hbase)) v

/-- **Totally geodesic first factor $M \times \{x_0\}$**: $\gamma$ is a geodesic of $(M, g)$ on $s$
iff $t \mapsto (\gamma(t), x_0)$ is a geodesic of $(M \times N, g \times g)$ on $s$. -/
theorem isGeodesicCurveOn_prod_inl_iff (γ : ℝ → M) (x₀ : N) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn (I.prod J) (fun t ↦ (γ t, x₀)) s ↔ IsGeodesicCurveOn I γ s := by
  have hcurve (r : ℝ) : extChartAt (I.prod J) (γ r, x₀) ∘ (fun t ↦ (γ t, x₀)) =
      fun t ↦ ((extChartAt I (γ r) ∘ γ) t, extChartAt J x₀ x₀) := rfl
  rw [isGeodesicCurveOn_iff_chart hs, isGeodesicCurveOn_iff_chart hs]
  refine ⟨fun h ↦ ⟨(contMDiffOn_fst (I := I) (J := J) (s := univ)).comp h.1 (fun _ _ ↦ mem_univ _),
      fun r hr ↦ by
        have hc := h.2 r hr
        rw [christoffelMap_leviCivita_prod_eq, hcurve, derivWithin_prod_const_right,
          derivWithin_prod_const_right, PaperLib.CovariantDerivative.christoffelMap_prod] at hc
        exact congrArg Prod.fst hc⟩,
    fun h ↦ ⟨h.1.prodMk contMDiffOn_const, fun r hr ↦ by
        rw [christoffelMap_leviCivita_prod_eq, hcurve, derivWithin_prod_const_right,
          derivWithin_prod_const_right, PaperLib.CovariantDerivative.christoffelMap_prod]
        exact Prod.ext (h.2 r hr) (by simp)⟩⟩

/-- **Totally geodesic second factor $\{x_0\} \times N$**: $\gamma$ is a geodesic of $(N, g)$ on
$s$ iff $t \mapsto (x_0, \gamma(t))$ is a geodesic of $(M \times N, g \times g)$ on $s$. -/
theorem isGeodesicCurveOn_prod_inr_iff (x₀ : M) (γ : ℝ → N) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn (I.prod J) (fun t ↦ (x₀, γ t)) s ↔ IsGeodesicCurveOn J γ s := by
  have hcurve (r : ℝ) : extChartAt (I.prod J) (x₀, γ r) ∘ (fun t ↦ (x₀, γ t)) =
      fun t ↦ (extChartAt I x₀ x₀, (extChartAt J (γ r) ∘ γ) t) := rfl
  rw [isGeodesicCurveOn_iff_chart hs, isGeodesicCurveOn_iff_chart hs]
  refine ⟨fun h ↦ ⟨(contMDiffOn_snd (I := I) (J := J) (s := univ)).comp h.1 (fun _ _ ↦ mem_univ _),
      fun r hr ↦ by
        have hc := h.2 r hr
        rw [christoffelMap_leviCivita_prod_eq, hcurve, derivWithin_prod_const_left,
          derivWithin_prod_const_left, PaperLib.CovariantDerivative.christoffelMap_prod] at hc
        exact congrArg Prod.snd hc⟩,
    fun h ↦ ⟨contMDiffOn_const.prodMk h.1, fun r hr ↦ by
        rw [christoffelMap_leviCivita_prod_eq, hcurve, derivWithin_prod_const_left,
          derivWithin_prod_const_left, PaperLib.CovariantDerivative.christoffelMap_prod]
        exact Prod.ext (by simp) (h.2 r hr)⟩⟩

/-- All-time geodesic equivalence for the first factor $M \times \{x_0\}$. -/
theorem isGeodesicCurve_prod_inl_iff (γ : ℝ → M) (x₀ : N) :
    IsGeodesicCurve (I.prod J) (fun t ↦ (γ t, x₀)) ↔ IsGeodesicCurve I γ := by
  simpa only [← isGeodesicCurveOn_univ] using isGeodesicCurveOn_prod_inl_iff γ x₀ uniqueDiffOn_univ

/-- All-time geodesic equivalence for the second factor $\{x_0\} \times N$. -/
theorem isGeodesicCurve_prod_inr_iff (x₀ : M) (γ : ℝ → N) :
    IsGeodesicCurve (I.prod J) (fun t ↦ (x₀, γ t)) ↔ IsGeodesicCurve J γ := by
  simpa only [← isGeodesicCurveOn_univ] using isGeodesicCurveOn_prod_inr_iff x₀ γ uniqueDiffOn_univ

end RiemannianGeodesicSlice
end TotallyGeodesicFactors

section PeirceMirror
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The **Peirce mirror involution** $\tau(x, y) = (y, x)$ on $M \times M$, realized as a smooth
involutive diffeomorphism $(M \times M) \simeqₘ^{\infty} (M \times M)$. -/
def peirceMirrorDiffeomorph (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : (M × M) ≃ₘ⟮I.prod I, I.prod I⟯ (M × M) :=
  Diffeomorph.prodComm I I M M ∞

section PeirceMirrorProps
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

@[simp] theorem coe_peirceMirrorDiffeomorph :
    ⇑(peirceMirrorDiffeomorph I M) = (Prod.swap : M × M → M × M) :=
  Diffeomorph.coe_prodComm I I M M ∞

theorem peirceMirrorDiffeomorph_involutive : Function.Involutive (peirceMirrorDiffeomorph I M) :=
  fun p ↦ Prod.swap_swap p

@[simp] theorem peirceMirrorDiffeomorph_symm :
    (peirceMirrorDiffeomorph I M).symm = peirceMirrorDiffeomorph I M :=
  Diffeomorph.prodComm_symm I I M M ∞

/-- The Peirce mirror exchanges $M \times \{x_0\}$ with $\{x_0\} \times M$. -/
theorem peirceMirrorDiffeomorph_image_inl (x₀ : M) :
    (peirceMirrorDiffeomorph I M) '' Set.range (fun x : M ↦ (x, x₀)) =
      Set.range (fun y : M ↦ (x₀, y)) := by rw [← Set.range_comp]; rfl

/-- The Peirce mirror exchanges $\{x_0\} \times M$ with $M \times \{x_0\}$. -/
theorem peirceMirrorDiffeomorph_image_inr (x₀ : M) :
    (peirceMirrorDiffeomorph I M) '' Set.range (fun y : M ↦ (x₀, y)) =
      Set.range (fun x : M ↦ (x, x₀)) := by rw [← Set.range_comp]; rfl

/-- Differential of `Prod.swap` on $M \times M$: $d\tau_{(x,y)}(u, v) = (v, u)$. -/
theorem mfderiv_swap_apply (p : M × M) (v : TangentSpace (I.prod I) p) :
    tangentSpaceProdEquiv (Prod.swap p) (mfderiv (I.prod I) (I.prod I) Prod.swap p v) =
      ((tangentSpaceProdEquiv p v).2, (tangentSpaceProdEquiv p v).1) := by
  have hmf : mfderiv (I.prod I) (I.prod I) Prod.swap p =
      (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace I p.2)).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace I p.2)) :=
    ((hasMFDerivAt_snd p).prodMk (hasMFDerivAt_fst p)).mfderiv
  simp only [hmf, tangentSpaceProdEquiv_apply]; rfl

/-- The Peirce mirror $\tau(x, y) = (y, x)$ intertwines
`PaperLib.CovariantDerivative.prod cov covDual` with `PaperLib.CovariantDerivative.prod covDual cov`
on product vector fields. -/
theorem mfderiv_swap_prod_prodVectorField [IsManifold I ∞ M]
    (cov covDual : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Y₁ Y₂ : Π x : M, TangentSpace I x) (p : M × M) (v : TangentSpace (I.prod I) p) :
    mfderiv (I.prod I) (I.prod I) Prod.swap p
        ((PaperLib.CovariantDerivative.prod cov covDual) (prodVectorField Y₁ Y₂) p v) =
      (PaperLib.CovariantDerivative.prod covDual cov) (prodVectorField Y₂ Y₁) (Prod.swap p)
        (mfderiv (I.prod I) (I.prod I) Prod.swap p v) := by
  apply (tangentSpaceProdEquiv (Prod.swap p)).injective
  rw [mfderiv_swap_apply, PaperLib.CovariantDerivative.prod_prodVectorField_apply,
    PaperLib.CovariantDerivative.prod_prodVectorField_apply, mfderiv_swap_apply]; rfl

end PeirceMirrorProps

/-- Under the product Riemannian metric $g \times g$, the Peirce mirror $\tau(x, y) = (y, x)$ is a
smooth involutive **Riemannian isometry** `peirceMirrorIsometry I M`. -/
def peirceMirrorIsometry (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    TauCeti.RiemannianIsometry (I.prod I) (I.prod I) (M × M) (M × M) where
  toDiffeomorph := peirceMirrorDiffeomorph I M
  inner_mfderiv' p v w := by
    change inner ℝ (mfderiv (I.prod I) (I.prod I) Prod.swap p v)
      (mfderiv (I.prod I) (I.prod I) Prod.swap p w) = inner ℝ v w
    rw [inner_tangentSpace_prod, inner_tangentSpace_prod p, mfderiv_swap_apply, mfderiv_swap_apply]
    simp only [tangentSpaceProdEquiv_apply, Prod.fst_swap, Prod.snd_swap]; exact add_comm _ _

@[simp] theorem coe_peirceMirrorIsometry {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    ⇑(peirceMirrorIsometry I M) = (Prod.swap : M × M → M × M) := by
  exact coe_peirceMirrorDiffeomorph

@[simp] theorem peirceMirrorIsometry_symm {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    (peirceMirrorIsometry I M).symm = peirceMirrorIsometry I M :=
  TauCeti.RiemannianIsometry.ext fun p ↦ by
    rw [TauCeti.RiemannianIsometry.coe_symm]
    exact congrArg (· p) (peirceMirrorDiffeomorph_symm (I := I) (M := M))

/-- Concrete non-vacuity witness on $\mathbb{R}^2 \times \mathbb{R}^2$:
`prodParacomplexStructure` is an involutive smooth almost paracomplex structure with nontrivial
complementary $\pm\omega$-eigenbundles $T^{1,0}$ and $T^{0,1}$, the factor embeddings are totally
geodesic, and `peirceMirrorIsometry` is an involutive Riemannian isometry. -/
private theorem paracomplex_euclidean_prod_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let K := prodParacomplexStructure 𝓘(ℝ, E₂) E₂; let p₀ : E₂ × E₂ := (0, 0)
    (∀ v, K p₀ (K p₀ v) = v) ∧ IsCompl (K.tangentOneZero p₀) (K.tangentZeroOne p₀) ∧
      (∀ c : ℝ, IsGeodesicCurve (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂))
        (fun t : ℝ ↦ (t • EuclideanSpace.single (0 : Fin 2) c, (0 : E₂)))) ∧
      (peirceMirrorIsometry 𝓘(ℝ, E₂) E₂).symm = peirceMirrorIsometry 𝓘(ℝ, E₂) E₂ := by
  intro E₂ K p₀
  refine ⟨fun v ↦ K.apply_apply p₀ v, K.isCompl_tangentOneZero_tangentZeroOne p₀, fun c ↦ ?_,
    peirceMirrorIsometry_symm⟩
  rw [isGeodesicCurve_prod_inl_iff]
  simpa using isGeodesicCurve_add_smul (0 : E₂) (EuclideanSpace.single (0 : Fin 2) c)

end PeirceMirror
end PaperLib.Paracomplex
