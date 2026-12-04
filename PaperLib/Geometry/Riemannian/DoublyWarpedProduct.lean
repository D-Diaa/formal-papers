/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Doubly warped products of Riemannian manifolds

Given Riemannian manifolds `M` and `N` and nowhere-vanishing functions `f : N → ℝ` and `h : M → ℝ`,
the *doubly warped product* `M_f ×_h N` is `M × N` equipped with the Riemannian metric

`⟪(u₁, u₂), (v₁, v₂)⟫ = f(y)² ⟪u₁, v₁⟫ + h(x)² ⟪u₂, v₂⟫`

at `(x, y)`. Horizontal slices `M × {y}` carry `f(y)² g_M`, vertical fibres `{x} × N` carry
`h(x)² g_N`, and the two distributions are orthogonal. Setting `f ≡ 1` recovers singly warped
products (`TauCeti.Manifold.IsWarpedProduct`), setting `f ≡ 1` and `h ≡ 1` recovers direct
products, and constant warping functions `f ≡ c_f ≠ 0` or `h ≡ c_h ≠ 0` reduce to singly warped or
direct products with factor metrics rescaled by `c_f²` and `c_h²`.

Following `TauCeti.Geometry.Manifold.Riemannian.WarpedProd`, `IsDoublyWarpedProduct I J f h`
asserts that the installed `RiemannianBundle` on `M × N` has this form. Where either warping
function vanishes, positive definiteness forces the corresponding factor tangent space to be
trivial, so the gradient, Koszul, Levi-Civita, and divergence formulas hold unconditionally.

## Main declarations

* `Bundle.RiemannianMetric.doublyWarpedProdTangentSpace` and
  `Bundle.ContMDiffRiemannianMetric.doublyWarpedProdTangentSpace`: the doubly warped product of
  two Riemannian (or `C^n` Riemannian) metrics.
* `TauCeti.Manifold.IsDoublyWarpedProduct`, `isDoublyWarpedProduct_of_eq`,
  `isContMDiffRiemannianBundle`, `tangentSpaceProdLinearIsometryEquiv`,
  `eq_zero_of_left_warping_eq_zero`, and `eq_zero_of_right_warping_eq_zero`.
* `TauCeti.Manifold.IsDoublyWarpedProduct.isWarpedProduct_of_left_eq_one`,
  `isProdMetric_of_eq_one`, and constant-warping reductions with `c²`-rescaled factor metrics.
* `TauCeti.Manifold.IsDoublyWarpedProduct.tangentSpaceProdEquiv_mgradient_comp_fst`,
  `tangentSpaceProdEquiv_mgradient_comp_snd`, `norm_sq_mgradient_comp_fst`, and
  `norm_sq_mgradient_comp_snd`.
* `TauCeti.Manifold.IsDoublyWarpedProduct.koszul_prodVectorField`,
  `tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField`, and horizontal/vertical block
  specializations.
* `TauCeti.Manifold.IsDoublyWarpedProduct.divergence_prodVectorField`,
  `divergence_prodVectorField_zero`, and `divergence_zero_prodVectorField`.

## References

* B. Ünal, *Doubly warped products*, Differential Geom. Appl. 15 (2001), 253–263.
* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7.
-/

public section

open Bundle Bornology CovariantDerivative FiberBundle Manifold Set VectorField
open scoped Bundle ContDiff Manifold

noncomputable section

/-! ### Doubly warped product metrics -/

namespace Bundle.RiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private def doublyWarpedProdTangentInner
    (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (f : N → ℝ) (h : M → ℝ)
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (p : M × N) :
    TangentSpace (I.prod J) p →L[ℝ] TangentSpace (I.prod J) p →L[ℝ] ℝ :=
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((f p.2 ^ 2 • g₁.inner p.1).prodMap (h p.1 ^ 2 • g₂.inner p.2)))

private theorem doublyWarpedProdTangentInner_apply
    (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (f : N → ℝ) (h : M → ℝ)
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    doublyWarpedProdTangentInner g₁ f h g₂ p v w =
      f p.2 ^ 2 * g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        h p.1 ^ 2 * g₂.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  (rfl)

/-- The doubly warped product of Riemannian metrics `g₁` on `M` and `g₂` on `N` with
nowhere-vanishing warping functions `f : N → ℝ` and `h : M → ℝ`: at `(x, y)` the inner product of
`(v₁, v₂)` and `(w₁, w₂)` is `f(y)² g₁ x v₁ w₁ + h(x)² g₂ y v₂ w₂`. -/
def doublyWarpedProdTangentSpace
    (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ∀ y, f y ≠ 0) (h : M → ℝ) (hh : ∀ x, h x ≠ 0)
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) :
    RiemannianMetric (fun p : M × N ↦ TangentSpace (I.prod J) p) where
  inner := doublyWarpedProdTangentInner g₁ f h g₂
  symm p v w := by
    rw [doublyWarpedProdTangentInner_apply, doublyWarpedProdTangentInner_apply, g₁.symm, g₂.symm]
  pos p v hv := by
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
    rw [doublyWarpedProdTangentInner_apply]
    have hev : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    have hf₂ : 0 < f p.2 ^ 2 := sq_pos_of_ne_zero (hf p.2)
    have hh₂ : 0 < h p.1 ^ 2 := sq_pos_of_ne_zero (hh p.1)
    rcases eq_or_ne (e v).1 0 with h₁ | h₁
    · rw [h₁, map_zero, mul_zero, zero_add]
      exact mul_pos hh₂ (g₂.pos p.2 _ fun h₂ ↦ hev (Prod.ext h₁ h₂))
    · exact add_pos_of_pos_of_nonneg (mul_pos hf₂ (g₁.pos p.1 _ h₁))
        (mul_nonneg hh₂.le ((g₂.toCore p.2).re_inner_nonneg _))
  continuousAt p := by
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
    have h₁ : ContinuousAt (fun v ↦ g₁.inner p.1 (e v).1 (e v).1) 0 :=
      (g₁.continuousAt p.1).comp_of_eq (continuous_fst.comp e.continuous).continuousAt (by simp)
    have h₂ : ContinuousAt (fun v ↦ g₂.inner p.2 (e v).2 (e v).2) 0 :=
      (g₂.continuousAt p.2).comp_of_eq (continuous_snd.comp e.continuous).continuousAt (by simp)
    simp only [doublyWarpedProdTangentInner_apply]
    exact (continuousAt_const.mul h₁).add (continuousAt_const.mul h₂)
  isVonNBounded p := by
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
    set c₁ := |f p.2|; set c₂ := |h p.1|
    have hc₁ : 0 < c₁ := abs_pos.mpr (hf p.2)
    have hc₂ : 0 < c₂ := abs_pos.mpr (hh p.1)
    refine (((g₁.isVonNBounded p.1).prod (g₂.isVonNBounded p.2)).image
      (e.symm.toContinuousLinearMap.comp
        ((c₁⁻¹ • ContinuousLinearMap.id ℝ _).prodMap
          (c₂⁻¹ • ContinuousLinearMap.id ℝ _)))).subset fun v hv ↦ ?_
    rw [mem_ofPred_eq, doublyWarpedProdTangentInner_apply] at hv
    refine ⟨(c₁ • (e v).1, c₂ • (e v).2), ⟨?_, ?_⟩,
      by simp [smul_smul, inv_mul_cancel₀ hc₁.ne', inv_mul_cancel₀ hc₂.ne']⟩
    · have hle := lt_of_le_of_lt (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg _) ((g₂.toCore p.2).re_inner_nonneg _))) hv
      simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul]; rwa [← mul_assoc, ← sq, sq_abs]
    · have hle := lt_of_le_of_lt (le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg _) ((g₁.toCore p.1).re_inner_nonneg _))) hv
      simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul]; rwa [← mul_assoc, ← sq, sq_abs]

@[simp]
theorem doublyWarpedProdTangentSpace_inner
    (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ∀ y, f y ≠ 0) (h : M → ℝ) (hh : ∀ x, h x ≠ 0)
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    (g₁.doublyWarpedProdTangentSpace f hf h hh g₂).inner p v w =
      f p.2 ^ 2 * g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        h p.1 ^ 2 * g₂.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  (rfl)

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {n : ℕ∞ω}

private theorem contMDiff_doublyWarpedProdTangentInner
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ) n f) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) n h)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] E × F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (E × F →L[ℝ] E × F →L[ℝ] ℝ) p
        (RiemannianMetric.doublyWarpedProdTangentInner g₁.toRiemannianMetric f h
          g₂.toRiemannianMetric p)) :=
  fun p₀ ↦ by
    rw [contMDiffAt_section_iff]
    have h₁ := g₁.contMDiff p₀.1; have h₂ := g₂.contMDiff p₀.2
    rw [contMDiffAt_section_iff] at h₁ h₂
    have hf₂ : ContMDiffAt (I.prod J) 𝓘(ℝ) n (fun q : M × N ↦ f q.2 ^ 2) p₀ :=
      ((hf p₀.2).comp p₀ contMDiffAt_snd).pow 2
    have hh₂ : ContMDiffAt (I.prod J) 𝓘(ℝ) n (fun q : M × N ↦ h q.1 ^ 2) p₀ :=
      ((hh p₀.1).comp p₀ contMDiffAt_fst).pow 2
    have hmap := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
        ((E →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) ≃L[ℝ] (E × F →L[ℝ] ℝ)).toContinuousLinearMap)
      |>.clm_comp ((hf₂.smul (h₁.comp p₀ contMDiffAt_fst)).clm_prodMap
        (hh₂.smul (h₂.comp p₀ contMDiffAt_snd)))
    apply hmap.congr_of_eventuallyEq
    filter_upwards [(trivializationAt (E × F) (TangentSpace (I.prod J) : M × N → Type _)
      p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × F)
        (TangentSpace (I.prod J) : M × N → Type _) p₀)] with q hq
    have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
    have hq₂ : q.2 ∈ (trivializationAt F (TangentSpace J : N → Type _) p₀.2).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.2
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
      ContinuousLinearMap.coprodEquivL_apply_apply, Pi.smul_apply', smul_apply, smul_eq_mul]
    rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp), inCoordinates_apply_eq₂ hq₂ hq₂ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply, RiemannianMetric.doublyWarpedProdTangentInner_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₂, ← Trivialization.symmL_apply (R := ℝ) _ hq₂]
    have hq' : q ∈ (chartAt (ModelProd H G) p₀).source := by simpa using hq
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
      TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq']
    rfl

/-- The doubly warped product of `C^n` Riemannian metrics on `M` and `N` with nowhere-vanishing
`C^n` warping functions `f : N → ℝ` and `h : M → ℝ` is a `C^n` Riemannian metric on `M × N`. -/
def doublyWarpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) n f) (hf₀ : ∀ y, f y ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) n h) (hh₀ : ∀ x, h x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    ContMDiffRiemannianMetric (I.prod J) n (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
  { g₁.toRiemannianMetric.doublyWarpedProdTangentSpace f hf₀ h hh₀ g₂.toRiemannianMetric with
    contMDiff := contMDiff_doublyWarpedProdTangentInner g₁ hf hh g₂ }

@[simp]
theorem doublyWarpedProdTangentSpace_inner
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) n f) (hf₀ : ∀ y, f y ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) n h) (hh₀ : ∀ x, h x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    (g₁.doublyWarpedProdTangentSpace f hf hf₀ h hh hh₀ g₂).inner p v w =
      f p.2 ^ 2 * g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        h p.1 ^ 2 * g₂.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  (rfl)

@[simp]
theorem doublyWarpedProdTangentSpace_toRiemannianMetric
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) n f) (hf₀ : ∀ y, f y ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) n h) (hh₀ : ∀ x, h x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    (g₁.doublyWarpedProdTangentSpace f hf hf₀ h hh hh₀ g₂).toRiemannianMetric =
      g₁.toRiemannianMetric.doublyWarpedProdTangentSpace f hf₀ h hh₀ g₂.toRiemannianMetric :=
  (rfl)

/-- A doubly warped product with constant first warping function `c_f ≠ 0` is the singly warped
product of `c_f² • g₁` and `g₂` with warping function `h`. -/
theorem doublyWarpedProdTangentSpace_const_left
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c_f : ℝ} (hc_f : c_f ≠ 0) (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) n h) (hh₀ : ∀ x, h x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    g₁.doublyWarpedProdTangentSpace (fun _ ↦ c_f) contMDiff_const (fun _ ↦ hc_f) h hh hh₀ g₂ =
      (g₁.rescale (fun _ ↦ c_f ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc_f)).warpedProdTangentSpace h hh hh₀ g₂ := by
  ext p v w; simp [rescale_inner]

/-- A doubly warped product with constant second warping function `c_h ≠ 0` equals the doubly
warped product with warping functions `(f, 1)` and `c_h² • g₂`. -/
theorem doublyWarpedProdTangentSpace_const_right
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) n f) (hf₀ : ∀ y, f y ≠ 0) {c_h : ℝ} (hc_h : c_h ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    g₁.doublyWarpedProdTangentSpace f hf hf₀ (fun _ ↦ c_h) contMDiff_const (fun _ ↦ hc_h) g₂ =
      g₁.doublyWarpedProdTangentSpace f hf hf₀ (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero)
        (g₂.rescale (fun _ ↦ c_h ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc_h)) := by
  ext p v w; simp [rescale_inner]

/-- A doubly warped product with constant warping functions `c_f ≠ 0` and `c_h ≠ 0` is the direct
Riemannian product of `c_f² • g₁` and `c_h² • g₂`. -/
theorem doublyWarpedProdTangentSpace_const
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c_f : ℝ} (hc_f : c_f ≠ 0) {c_h : ℝ} (hc_h : c_h ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    g₁.doublyWarpedProdTangentSpace (fun _ ↦ c_f) contMDiff_const (fun _ ↦ hc_f)
        (fun _ ↦ c_h) contMDiff_const (fun _ ↦ hc_h) g₂ =
      (g₁.rescale (fun _ ↦ c_f ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc_f)).prodTangentSpace
        (g₂.rescale (fun _ ↦ c_h ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc_h)) := by
  ext p v w; simp [rescale_inner]

end Bundle.ContMDiffRiemannianMetric

/-! ### Installed doubly warped product predicate and reductions -/

namespace TauCeti.Manifold

private theorem riemannianMetric_ext {B : Type*} {V : B → Type*}
    [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    {g₁ g₂ : RiemannianMetric V} (h : ∀ b v w, g₁.inner b v w = g₂.inner b v w) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; funext b; ext v w; exact h b v w

section Predicate

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- The Riemannian metric installed on `M × N` is the **doubly warped product** of the metrics of
`M` and `N` with warping functions `f : N → ℝ` and `h : M → ℝ`: at `(x, y)` the inner product of
`(u₁, u₂)` and `(v₁, v₂)` is `f(y)² ⟪u₁, v₁⟫ + h(x)² ⟪u₂, v₂⟫`. -/
structure IsDoublyWarpedProduct [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (f : N → ℝ) (h : M → ℝ) : Prop where
  /-- The inner product of the doubly warped product. -/
  inner_eq (p : M × N) (v w : TangentSpace (I.prod J) p) :
    inner ℝ v w =
      f p.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        h p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2

variable [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)] {f : N → ℝ} {h : M → ℝ}

/-- A metric on `M × N` equal to `Bundle.RiemannianMetric.doublyWarpedProdTangentSpace` of the
metrics of `M` and `N` is a doubly warped product. -/
theorem isDoublyWarpedProduct_of_eq (hf : ∀ y, f y ≠ 0) (hh : ∀ x, h x ≠ 0)
    (hg : (RiemannianBundle.g : RiemannianMetric (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      RiemannianBundle.g.doublyWarpedProdTangentSpace f hf h hh RiemannianBundle.g) :
    IsDoublyWarpedProduct I J f h :=
  ⟨fun p v w ↦ congrArg (fun g : RiemannianMetric _ ↦ g.inner p v w) hg⟩

/-- The tangent space of a doubly warped product is isometric to the `L²` product of the factor
tangent spaces via `(v₁, v₂) ↦ (f(p.2) • v₁, h(p.1) • v₂)`. -/
def IsDoublyWarpedProduct.tangentSpaceProdLinearIsometryEquiv
    (hD : IsDoublyWarpedProduct I J f h) (p : M × N) (hf : f p.2 ≠ 0) (hh : h p.1 ≠ 0) :
    TangentSpace (I.prod J) p ≃ₗᵢ[ℝ] WithLp 2 (TangentSpace I p.1 × TangentSpace J p.2) :=
  ((tangentSpaceProdEquiv p).toLinearEquiv.trans
    ((LinearEquiv.prodCongr
        (LinearEquiv.smulOfNeZero ℝ (TangentSpace I p.1) (f p.2) hf)
        (LinearEquiv.smulOfNeZero ℝ (TangentSpace J p.2) (h p.1) hh)).trans
      (WithLp.linearEquiv 2 ℝ _).symm)).isometryOfInner fun v w ↦ by
        simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.smulOfNeZero_apply, WithLp.coe_symm_linearEquiv, WithLp.prod_inner_apply,
          real_inner_smul_left, real_inner_smul_right, ContinuousLinearEquiv.coe_toLinearEquiv]
        rw [hD.inner_eq]; ring

@[simp]
theorem IsDoublyWarpedProduct.tangentSpaceProdLinearIsometryEquiv_apply
    (hD : IsDoublyWarpedProduct I J f h) (p : M × N) (hf : f p.2 ≠ 0) (hh : h p.1 ≠ 0)
    (v : TangentSpace (I.prod J) p) :
    hD.tangentSpaceProdLinearIsometryEquiv p hf hh v =
      WithLp.toLp 2
        (f p.2 • (tangentSpaceProdEquiv p v).1, h p.1 • (tangentSpaceProdEquiv p v).2) :=
  (rfl)

@[simp]
theorem IsDoublyWarpedProduct.tangentSpaceProdLinearIsometryEquiv_symm_apply
    (hD : IsDoublyWarpedProduct I J f h) (p : M × N) (hf : f p.2 ≠ 0) (hh : h p.1 ≠ 0)
    (v : WithLp 2 (TangentSpace I p.1 × TangentSpace J p.2)) :
    (hD.tangentSpaceProdLinearIsometryEquiv p hf hh).symm v =
      (tangentSpaceProdEquiv p).symm ((f p.2)⁻¹ • v.ofLp.1, (h p.1)⁻¹ • v.ofLp.2) :=
  (rfl)

/-- Where `f` vanishes, positive definiteness forces the first factor tangent space to be
trivial. -/
theorem IsDoublyWarpedProduct.eq_zero_of_left_warping_eq_zero
    (hD : IsDoublyWarpedProduct I J f h) {p : M × N} (hf₀ : f p.2 = 0)
    (a : TangentSpace I p.1) : a = 0 := by
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  have h0 : e.symm (a, 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hD.inner_eq]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, hf₀,
      zero_pow two_ne_zero, zero_mul, mul_zero, add_zero]
  simpa using congrArg (fun x ↦ (e x).1) h0

/-- Where `h` vanishes, positive definiteness forces the second factor tangent space to be
trivial. -/
theorem IsDoublyWarpedProduct.eq_zero_of_right_warping_eq_zero
    (hD : IsDoublyWarpedProduct I J f h) {p : M × N} (hh₀ : h p.1 = 0)
    (b : TangentSpace J p.2) : b = 0 := by
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  have h0 : e.symm (0, b) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hD.inner_eq]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, hh₀,
      zero_pow two_ne_zero, zero_mul, mul_zero, zero_add]
  simpa using congrArg (fun x ↦ (e x).2) h0

/-- A doubly warped product of `C^n` metrics with `C^n` warping functions is a `C^n` metric. -/
theorem IsDoublyWarpedProduct.isContMDiffRiemannianBundle [IsManifold I 1 M] [IsManifold J 1 N]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
    (hD : IsDoublyWarpedProduct I J f h) (hf : ContMDiff J 𝓘(ℝ) n f)
    (hh : ContMDiff I 𝓘(ℝ) n h) :
    IsContMDiffRiemannianBundle (I.prod J) n (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p) := by
  refine ⟨_, ContMDiffRiemannianMetric.contMDiff_doublyWarpedProdTangentInner
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := n) (F := E)
      (V := fun x : M ↦ TangentSpace I x)) hf hh
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := n) (F := F)
      (V := fun y : N ↦ TangentSpace J y)), fun p v w ↦ ?_⟩
  rw [hD.inner_eq, RiemannianMetric.doublyWarpedProdTangentInner_apply]
  simp only [ContMDiffRiemannianMetric.toRiemannianMetric,
    ContinuousRiemannianMetric.toRiemannianMetric,
    ContMDiffRiemannianMetric.toContinuousRiemannianMetric,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- When `f ≡ 1`, a doubly warped product reduces to a singly warped product with warping
function `h`. -/
theorem IsDoublyWarpedProduct.isWarpedProduct_of_left_eq_one
    (hD : IsDoublyWarpedProduct I J f h) (hf : ∀ y, f y = 1) : IsWarpedProduct I J N h :=
  ⟨fun p v w ↦ by rw [hD.inner_eq, hf p.2, one_pow, one_mul]⟩

/-- Every singly warped product is a doubly warped product with constant first warping
function `1`. -/
theorem IsWarpedProduct.isDoublyWarpedProduct (hW : IsWarpedProduct I J N h) :
    IsDoublyWarpedProduct I J (fun _ : N ↦ (1 : ℝ)) h :=
  ⟨fun p v w ↦ by rw [hW.inner_eq, one_pow, one_mul]⟩

/-- When `f ≡ 1` and `h ≡ 1`, the installed doubly warped product metric equals the direct
Riemannian product metric `Bundle.RiemannianMetric.prodTangentSpace`. -/
theorem IsDoublyWarpedProduct.isProdMetric_of_eq_one
    (hD : IsDoublyWarpedProduct I J f h) (hf : ∀ y, f y = 1) (hh : ∀ x, h x = 1) :
    (RiemannianBundle.g : RiemannianMetric (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      RiemannianBundle.g.prodTangentSpace RiemannianBundle.g :=
  riemannianMetric_ext fun p v w ↦ by
    rw [RiemannianMetric.prodTangentSpace_inner]
    have hinner := hD.inner_eq p v w
    rw [hf p.2, hh p.1, one_pow, one_mul, one_mul] at hinner
    exact hinner

end Predicate

section ConstantReductions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : N → ℝ} {h : M → ℝ}

/-- When `f ≡ c_f ≠ 0`, a doubly warped product of `g₁` and `g₂` is a singly warped product of
`c_f² • g₁` and `g₂` with warping function `h`. -/
theorem IsDoublyWarpedProduct.isWarpedProduct_of_left_eq_const [IsManifold I 1 M]
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {c_f : ℝ} (hc_f : c_f ≠ 0) (hf : ∀ y, f y = c_f)
    (hD : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsDoublyWarpedProduct I J f h) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g₁.rescale (fun _ ↦ c_f ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc_f)).toRiemannianMetric⟩
    IsWarpedProduct I J N h := by
  have hinner (p : M × N) (v w : TangentSpace (I.prod J) p) :
      inner ℝ v w = c_f ^ 2 * g₁.inner p.1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1 +
        h p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    simpa only [hf p.2, ContMDiffRiemannianMetric.inner_riemannianBundle] using hD.inner_eq p v w
  let g₁' := g₁.rescale (fun _ ↦ c_f ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc_f)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁'.toRiemannianMetric⟩
  exact ⟨fun p v w ↦ by
    rw [hinner p v w, ContMDiffRiemannianMetric.inner_riemannianBundle (g := g₁'),
      ContMDiffRiemannianMetric.rescale_inner]⟩

/-- When `h ≡ c_h ≠ 0`, a doubly warped product of `g₁` and `g₂` is a doubly warped product of `g₁`
and `c_h² • g₂` with warping functions `(f, 1)`. -/
theorem IsDoublyWarpedProduct.isDoublyWarpedProduct_one_of_right_eq_const [IsManifold J 1 N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {c_h : ℝ} (hc_h : c_h ≠ 0) (hh : ∀ x, h x = c_h)
    (hD : let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
      IsDoublyWarpedProduct I J f h) :
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨(g₂.rescale (fun _ ↦ c_h ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc_h)).toRiemannianMetric⟩
    IsDoublyWarpedProduct I J f (fun _ : M ↦ (1 : ℝ)) := by
  have hinner (p : M × N) (v w : TangentSpace (I.prod J) p) :
      inner ℝ v w = f p.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1 +
        c_h ^ 2 * g₂.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    simpa only [hh p.1, ContMDiffRiemannianMetric.inner_riemannianBundle] using hD.inner_eq p v w
  let g₂' := g₂.rescale (fun _ ↦ c_h ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero hc_h)
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂'.toRiemannianMetric⟩
  exact ⟨fun p v w ↦ by
    rw [hinner p v w, one_pow, one_mul, ContMDiffRiemannianMetric.inner_riemannianBundle (g := g₂'),
      ContMDiffRiemannianMetric.rescale_inner]⟩

/-- When both `f ≡ c_f ≠ 0` and `h ≡ c_h ≠ 0`, the installed doubly warped product metric equals
the direct Riemannian product of `c_f² • g₁` and `c_h² • g₂`. -/
theorem IsDoublyWarpedProduct.isProdMetric_of_const [IsManifold I 1 M] [IsManifold J 1 N]
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    {c_f c_h : ℝ} (hc_f : c_f ≠ 0) (hc_h : c_h ≠ 0) (hf : ∀ y, f y = c_f) (hh : ∀ x, h x = c_h)
    (hD : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
      IsDoublyWarpedProduct I J f h) :
    (RiemannianBundle.g : RiemannianMetric (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      (g₁.rescale (fun _ ↦ c_f ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_ne_zero hc_f)).toRiemannianMetric.prodTangentSpace
        (g₂.rescale (fun _ ↦ c_h ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_ne_zero hc_h)).toRiemannianMetric :=
  riemannianMetric_ext fun p v w ↦ by
    rw [RiemannianMetric.prodTangentSpace_inner]
    change inner ℝ v w = (g₁.rescale _ _ _).inner p.1 _ _ + (g₂.rescale _ _ _).inner p.2 _ _
    rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.rescale_inner]
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    simpa only [hf p.2, hh p.1, ContMDiffRiemannianMetric.inner_riemannianBundle] using
      hD.inner_eq p v w

end ConstantReductions

/-! ### Ambient gradients of lifted functions -/

section Gradient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : N → ℝ} {h : M → ℝ}

/-- In a doubly warped product, the ambient gradient of `u ∘ Prod.fst` is
`((f p.2 ^ 2)⁻¹ • mgradient I u p.1, 0)`. Holds without assuming `f p.2 ≠ 0`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_mgradient_comp_fst
    (hD : IsDoublyWarpedProduct I J f h) (u : M → ℝ) (p : M × N) :
    tangentSpaceProdEquiv p (mgradient (I.prod J) (u ∘ Prod.fst) p) =
      ((f p.2 ^ 2)⁻¹ • mgradient I u p.1, 0) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  apply e.symm.injective
  rw [e.symm_apply_apply]
  refine (eq_mgradient_iff.2 fun w ↦ ?_).symm
  rw [hD.inner_eq, e.apply_symm_apply, inner_zero_left, mul_zero, add_zero,
    real_inner_smul_left, inner_mgradient, mvfderiv_comp_fst_apply]
  rw [← congrArg Prod.fst (tangentSpaceProdEquiv_apply (I := I) (J := J) p w)]
  by_cases hf₀ : f p.2 = 0
  · rw [hD.eq_zero_of_left_warping_eq_zero hf₀ (tangentSpaceProdEquiv p w).1,
      map_zero, mul_zero, mul_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hf₀), one_mul]

/-- In a doubly warped product, the ambient gradient of `v ∘ Prod.snd` is
`(0, (h p.1 ^ 2)⁻¹ • mgradient J v p.2)`. Holds without assuming `h p.1 ≠ 0`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_mgradient_comp_snd
    (hD : IsDoublyWarpedProduct I J f h) (v : N → ℝ) (p : M × N) :
    tangentSpaceProdEquiv p (mgradient (I.prod J) (v ∘ Prod.snd) p) =
      (0, (h p.1 ^ 2)⁻¹ • mgradient J v p.2) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  apply e.symm.injective
  rw [e.symm_apply_apply]
  refine (eq_mgradient_iff.2 fun w ↦ ?_).symm
  rw [hD.inner_eq, e.apply_symm_apply, inner_zero_left, mul_zero, zero_add,
    real_inner_smul_left, inner_mgradient, mvfderiv_comp_snd_apply]
  rw [← congrArg Prod.snd (tangentSpaceProdEquiv_apply (I := I) (J := J) p w)]
  by_cases hh₀ : h p.1 = 0
  · rw [hD.eq_zero_of_right_warping_eq_zero hh₀ (tangentSpaceProdEquiv p w).2,
      map_zero, mul_zero, mul_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh₀), one_mul]

/-- In a doubly warped product, `‖grad (u ∘ Prod.fst)‖² = ‖grad_M u‖² / f(p.2)²`. -/
theorem IsDoublyWarpedProduct.norm_sq_mgradient_comp_fst
    (hD : IsDoublyWarpedProduct I J f h) (u : M → ℝ) (p : M × N) :
    ‖mgradient (I.prod J) (u ∘ Prod.fst) p‖ ^ 2 = ‖mgradient I u p.1‖ ^ 2 / f p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hD.inner_eq, hD.tangentSpaceProdEquiv_mgradient_comp_fst u p,
    inner_zero_left, mul_zero, add_zero, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  by_cases hf₀ : f p.2 = 0
  · simp [hf₀, hD.eq_zero_of_left_warping_eq_zero hf₀ (mgradient I u p.1)]
  · field_simp [hf₀]

/-- In a doubly warped product, `‖grad (v ∘ Prod.snd)‖² = ‖grad_N v‖² / h(p.1)²`. -/
theorem IsDoublyWarpedProduct.norm_sq_mgradient_comp_snd
    (hD : IsDoublyWarpedProduct I J f h) (v : N → ℝ) (p : M × N) :
    ‖mgradient (I.prod J) (v ∘ Prod.snd) p‖ ^ 2 = ‖mgradient J v p.2‖ ^ 2 / h p.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hD.inner_eq, hD.tangentSpaceProdEquiv_mgradient_comp_snd v p,
    inner_zero_left, mul_zero, zero_add, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  by_cases hh₀ : h p.1 = 0
  · simp [hh₀, hD.eq_zero_of_right_warping_eq_zero hh₀ (mgradient J v p.2)]
  · field_simp [hh₀]

end Gradient

/-! ### Koszul formula, Levi-Civita connection, and divergence -/

section LeviCivitaAndDivergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : N → ℝ} {h : M → ℝ}
  {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y} {p : M × N}

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
private theorem IsDoublyWarpedProduct.inner_prodVectorField_eq
    (hD : IsDoublyWarpedProduct I J f h)
    (Y₁ Z₁ : Π x : M, TangentSpace I x) (Y₂ Z₂ : Π y : N, TangentSpace J y) :
    (fun q : M × N ↦ inner ℝ (prodVectorField Y₁ Y₂ q) (prodVectorField Z₁ Z₂ q)) =
      (fun q : M × N ↦ inner ℝ (Y₁ q.1) (Z₁ q.1) * f q.2 ^ 2) +
        (fun q : M × N ↦ h q.1 ^ 2 * inner ℝ (Y₂ q.2) (Z₂ q.2)) :=
  funext fun q ↦ by
    rw [hD.inner_eq, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
      Pi.add_apply, mul_comm (f q.2 ^ 2)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem IsDoublyWarpedProduct.mvfderiv_inner_prodVectorField
    (hD : IsDoublyWarpedProduct I J f h)
    (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₁ : MDiffAt (T% Y₁) p.1) (hZ₁ : MDiffAt (T% Z₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    mvfderiv (I.prod J)
        (fun q ↦ inner ℝ (prodVectorField Y₁ Y₂ q) (prodVectorField Z₁ Z₂ q)) p
        (prodVectorField X₁ X₂ p) =
      f p.2 ^ 2 * mvfderiv I (fun x ↦ inner ℝ (Y₁ x) (Z₁ x)) p.1 (X₁ p.1) +
        2 * f p.2 * mvfderiv J f p.2 (X₂ p.2) * inner ℝ (Y₁ p.1) (Z₁ p.1) +
        h p.1 ^ 2 * mvfderiv J (fun y ↦ inner ℝ (Y₂ y) (Z₂ y)) p.2 (X₂ p.2) +
        2 * h p.1 * mvfderiv I h p.1 (X₁ p.1) * inner ℝ (Y₂ p.2) (Z₂ p.2) := by
  have h₁ : MDiffAt (fun x ↦ inner ℝ (Y₁ x) (Z₁ x)) p.1 := mdifferentiableAt_inner hY₁ hZ₁
  have h₂ : MDiffAt (fun y ↦ inner ℝ (Y₂ y) (Z₂ y)) p.2 := mdifferentiableAt_inner hY₂ hZ₂
  have hf₂ : MDiffAt (fun y ↦ f y ^ 2) p.2 := hf.pow 2
  have hh₂ : MDiffAt (fun x ↦ h x ^ 2) p.1 := hh.pow 2
  have ht₁ : MDiffAt (fun q : M × N ↦ inner ℝ (Y₁ q.1) (Z₁ q.1) * f q.2 ^ 2) p :=
    (h₁.comp p mdifferentiableAt_fst).mul (hf₂.comp p mdifferentiableAt_snd)
  have ht₂ : MDiffAt (fun q : M × N ↦ h q.1 ^ 2 * inner ℝ (Y₂ q.2) (Z₂ q.2)) p :=
    (hh₂.comp p mdifferentiableAt_fst).mul (h₂.comp p mdifferentiableAt_snd)
  have hfsq : mvfderiv J (fun y ↦ f y ^ 2) p.2 (X₂ p.2) =
      2 * f p.2 * mvfderiv J f p.2 (X₂ p.2) := by
    simp only [pow_two, mvfderiv_fun_mul hf hf, add_apply, smul_apply, smul_eq_mul]; ring
  have hhsq : mvfderiv I (fun x ↦ h x ^ 2) p.1 (X₁ p.1) =
      2 * h p.1 * mvfderiv I h p.1 (X₁ p.1) := by
    simp only [pow_two, mvfderiv_fun_mul hh hh, add_apply, smul_apply, smul_eq_mul]; ring
  rw [hD.inner_prodVectorField_eq, mvfderiv_add ht₁ ht₂, add_apply,
    mvfderiv_comp_fst_mul_comp_snd_apply h₁ hf₂, mvfderiv_comp_fst_mul_comp_snd_apply hh₂ h₂,
    prodVectorField_fst, prodVectorField_snd, hfsq, hhsq]
  ring

/-- On product fields, the Koszul expression of a doubly warped product splits into
`f² K₁ + h² K₂` plus the derivative cross-terms of `f` and `h`. -/
theorem IsDoublyWarpedProduct.koszul_prodVectorField (hD : IsDoublyWarpedProduct I J f h)
    (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1) (hZ₁ : MDiffAt (T% Z₁) p.1)
    (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    koszul (I.prod J) (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂) (prodVectorField Z₁ Z₂) p =
      f p.2 ^ 2 * koszul I X₁ Y₁ Z₁ p.1 + h p.1 ^ 2 * koszul J X₂ Y₂ Z₂ p.2 +
        2 * f p.2 * (mvfderiv J f p.2 (X₂ p.2) * inner ℝ (Y₁ p.1) (Z₁ p.1) +
          mvfderiv J f p.2 (Y₂ p.2) * inner ℝ (Z₁ p.1) (X₁ p.1) -
          mvfderiv J f p.2 (Z₂ p.2) * inner ℝ (X₁ p.1) (Y₁ p.1)) +
        2 * h p.1 * (mvfderiv I h p.1 (X₁ p.1) * inner ℝ (Y₂ p.2) (Z₂ p.2) +
          mvfderiv I h p.1 (Y₁ p.1) * inner ℝ (Z₂ p.2) (X₂ p.2) -
          mvfderiv I h p.1 (Z₁ p.1) * inner ℝ (X₂ p.2) (Y₂ p.2)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold J (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [koszul_apply, koszul_apply, koszul_apply,
    hD.mvfderiv_inner_prodVectorField hf hh hY₁ hZ₁ hY₂ hZ₂,
    hD.mvfderiv_inner_prodVectorField hf hh hZ₁ hX₁ hZ₂ hX₂,
    hD.mvfderiv_inner_prodVectorField hf hh hX₁ hY₁ hX₂ hY₂,
    mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂, mlieBracket_prodVectorField hX₁ hZ₁ hX₂ hZ₂,
    mlieBracket_prodVectorField hY₁ hZ₁ hY₂ hZ₂]
  simp only [hD.inner_eq, tangentSpaceProdEquiv_prodVectorField]
  ring

section Connection

variable [IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
  (fun p : M × N ↦ TangentSpace (I.prod J) p)]

/-- **The Levi-Civita connection of a doubly warped product** on a product field `(Y₁, Y₂)` in
direction `v = (u₁, u₂)` at `p = (x, y)`:

* horizontal: `∇^M_{u₁} Y₁ + (df(u₂)/f) Y₁ + (df(Y₂)/f) u₁ - (h/f²) ⟪u₂, Y₂⟫ grad h`;
* vertical: `∇^N_{u₂} Y₂ + (dh(u₁)/h) Y₂ + (dh(Y₁)/h) u₂ - (f/h²) ⟪u₁, Y₁⟫ grad f`.

No pointwise nonvanishing hypotheses on `f` or `h` are required. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p v) =
      (leviCivitaConnection I M Y₁ p.1 (tangentSpaceProdEquiv p v).1 +
          (mvfderiv J f p.2 (tangentSpaceProdEquiv p v).2 / f p.2) • Y₁ p.1 +
          (mvfderiv J f p.2 (Y₂ p.2) / f p.2) • (tangentSpaceProdEquiv p v).1 -
          (h p.1 / f p.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (Y₂ p.2)) •
            mgradient I h p.1,
        leviCivitaConnection J N Y₂ p.2 (tangentSpaceProdEquiv p v).2 +
          (mvfderiv I h p.1 (tangentSpaceProdEquiv p v).1 / h p.1) • Y₂ p.2 +
          (mvfderiv I h p.1 (Y₁ p.1) / h p.1) • (tangentSpaceProdEquiv p v).2 -
          (f p.2 / h p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1 (Y₁ p.1)) •
            mgradient J f p.2) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p with he
  have hX₁ := mdifferentiableAt_extend I E (V := TangentSpace I) (e v).1
  have hX₂ := mdifferentiableAt_extend J F (V := TangentSpace J) (e v).2
  have hXp : prodVectorField (extend E (e v).1 : Π x : M, TangentSpace I x)
      (extend F (e v).2 : Π y : N, TangentSpace J y) p = v := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  apply e.symm.injective; apply ext_inner_right ℝ; intro w
  have hZ₁ := mdifferentiableAt_extend I E (V := TangentSpace I) (e w).1
  have hZ₂ := mdifferentiableAt_extend J F (V := TangentSpace J) (e w).2
  have hZp : prodVectorField (extend E (e w).1 : Π x : M, TangentSpace I x)
      (extend F (e w).2 : Π y : N, TangentSpace J y) p = w := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  have hkoszul := two_inner_leviCivitaConnection_eq_koszul (I := I.prod J) (M := M × N)
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField hY₁ hY₂)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  rw [hD.koszul_prodVectorField hf hh hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂,
    ← two_inner_leviCivitaConnection_eq_koszul hX₁ hY₁ hZ₁,
    ← two_inner_leviCivitaConnection_eq_koszul hX₂ hY₂ hZ₂, hXp, hZp, extend_apply_self,
    extend_apply_self, extend_apply_self, extend_apply_self] at hkoszul
  rw [e.symm_apply_apply, hD.inner_eq p (e.symm _) w, e.apply_symm_apply]
  simp only [← he, inner_sub_left, inner_add_left, inner_smul_left, inner_mgradient,
    RCLike.conj_to_real] at hkoszul ⊢
  have hdiv (r a b : ℝ) : r ^ 2 * (a / r * b) = r * a * b := by
    rcases eq_or_ne r 0 with rfl | hr; · simp
    · field_simp
  have hsq_f (c : ℝ) : f p.2 ^ 2 * (h p.1 / f p.2 ^ 2 * c * mvfderiv I h p.1 (e w).1) =
      h p.1 * c * mvfderiv I h p.1 (e w).1 := by
    rcases eq_or_ne (f p.2) 0 with h0 | h0
    · simp only [hD.eq_zero_of_left_warping_eq_zero h0 (e w).1, map_zero, mul_zero]
    · field_simp
  have hsq_h (c : ℝ) : h p.1 ^ 2 * (f p.2 / h p.1 ^ 2 * c * mvfderiv J f p.2 (e w).2) =
      f p.2 * c * mvfderiv J f p.2 (e w).2 := by
    rcases eq_or_ne (h p.1) 0 with h0 | h0
    · simp only [hD.eq_zero_of_right_warping_eq_zero h0 (e w).2, map_zero, mul_zero]
    · field_simp
  rw [real_inner_comm (e v).1 (e w).1, real_inner_comm (e v).2 (e w).2] at hkoszul
  simp only [mul_sub, mul_add, hdiv, hsq_f, hsq_h]
  linear_combination hkoszul / 2

/-- The Levi-Civita connection of a doubly warped product on a lifted horizontal field `(Y₁, 0)`
in an arbitrary direction `v`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₁ : MDiffAt (T% Y₁) p.1) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ 0) p v) =
      (leviCivitaConnection I M Y₁ p.1 (tangentSpaceProdEquiv p v).1 +
          (mvfderiv J f p.2 (tangentSpaceProdEquiv p v).2 / f p.2) • Y₁ p.1,
        (mvfderiv I h p.1 (Y₁ p.1) / h p.1) • (tangentSpaceProdEquiv p v).2 -
          (f p.2 / h p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1 (Y₁ p.1)) •
            mgradient J f p.2) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (Y₂ := 0) hf hh hY₁
    ((contMDiff_zeroSection ℝ (TangentSpace J)).mdifferentiableAt one_ne_zero) v
  simp only [Pi.zero_apply, (leviCivitaConnection J N).isCovariantDerivativeOnUniv.zero,
    zero_apply, map_zero, zero_div, zero_smul, smul_zero, inner_zero_right, mul_zero,
    add_zero, sub_zero, zero_add] at hc; exact hc

/-- The Levi-Civita connection of a doubly warped product on a lifted vertical field `(0, Y₂)`
in an arbitrary direction `v`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField 0 Y₂) p v) =
      ((mvfderiv J f p.2 (Y₂ p.2) / f p.2) • (tangentSpaceProdEquiv p v).1 -
          (h p.1 / f p.2 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (Y₂ p.2)) •
            mgradient I h p.1,
        leviCivitaConnection J N Y₂ p.2 (tangentSpaceProdEquiv p v).2 +
          (mvfderiv I h p.1 (tangentSpaceProdEquiv p v).1 / h p.1) • Y₂ p.2) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (Y₁ := 0) hf hh
    ((contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero) hY₂ v
  simp only [Pi.zero_apply, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero,
    zero_apply, map_zero, zero_div, zero_smul, smul_zero, inner_zero_right, mul_zero,
    add_zero, sub_zero, zero_add] at hc; exact hc

/-- Horizontal-horizontal block of the doubly warped Levi-Civita connection:
`∇_{(u₁, 0)} (Y₁, 0) = (∇^M_{u₁} Y₁, -(f/h²) ⟪u₁, Y₁⟫ grad f)`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_horizontal_horizontal
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₁ : MDiffAt (T% Y₁) p.1) (u₁ : TangentSpace I p.1) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ 0) p
          ((tangentSpaceProdEquiv p).symm (u₁, 0))) =
      (leviCivitaConnection I M Y₁ p.1 u₁,
        -(f p.2 / h p.1 ^ 2 * inner ℝ u₁ (Y₁ p.1)) • mgradient J f p.2) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf hh hY₁
    ((tangentSpaceProdEquiv p).symm (u₁, 0))
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_div, zero_smul, smul_zero,
    add_zero, zero_sub] at hc; rw [hc, neg_smul]

/-- Horizontal-vertical block of the doubly warped Levi-Civita connection:
`∇_{(u₁, 0)} (0, Y₂) = ((df(Y₂)/f) u₁, (dh(u₁)/h) Y₂)`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_horizontal_vertical
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (u₁ : TangentSpace I p.1) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField 0 Y₂) p
          ((tangentSpaceProdEquiv p).symm (u₁, 0))) =
      ((mvfderiv J f p.2 (Y₂ p.2) / f p.2) • u₁,
        (mvfderiv I h p.1 u₁ / h p.1) • Y₂ p.2) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField hf hh hY₂
    ((tangentSpaceProdEquiv p).symm (u₁, 0))
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_left, mul_zero,
    zero_smul, sub_zero, zero_add] at hc; exact hc

/-- Vertical-horizontal block of the doubly warped Levi-Civita connection:
`∇_{(0, u₂)} (Y₁, 0) = ((df(u₂)/f) Y₁, (dh(Y₁)/h) u₂)`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_vertical_horizontal
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₁ : MDiffAt (T% Y₁) p.1) (u₂ : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ 0) p
          ((tangentSpaceProdEquiv p).symm (0, u₂))) =
      ((mvfderiv J f p.2 u₂ / f p.2) • Y₁ p.1,
        (mvfderiv I h p.1 (Y₁ p.1) / h p.1) • u₂) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf hh hY₁
    ((tangentSpaceProdEquiv p).symm (0, u₂))
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_left, mul_zero,
    zero_smul, sub_zero, zero_add] at hc; exact hc

/-- Vertical-vertical block of the doubly warped Levi-Civita connection:
`∇_{(0, u₂)} (0, Y₂) = (-(h/f²) ⟪u₂, Y₂⟫ grad h, ∇^N_{u₂} Y₂)`. -/
theorem IsDoublyWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_vertical_vertical
    (hD : IsDoublyWarpedProduct I J f h) (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (u₂ : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField 0 Y₂) p
          ((tangentSpaceProdEquiv p).symm (0, u₂))) =
      (-(h p.1 / f p.2 ^ 2 * inner ℝ u₂ (Y₂ p.2)) • mgradient I h p.1,
        leviCivitaConnection J N Y₂ p.2 u₂) := by
  have hc := hD.tangentSpaceProdEquiv_leviCivitaConnection_zero_prodVectorField hf hh hY₂
    ((tangentSpaceProdEquiv p).symm (0, u₂))
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_div, zero_smul, smul_zero,
    add_zero, zero_sub] at hc; rw [hc, neg_smul]

private theorem trace_comp_eq_zero {U V : Type*} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (A : V →ₗ[ℝ] U) (B : U →ₗ[ℝ] V)
    (hBA : B.comp A = 0) : LinearMap.trace ℝ U (A.comp B) = 0 := by
  have hcomm := LinearMap.ext_iff.1 (LinearMap.ext_iff.1 (LinearMap.trace_comp_comm ℝ U V) A) B
  simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.llcomp_apply'] at hcomm
  rw [hcomm, hBA, map_zero]

private theorem trace_prod_end {V W : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W] (T : V × W →ₗ[ℝ] V × W) :
    LinearMap.trace ℝ (V × W) T =
      LinearMap.trace ℝ V ((LinearMap.fst ℝ V W).comp (T.comp (LinearMap.inl ℝ V W))) +
        LinearMap.trace ℝ W ((LinearMap.snd ℝ V W).comp (T.comp (LinearMap.inr ℝ V W))) := by
  let A₁₁ := (LinearMap.fst ℝ V W).comp (T.comp (LinearMap.inl ℝ V W))
  let A₂₂ := (LinearMap.snd ℝ V W).comp (T.comp (LinearMap.inr ℝ V W))
  let A₁₂ := (LinearMap.fst ℝ V W).comp (T.comp (LinearMap.inr ℝ V W))
  let A₂₁ := (LinearMap.snd ℝ V W).comp (T.comp (LinearMap.inl ℝ V W))
  have hT : T = LinearMap.prodMap A₁₁ A₂₂ +
      ((LinearMap.inl ℝ V W).comp A₁₂).comp (LinearMap.snd ℝ V W) +
      ((LinearMap.inr ℝ V W).comp A₂₁).comp (LinearMap.fst ℝ V W) := by
    apply LinearMap.ext; rintro ⟨v, w⟩
    apply Prod.ext <;> simp [A₁₁, A₂₂, A₁₂, A₂₁, ← Prod.fst_add, ← Prod.snd_add, ← map_add]
  have h12 := trace_comp_eq_zero ((LinearMap.inl ℝ V W).comp A₁₂) (LinearMap.snd ℝ V W)
    (by ext w; simp)
  have h21 := trace_comp_eq_zero ((LinearMap.inr ℝ V W).comp A₂₁) (LinearMap.fst ℝ V W)
    (by ext v; simp)
  conv_lhs => rw [hT]
  rw [map_add, map_add, LinearMap.trace_prodMap', h12, h21, add_zero, add_zero]

/-- In a doubly warped product, the divergence of a product vector field `(P, Q)` at `p = (x, y)`
is `div_M P x + (dim M) * (df(Q y) / f y) + div_N Q y + (dim N) * (dh(P x) / h x)`. -/
theorem IsDoublyWarpedProduct.divergence_prodVectorField
    (hD : IsDoublyWarpedProduct I J f h)
    {P : Π x : M, TangentSpace I x} {Q : Π y : N, TangentSpace J y}
    (hf : MDiffAt f p.2) (hh : MDiffAt h p.1)
    (hP : MDiffAt (T% P) p.1) (hQ : MDiffAt (T% Q) p.2) :
    divergence (I.prod J) (prodVectorField P Q) p =
      divergence I P p.1 + (Module.finrank ℝ E : ℝ) * (mvfderiv J f p.2 (Q p.2) / f p.2) +
        divergence J Q p.2 + (Module.finrank ℝ F : ℝ) * (mvfderiv I h p.1 (P p.1) / h p.1) := by
  let e := (tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv
  let T := e.conj (leviCivitaConnection (I.prod J) (M × N) (prodVectorField P Q) p).toLinearMap
  have hfst : (LinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace J p.2)).comp
      (T.comp (LinearMap.inl ℝ (TangentSpace I p.1) (TangentSpace J p.2))) =
      (leviCivitaConnection I M P p.1).toLinearMap +
        (mvfderiv J f p.2 (Q p.2) / f p.2) • LinearMap.id := by
    ext u₁
    have hc := congrArg Prod.fst <| hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      hf hh hP hQ ((tangentSpaceProdEquiv p).symm (u₁, 0))
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_div, zero_smul,
      inner_zero_left, mul_zero, add_zero, sub_zero] at hc
    simpa [T, e, LinearEquiv.conj_apply_apply] using hc
  have hsnd : (LinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace J p.2)).comp
      (T.comp (LinearMap.inr ℝ (TangentSpace I p.1) (TangentSpace J p.2))) =
      (leviCivitaConnection J N Q p.2).toLinearMap +
        (mvfderiv I h p.1 (P p.1) / h p.1) • LinearMap.id := by
    ext u₂
    have hc := congrArg Prod.snd <| hD.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      hf hh hP hQ ((tangentSpaceProdEquiv p).symm (0, u₂))
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_div, zero_smul,
      inner_zero_left, mul_zero, add_zero, sub_zero] at hc
    simpa [T, e, LinearEquiv.conj_apply_apply] using hc
  rw [divergence_def, (LinearMap.trace_conj' _ e).symm, show e.conj _ = T from rfl,
    trace_prod_end, hfst, hsnd, map_add, map_add, map_smul, map_smul, LinearMap.trace_id,
    LinearMap.trace_id, finrank_tangentSpace, finrank_tangentSpace, ← divergence_def,
    ← divergence_def, smul_eq_mul, smul_eq_mul]
  ring

/-- In a doubly warped product, the divergence of a lifted horizontal field `(P, 0)` at `p = (x, y)`
is `div_M P x + (dim N) * (dh(P x) / h x)`. -/
theorem IsDoublyWarpedProduct.divergence_prodVectorField_zero
    (hD : IsDoublyWarpedProduct I J f h) {P : Π x : M, TangentSpace I x}
    (hf : MDiffAt f p.2) (hh : MDiffAt h p.1) (hP : MDiffAt (T% P) p.1) :
    divergence (I.prod J) (prodVectorField P 0) p =
      divergence I P p.1 + (Module.finrank ℝ F : ℝ) * (mvfderiv I h p.1 (P p.1) / h p.1) := by
  have hd := hD.divergence_prodVectorField (Q := 0) hf hh hP
    ((contMDiff_zeroSection ℝ (TangentSpace J)).mdifferentiableAt one_ne_zero)
  simp only [Pi.zero_apply, map_zero, zero_div, mul_zero, divergence_zero, add_zero] at hd; exact hd

/-- In a doubly warped product, the divergence of a lifted vertical field `(0, Q)` at `p = (x, y)`
is `div_N Q y + (dim M) * (df(Q y) / f y)`. -/
theorem IsDoublyWarpedProduct.divergence_zero_prodVectorField
    (hD : IsDoublyWarpedProduct I J f h) {Q : Π y : N, TangentSpace J y}
    (hf : MDiffAt f p.2) (hh : MDiffAt h p.1) (hQ : MDiffAt (T% Q) p.2) :
    divergence (I.prod J) (prodVectorField 0 Q) p =
      divergence J Q p.2 + (Module.finrank ℝ E : ℝ) * (mvfderiv J f p.2 (Q p.2) / f p.2) := by
  have hd := hD.divergence_prodVectorField (P := 0) hf hh
    ((contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero) hQ
  simp only [Pi.zero_apply, map_zero, zero_div, mul_zero, divergence_zero, zero_add, add_zero] at hd
  rw [hd, add_comm]

end Connection
end LeviCivitaAndDivergence
end TauCeti.Manifold

end
