module

public import PaperLib.Geometry.LieGroupoidCourant.LieGroupoids
public import PaperLib.Geometry.Manifold.VBGroupoid.Basic
public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Symplectic Groupoids and Smooth VB-Groupoids

This module develops the global differential-geometric theory of symplectic groupoids and smooth
vector bundle groupoids (VB-groupoids) over boundaryless finite-dimensional smooth real manifolds,
culminating in the tangent VB-groupoid `TG ⇉ TM`, its core identification with `ker(ds|_{u(M)})`,
and smooth right-invariant vector fields. All results are proved under standard Lean axioms.

## Main declarations

* `Manifold.SymplecticGroupoid`: symplectic groupoids `(G ⇉ M, ω)` with `eval₂_unit_eq_zero`,
  `mpullback_unit_omega`, `eval₂_inv_eq_neg`, `mpullback_inv_omega`, `pair`, and `stdPlanePair`.
* `Manifold.IsSubmersion.tangentMap`, `Manifold.IsImmersion.injective_mfderiv_tangentMap`:
  submersion and differential-injectivity properties of tangent maps.
* `Manifold.SmoothVBGroupoid`, `LieGroupoid.TGComposablePairs`, `LieGroupoid.tgMul`,
  `LieGroupoid.tangentComposableDiffeomorph`, `LieGroupoid.tangentLieGroupoid`,
  `LieGroupoid.tangentVBGroupoid`: smooth VB-groupoids, the tangent VB-groupoid `TG ⇉ TM`, its
  core (`tangentVBGroupoid_core_eq`, `tangentCoreEquiv`, `tangentVBGroupoid_coreAnchor_apply`), and
  `rightInvariantVectorField`.
-/

public section
noncomputable section

open Bundle CategoryTheory Function Set Filter
open scoped Manifold Topology ContDiff

section TangentBundleHelpers

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]

private theorem tangentBundle_ext {x₁ x₂ : N} {u₁ : TangentSpace IN x₁} {u₂ : TangentSpace IN x₂}
    (hx : x₁ = x₂) (hu : u₁ = tangentSpaceCast IN x₂ x₁ u₂) :
    (⟨x₁, u₁⟩ : TangentBundle IN N) = ⟨x₂, u₂⟩ := by
  subst hx; exact congrArg (TotalSpace.mk' EN x₁) hu

private theorem tangentBundle_eq_iff {x₁ x₂ : N} {u₁ : TangentSpace IN x₁}
    {u₂ : TangentSpace IN x₂} :
    (⟨x₁, u₁⟩ : TangentBundle IN N) = ⟨x₂, u₂⟩ ↔
      x₁ = x₂ ∧ u₁ = tangentSpaceCast IN x₂ x₁ u₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hx, hu⟩ ↦ tangentBundle_ext hx hu⟩

private theorem tangentMap_eq_of_eventuallyEq {g₁ g₂ : M → N} {p : TangentBundle IM M}
    (h : g₁ =ᶠ[𝓝 p.proj] g₂) :
    _root_.tangentMap IM IN g₁ p = _root_.tangentMap IM IN g₂ p :=
  tangentBundle_ext h.eq_of_nhds (DFunLike.congr_fun h.mfderiv_eq p.2)

private theorem tangentSpaceCast_comp_apply {y₁ y₂ y₃ : N} (h₁₂ : y₁ = y₂) (h₂₃ : y₂ = y₃)
    (v : TangentSpace IN y₁) :
    tangentSpaceCast IN y₂ y₃ (tangentSpaceCast IN y₁ y₂ v) = tangentSpaceCast IN y₁ y₃ v := by
  subst h₁₂; subst h₂₃; rfl

private theorem tangentSpaceCast_symm_apply {y₁ y₂ : N} (h : y₁ = y₂) (v : TangentSpace IN y₁) :
    tangentSpaceCast IN y₂ y₁ (tangentSpaceCast IN y₁ y₂ v) = v := by subst h; rfl

private theorem mfderiv_tangentSpaceCast (f : M → N) {z₁ z₂ : M} (hz : z₁ = z₂)
    (w : TangentSpace IM z₁) : mfderiv IM IN f z₂ (tangentSpaceCast IM z₁ z₂ w) =
      tangentSpaceCast IN (f z₁) (f z₂) (mfderiv IM IN f z₁ w) := by subst hz; rfl

end TangentBundleHelpers

namespace Manifold

/-! ### Symplectic groupoids -/

universe u v w z

/-- A symplectic groupoid `(G ⇉ M, ω)` is a smooth Lie groupoid equipped with a symplectic
two-form `ω` satisfying `m^* ω = pr₁^* ω + pr₂^* ω` on `G.ComposablePairs`. -/
structure SymplecticGroupoid {EM HM : Type u} {EG HG : Type v}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
    extends LieGroupoid IM IG M G where
  /-- Multiplicative symplectic two-form `ω` on the arrow manifold `G`. -/
  omega : TauCeti.SmoothTwoForm IG G
  isSymplectic : omega.IsSymplectic
  eval₂_mul : ∀ (p : toLieGroupoid.ComposablePairs)
    (u w : TangentSpace (LieGroupoid.composableModel EG EM) p),
    omega.eval₂ (toLieGroupoid.mul p.pair.1 p.pair.2)
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ toLieGroupoid.mul q.pair.1 q.pair.2) p u)
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ toLieGroupoid.mul q.pair.1 q.pair.2) p w) =
      omega.eval₂ p.pair.1
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ q.pair.1) p u)
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ q.pair.1) p w) +
      omega.eval₂ p.pair.2
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ q.pair.2) p u)
        (mfderiv (LieGroupoid.composableModel EG EM) IG
          (fun q : toLieGroupoid.ComposablePairs ↦ q.pair.2) p w)

namespace SymplecticGroupoid
section General

variable {EM HM : Type u} {EG HG : Type v} {M : Type w} {G₀ : Type z}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace G₀] [ChartedSpace HG G₀] [IsManifold IG ∞ G₀]
  (S : SymplecticGroupoid IM IG M G₀)

/-- Multiplicativity of `S.omega` pulled back along any smooth pair `f₁, f₂ : Z → G₀`
satisfying `S.src (f₁ z) = S.tgt (f₂ z)`. -/
theorem eval₂_mul_comp {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G₀} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, S.src (f₁ z) = S.tgt (f₂ z)) (z : Z) (u w : TangentSpace IZ z) :
    S.omega.eval₂ (S.mul (f₁ z) (f₂ z))
        (mfderiv IZ IG (fun y ↦ S.mul (f₁ y) (f₂ y)) z u)
        (mfderiv IZ IG (fun y ↦ S.mul (f₁ y) (f₂ y)) z w) =
      S.omega.eval₂ (f₁ z) (mfderiv IZ IG f₁ z u) (mfderiv IZ IG f₁ z w) +
        S.omega.eval₂ (f₂ z) (mfderiv IZ IG f₂ z u) (mfderiv IZ IG f₂ z w) := by
  let Φ : Z → S.toLieGroupoid.ComposablePairs := fun y ↦ ⟨(f₁ y, f₂ y), h y⟩
  have hΦ : MDifferentiableAt IZ (LieGroupoid.composableModel EG EM) Φ z :=
    (S.toLieGroupoid.contMDiff_mk_composablePairs hf₁ hf₂ h z).mdifferentiableAt (by simp)
  have hm := S.eval₂_mul (Φ z) (mfderiv IZ (LieGroupoid.composableModel EG EM) Φ z u)
    (mfderiv IZ (LieGroupoid.composableModel EG EM) Φ z w)
  have hm_d :=
    (S.toLieGroupoid.contMDiff_mul_composablePairs (Φ z)).mdifferentiableAt (by simp)
  have h1_d :=
    (S.toLieGroupoid.contMDiff_fst_composablePairs (Φ z)).mdifferentiableAt (by simp)
  have h2_d :=
    (S.toLieGroupoid.contMDiff_snd_composablePairs (Φ z)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp_apply z hm_d hΦ u, ← mfderiv_comp_apply z hm_d hΦ w,
    ← mfderiv_comp_apply z h1_d hΦ u, ← mfderiv_comp_apply z h1_d hΦ w,
    ← mfderiv_comp_apply z h2_d hΦ u, ← mfderiv_comp_apply z h2_d hΦ w] at hm
  exact hm

/-- Isotropy of the unit section: `u^* ω = 0` pointwise on tangent vectors. -/
theorem eval₂_unit_eq_zero (x : M) (u w : TangentSpace IM x) :
    S.omega.eval₂ (S.unit x) (mfderiv IM IG S.unit x u) (mfderiv IM IG S.unit x w) = 0 := by
  have hm := S.eval₂_mul_comp S.contMDiff_unit S.contMDiff_unit
    (fun y ↦ (S.src_unit y).trans (S.tgt_unit y).symm) x u w
  have hmul : (fun y : M ↦ S.mul (S.unit y) (S.unit y)) = S.unit := funext fun y ↦
    S.toLieGroupoid.mul_eq_right_of_eq_unit (congrArg S.unit (S.tgt_unit y).symm)
  have hcast : ∀ {f : M → G₀} (hf : f = S.unit),
      S.omega.eval₂ (f x) (mfderiv IM IG f x u) (mfderiv IM IG f x w) =
        S.omega.eval₂ (S.unit x) (mfderiv IM IG S.unit x u) (mfderiv IM IG S.unit x w) := by
    intro f hf; subst hf; rfl
  rw [hcast hmul] at hm; linarith

/-- Pullback form of `eval₂_unit_eq_zero`: `SmoothForm.mpullback S.unit _ S.omega = 0`. -/
@[simp, grind =] theorem mpullback_unit_omega :
    TauCeti.SmoothForm.mpullback S.unit S.contMDiff_unit S.omega = 0 := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro x u w; rw [TauCeti.SmoothForm.eval₂_mpullback, S.eval₂_unit_eq_zero]; simp

/-- Anti-symplectomorphic inversion: `ι^* ω = -ω` pointwise on tangent vectors. -/
theorem eval₂_inv_eq_neg (g : G₀) (u w : TangentSpace IG g) :
    S.omega.eval₂ (S.inv g) (mfderiv IG IG S.inv g u) (mfderiv IG IG S.inv g w) =
      -S.omega.eval₂ g u w := by
  have hm := S.eval₂_mul_comp (f₁ := id) contMDiff_id S.contMDiff_inv
    (fun h ↦ (S.tgt_inv h).symm) g u w
  have hmul : (fun y : G₀ ↦ S.mul (id y) (S.inv y)) = S.unit ∘ S.tgt :=
    funext S.mul_inv_right
  have hcast : ∀ {f : G₀ → G₀} (hf : f = S.unit ∘ S.tgt),
      S.omega.eval₂ (f g) (mfderiv IG IG f g u) (mfderiv IG IG f g w) =
        S.omega.eval₂ ((S.unit ∘ S.tgt) g) (mfderiv IG IG (S.unit ∘ S.tgt) g u)
          (mfderiv IG IG (S.unit ∘ S.tgt) g w) := by
    intro f hf; subst hf; rfl
  rw [hcast hmul, Function.comp_apply,
    mfderiv_comp_apply g (S.contMDiff_unit.mdifferentiableAt (by simp))
      (S.contMDiff_tgt.mdifferentiableAt (by simp)) u,
    mfderiv_comp_apply g (S.contMDiff_unit.mdifferentiableAt (by simp))
      (S.contMDiff_tgt.mdifferentiableAt (by simp)) w,
    S.eval₂_unit_eq_zero (S.tgt g)] at hm
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hm; linarith

/-- Pullback form of `eval₂_inv_eq_neg`: `SmoothForm.mpullback S.inv _ S.omega = -S.omega`. -/
@[simp, grind =] theorem mpullback_inv_omega :
    TauCeti.SmoothForm.mpullback S.inv S.contMDiff_inv S.omega = -S.omega := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro g u w; rw [TauCeti.SmoothForm.eval₂_mpullback, S.eval₂_inv_eq_neg]; simp

end General

section PairSymplectic

/-- The pair symplectic groupoid `(M × M, pr₂^* ω₀ - pr₁^* ω₀) ⇉ M` associated with any symplectic
manifold `(M, ω₀)` (matching `src (x, y) = x`, `tgt (x, y) = y`, and
`mul (y, z) (x, y) = (x, z)`). -/
@[expose] def pair {EM HM : Type u}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (ω₀ : TauCeti.SmoothTwoForm IM M) (hω₀ : ω₀.IsSymplectic) :
    SymplecticGroupoid IM (IM.prod IM) M (M × M) where
  toLieGroupoid := LieGroupoid.pair IM M
  omega := TauCeti.SmoothTwoForm.prod (-ω₀) ω₀
  isSymplectic := TauCeti.SmoothTwoForm.IsSymplectic.prod
    ⟨hω₀.isClosed.neg, hω₀.isNondegenerate.neg⟩ hω₀
  eval₂_mul p u w := by
    let P := LieGroupoid.pair IM M
    let KM := LieGroupoid.composableModel (EM × EM) EM
    have heval : ∀ (g : P.ComposablePairs → M × M) (hg : ContMDiff KM (IM.prod IM) ∞ g),
        (TauCeti.SmoothTwoForm.prod (-ω₀) ω₀).eval₂ (g p)
          (mfderiv KM (IM.prod IM) g p u) (mfderiv KM (IM.prod IM) g p w) =
        -ω₀.eval₂ ((Prod.fst ∘ g) p) (mfderiv KM IM (Prod.fst ∘ g) p u)
          (mfderiv KM IM (Prod.fst ∘ g) p w) +
        ω₀.eval₂ ((Prod.snd ∘ g) p) (mfderiv KM IM (Prod.snd ∘ g) p u)
          (mfderiv KM IM (Prod.snd ∘ g) p w) := fun g hg ↦ by
      simp only [TauCeti.SmoothTwoForm.prod_def, TauCeti.SmoothBundleForm.eval₂_add,
        TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothBundleForm.eval₂_neg]
      rw [← mfderiv_comp_apply p ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp))
            (hg.mdifferentiableAt (by simp)) u,
          ← mfderiv_comp_apply p ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp))
            (hg.mdifferentiableAt (by simp)) w,
          ← mfderiv_comp_apply p ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp))
            (hg.mdifferentiableAt (by simp)) u,
          ← mfderiv_comp_apply p ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp))
            (hg.mdifferentiableAt (by simp)) w]; rfl
    change _ = (TauCeti.SmoothTwoForm.prod (-ω₀) ω₀).eval₂ p.pair.1 _ _ +
      (TauCeti.SmoothTwoForm.prod (-ω₀) ω₀).eval₂ p.pair.2 _ _
    rw [heval _ P.contMDiff_mul_composablePairs,
      heval _ P.contMDiff_fst_composablePairs, heval _ P.contMDiff_snd_composablePairs]
    have hmid : (Prod.fst ∘ (fun q : P.ComposablePairs ↦ q.pair.1) : P.ComposablePairs → M) =
        Prod.snd ∘ (fun q : P.ComposablePairs ↦ q.pair.2) := funext fun q ↦ q.composable
    have h1 : Prod.fst ∘ (fun q : P.ComposablePairs ↦ P.mul q.pair.1 q.pair.2) =
        (Prod.fst ∘ fun q : P.ComposablePairs ↦ q.pair.2) := rfl
    have h2 : Prod.snd ∘ (fun q : P.ComposablePairs ↦ P.mul q.pair.1 q.pair.2) =
        (Prod.snd ∘ fun q : P.ComposablePairs ↦ q.pair.1) := rfl
    rw [h1, h2, hmid]; ring

@[simp] theorem pair_toLieGroupoid {EM HM : Type u}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (ω₀ : TauCeti.SmoothTwoForm IM M) (hω₀ : ω₀.IsSymplectic) :
    (pair IM M ω₀ hω₀).toLieGroupoid = LieGroupoid.pair IM M := rfl

@[simp] theorem pair_omega {EM HM : Type u}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (ω₀ : TauCeti.SmoothTwoForm IM M) (hω₀ : ω₀.IsSymplectic) :
    (pair IM M ω₀ hω₀).omega = TauCeti.SmoothTwoForm.prod (-ω₀) ω₀ := rfl

/-- Concrete non-degenerate four-dimensional symplectic groupoid `(ℝ × ℝ) × (ℝ × ℝ) ⇉ ℝ × ℝ`
built from the standard symplectic form on `ℝ²`. -/
@[expose] def stdPlanePair :
    SymplecticGroupoid 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
      (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)) :=
  pair 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth
    (TauCeti.stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth

/-- Non-vacuity witness: the symplectic form of `stdPlanePair` is nowhere zero. -/
theorem stdPlanePair_omega_ne_zero (p : (ℝ × ℝ) × (ℝ × ℝ)) : stdPlanePair.omega.1 p ≠ 0 :=
  stdPlanePair.isSymplectic.isNondegenerate.apply_ne_zero p

end PairSymplectic
end SymplecticGroupoid

/-! ### Tangent maps of submersions and immersions -/

section TangentSubmersion
variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

variable [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- If `f : M → N` is a `C^∞` submersion from a boundaryless finite-dimensional real manifold `M`
to a finite-dimensional real manifold `N`, then
`tangentMap IM IN f : TangentBundle IM M → TangentBundle IN N` is a `C^∞` submersion. -/
theorem IsSubmersion.tangentMap {f : M → N} (hf : IsSubmersion IM IN ∞ f) :
    IsSubmersion IM.tangent IN.tangent ∞ (_root_.tangentMap IM IN f) := by
  refine ((hf.contMDiff.contMDiff_tangentMap le_rfl).isSubmersionOfComplement_of_surjective_mfderiv
    (WithTop.coe_le_coe.mpr le_top) fun p ξ ↦ ?_).isSubmersion
  let x : M := p.proj; let q₀ : TangentBundle IN N := _root_.tangentMap IM IN f p
  obtain ⟨U, hU, hfxU, s, hsx, hs_smooth, hfs⟩ :=
    (hf.isSubmersionAt x).exists_contMDiffOn_section
  have hfs_ev : ∀ y ∈ U, f ∘ s =ᶠ[𝓝 y] id := fun y hy ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, hfs⟩
  have hdf_ds : ∀ y ∈ U, ∀ w : TangentSpace IN y,
      mfderiv IM IN f (s y) (mfderiv IN IM s y w) = tangentSpaceCast IN y (f (s y)) w := by
    intro y hy w
    rw [← mfderiv_comp_apply y (hf.contMDiff.mdifferentiableAt (by simp))
        ((hs_smooth.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) w,
      DFunLike.congr_fun (hfs_ev y hy).mfderiv_eq w, mfderiv_id]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; rfl
  let u₀ : TangentSpace IM x :=
    p.2 - tangentSpaceCast IM (s (f x)) x (mfderiv IN IM s (f x) (mfderiv IM IN f x p.2))
  have hu₀ : u₀ ∈ (mfderiv IM IN f x).ker := by
    rw [LinearMap.mem_ker]; change mfderiv IM IN f x u₀ = 0
    rw [map_sub, mfderiv_tangentSpaceCast f hsx, hdf_ds (f x) hfxU,
      tangentSpaceCast_symm_apply (congrArg f hsx).symm, sub_self]
  obtain ⟨W, hW, hxW, X, hX_smooth, hX_ker, hXx⟩ :=
    (hf.isContMDiffDistribution_ker_mfderiv
      (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞)).exists_contMDiffOn_apply_eq ⟨u₀, hu₀⟩
  let σ : TangentBundle IN N → TangentBundle IM M := fun q ↦
    TotalSpace.mk' EM (s q.proj) (mfderiv IN IM s q.proj q.2 + X (s q.proj))
  have hsfxW : s q₀.proj ∈ W := hsx.symm ▸ hxW
  have hs_at : ContMDiffAt IN IM ∞ s q₀.proj := hs_smooth.contMDiffAt (hU.mem_nhds hfxU)
  have hprojN := contMDiff_proj (B := N) (F := EN) (IB := IN) (TangentSpace IN) (n := ∞)
  have hσ_at : ContMDiffAt IN.tangent IM.tangent ∞ σ q₀ :=
    (hs_at.contMDiffAt_tangentMap le_rfl).add_sectionAlong
      ((hX_smooth.contMDiffAt (hW.mem_nhds hsfxW)).comp q₀ (hs_at.comp q₀ hprojN.contMDiffAt))
  have hσ_q₀ : σ q₀ = p := by
    apply tangentBundle_ext (x₁ := s (f x)) (x₂ := x) hsx
    have hsec : ∀ {z : M} (hz : z = x), X z = tangentSpaceCast IM x z (X x) := by
      intro z hz; subst hz; rfl
    have hX_eq : X (s (f x)) = tangentSpaceCast IM x (s (f x)) u₀ :=
      (hsec hsx).trans (congrArg (tangentSpaceCast IM x (s (f x))) hXx)
    change mfderiv IN IM s (f x) (mfderiv IM IN f x p.2) + X (s (f x)) =
      tangentSpaceCast IM x (s (f x)) p.2
    rw [hX_eq, map_sub, tangentSpaceCast_symm_apply hsx]; abel
  have hnhds : TotalSpace.proj ⁻¹' (U ∩ s ⁻¹' W) ∈ 𝓝 q₀ :=
    hprojN.continuous.continuousAt.preimage_mem_nhds (Filter.inter_mem (hU.mem_nhds hfxU)
      (hs_at.continuousAt.preimage_mem_nhds (hW.mem_nhds hsfxW)))
  have hcomp_ev : (_root_.tangentMap IM IN f) ∘ σ =ᶠ[𝓝 q₀] id :=
    Filter.eventuallyEq_of_mem hnhds fun q ⟨hqU, hqW⟩ ↦ by
      have hXz : mfderiv IM IN f (s q.proj) (X (s q.proj)) = 0 := hX_ker (s q.proj) hqW
      change (⟨f (s q.proj), mfderiv IM IN f (s q.proj)
        (mfderiv IN IM s q.proj q.2 + X (s q.proj))⟩ : TangentBundle IN N) = ⟨q.proj, q.2⟩
      rw [map_add, hXz, add_zero, hdf_ds q.proj hqU q.2]
      exact tangentBundle_ext (hfs q.proj hqU) rfl
  have hd := DFunLike.congr_fun (hcomp_ev.mfderiv_eq (I := IN.tangent) (I' := IN.tangent)) ξ
  have hTf_mdiff : MDifferentiableAt IM.tangent IN.tangent (_root_.tangentMap IM IN f) (σ q₀) :=
    (hf.contMDiff.contMDiff_tangentMap (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞)).mdifferentiableAt (by simp)
  rw [mfderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    mfderiv_comp_apply q₀ hTf_mdiff (hσ_at.mdifferentiableAt (by simp)) ξ] at hd
  refine ⟨tangentSpaceCast IM.tangent (σ q₀) p (mfderiv IN.tangent IM.tangent σ q₀ ξ), ?_⟩
  rw [mfderiv_tangentSpaceCast (_root_.tangentMap IM IN f) hσ_q₀, hd]
  exact tangentSpaceCast_symm_apply (congrArg (_root_.tangentMap IM IN f) hσ_q₀).symm ξ

variable [IN.Boundaryless] in
/-- If `f : M → N` is a `C^∞` immersion between boundaryless real manifolds, then at every
`z : TangentBundle IM M` the differential of `tangentMap IM IN f` is injective. -/
theorem IsImmersion.injective_mfderiv_tangentMap {f : M → N} (hf : IsImmersion IM IN ∞ f)
    (z : TangentBundle IM M) :
    Injective (mfderiv IM.tangent IN.tangent (_root_.tangentMap IM IN f) z) := by
  let x : M := z.proj; let h := hf.isImmersionAt x
  let φ := h.domChart.toPartialDiffeomorphOfMemMaximalAtlas h.domChart_mem_maximalAtlas
  let ψ := h.codChart.toPartialDiffeomorphOfMemMaximalAtlas h.codChart_mem_maximalAtlas
  let π₁ : EN →L[ℝ] EM :=
    (ContinuousLinearMap.fst ℝ EM h.complement).comp h.equiv.symm.toContinuousLinearMap
  let r : N → M := fun y ↦ φ.symm (π₁ (ψ y))
  have hπ_eq : ∀ y ∈ h.domChart.source, π₁ (ψ (f y)) = φ y := fun y hy ↦ by
    have hy_ext : y ∈ (h.domChart.extend IM).source := by simpa using hy
    have hw := h.writtenInCharts ((h.domChart.extend IM).map_source hy_ext)
    dsimp only [Function.comp_apply] at hw; rw [(h.domChart.extend IM).left_inv hy_ext] at hw
    rw [h.codChart.toPartialDiffeomorphOfMemMaximalAtlas_apply h.codChart_mem_maximalAtlas (f y),
      h.domChart.toPartialDiffeomorphOfMemMaximalAtlas_apply h.domChart_mem_maximalAtlas y]
    change π₁ ((h.codChart.extend IN) (f y)) = (h.domChart.extend IM) y
    rw [hw]; simp [π₁]
  have hrf : ∀ y ∈ h.domChart.source, (r ∘ f) y = id y := fun y hy ↦ by
    have hy_φ : y ∈ φ.source := by
      rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source]
    dsimp [r]; rw [hπ_eq y hy]; exact φ.left_inv hy_φ
  let V : Set N := ψ.source ∩ (π₁ ∘ ψ) ⁻¹' φ.target
  have hV_open : IsOpen V := ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source
    (π₁.continuous.isOpen_preimage _ φ.open_target)
  have hmem_V : ∀ y ∈ h.domChart.source, f y ∈ V := fun y hy ↦
    ⟨by rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source]
        exact h.source_subset_preimage_source hy,
     by change π₁ (ψ (f y)) ∈ φ.target; rw [hπ_eq y hy]; exact φ.map_source
          (by rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source])⟩
  have hr_on : ContMDiffOn IN IM ∞ r V := φ.symm.contMDiffOn.comp
    ((π₁.contDiff.contMDiff.contMDiffOn (s := univ)).comp
      (ψ.contMDiffOn.mono Set.inter_subset_left) (fun _ _ ↦ trivial)) (fun _ hy ↦ hy.2)
  have hTr_at : ContMDiffAt IN.tangent IM.tangent ∞ (_root_.tangentMap IN IM r)
      (_root_.tangentMap IM IN f z) :=
    (hr_on.contMDiffAt (hV_open.mem_nhds (hmem_V x h.mem_domChart_source))).contMDiffAt_tangentMap
      le_rfl
  have hTf_at : ContMDiffAt IM.tangent IN.tangent ∞ (_root_.tangentMap IM IN f) z :=
    (hf.contMDiff.contMDiff_tangentMap le_rfl).contMDiffAt
  have hW_nhds : TotalSpace.proj ⁻¹' h.domChart.source ∈ 𝓝 z :=
    (h.domChart.open_source.preimage
      (contMDiff_proj (B := M) (F := EM) (IB := IM) (TangentSpace IM) (n := ∞)).continuous).mem_nhds
      h.mem_domChart_source
  have hcomp_ev : (_root_.tangentMap IN IM r) ∘ (_root_.tangentMap IM IN f) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem hW_nhds fun q hq ↦ by
      have hr_q : MDifferentiableAt IN IM r (f q.proj) :=
        (hr_on.contMDiffAt (hV_open.mem_nhds (hmem_V q.proj hq))).mdifferentiableAt (by simp)
      have hf_q : MDifferentiableAt IM IN f q.proj := hf.contMDiff.mdifferentiableAt (by simp)
      dsimp only [Function.comp_apply]; rw [← tangentMap_comp_at q hr_q hf_q]
      exact (tangentMap_eq_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨h.domChart.source, h.domChart.open_source.mem_nhds hq, hrf⟩)).trans (by rw [tangentMap_id])
  refine Function.LeftInverse.injective (g := fun w ↦ tangentSpaceCast IM.tangent
    ((_root_.tangentMap IN IM r ∘ _root_.tangentMap IM IN f) z) z
    (mfderiv IN.tangent IM.tangent (_root_.tangentMap IN IM r)
      (_root_.tangentMap IM IN f z) w)) fun ξ ↦ ?_
  dsimp only
  have hd := DFunLike.congr_fun (hcomp_ev.mfderiv_eq (I := IM.tangent) (I' := IM.tangent)) ξ
  rw [mfderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    mfderiv_comp_apply z (hTr_at.mdifferentiableAt (by simp))
      (hTf_at.mdifferentiableAt (by simp)) ξ] at hd
  rw [hd]; exact tangentSpaceCast_symm_apply hcomp_ev.eq_of_nhds.symm ξ

end TangentSubmersion

/-! ### Smooth VB-groupoids, the tangent VB-groupoid `TG ⇉ TM`, and right-invariant fields -/

/-- A smooth VB-groupoid structure on smooth real vector bundles `E → M` and `V → G₀` over a Lie
groupoid `G : LieGroupoid IM IG M G₀`, combining a smooth Lie groupoid structure on the total
spaces `TotalSpace FV V ⇉ TotalSpace FE E` with a compatible `ℝ`-linear `VBGroupoid` structure on
fibers over `G.toCategoryGroupoid`. -/
structure SmoothVBGroupoid {EM HM : Type u} {EG HG : Type v} {M : Type w} {G₀ : Type z}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IM : ModelWithCorners ℝ EM HM} {IG : ModelWithCorners ℝ EG HG}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [TopologicalSpace G₀] [ChartedSpace HG G₀] [IsManifold IG ∞ G₀]
    (G : LieGroupoid IM IG M G₀) {FE FV : Type*}
    [NormedAddCommGroup FE] [NormedSpace ℝ FE]
    [NormedAddCommGroup FV] [NormedSpace ℝ FV]
    (E : M → Type*) [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle FE E] [VectorBundle ℝ FE E] [ContMDiffVectorBundle ∞ FE E IM]
    (V : G₀ → Type*) [TopologicalSpace (TotalSpace FV V)] [∀ g, TopologicalSpace (V g)]
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    [FiberBundle FV V] [VectorBundle ℝ FV V] [ContMDiffVectorBundle ∞ FV V IG] where
  /-- Smooth Lie groupoid structure on the vector-bundle total spaces `V ⇉ E`. -/
  totalGroupoid : LieGroupoid (IM.prod 𝓘(ℝ, FE)) (IG.prod 𝓘(ℝ, FV))
    (TotalSpace FE E) (TotalSpace FV V)
  /-- Underlying fiberwise `ℝ`-linear algebraic `VBGroupoid` structure over
  `G.toCategoryGroupoid`. -/
  toVBGroupoid : let _ := G.toCategoryGroupoid
    VBGroupoid ℝ M E (fun {x y : M} (g : x ⟶ y) ↦ V g.1)
  totalGroupoid_src : let _ := G.toCategoryGroupoid; ∀ {x y : M} (g : x ⟶ y) (v : V g.1),
    totalGroupoid.src ⟨g.1, v⟩ = ⟨x, toVBGroupoid.src g v⟩
  totalGroupoid_tgt : let _ := G.toCategoryGroupoid; ∀ {x y : M} (g : x ⟶ y) (v : V g.1),
    totalGroupoid.tgt ⟨g.1, v⟩ = ⟨y, toVBGroupoid.tgt g v⟩
  totalGroupoid_unit : let _ := G.toCategoryGroupoid; ∀ (x : M) (e : E x),
    totalGroupoid.unit ⟨x, e⟩ = ⟨G.unit x, toVBGroupoid.unit x e⟩
  totalGroupoid_inv : let _ := G.toCategoryGroupoid; ∀ {x y : M} (g : x ⟶ y) (v : V g.1),
    totalGroupoid.inv ⟨g.1, v⟩ = ⟨G.inv g.1, toVBGroupoid.inv g v⟩
  totalGroupoid_mul : let _ := G.toCategoryGroupoid; ∀ {x y z : M} (g : x ⟶ y) (h : y ⟶ z)
    (v : V g.1) (w : V h.1) (hvw : toVBGroupoid.tgt g v = toVBGroupoid.src h w),
    totalGroupoid.mul ⟨h.1, w⟩ ⟨g.1, v⟩ = ⟨(g ≫ h).1, toVBGroupoid.comp v w hvw⟩

end Manifold

namespace LieGroupoid

universe u v w z

/-- Model space with corners for `G.TGComposablePairs`. -/
abbrev tgComposableModel (EG EM : Type*)
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [NormedAddCommGroup EM] [NormedSpace ℝ EM] :=
  𝓘(ℝ, Fin (Module.finrank ℝ (EG × EG) + Module.finrank ℝ (EG × EG) -
    Module.finrank ℝ (EM × EM)) → ℝ)

section TangentVBGroupoid

variable {EM HM : Type u} {EG HG : Type v} {M : Type w} {G₀ : Type z}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace G₀] [ChartedSpace HG G₀] [IsManifold IG ∞ G₀]
  (G : LieGroupoid IM IG M G₀)

/-- Space of tangentially composable arrow vectors `TG^{(2)} = {(u, v) ∈ TG × TG | Ts(u) = Tt(v)}`,
packaged as a nominal structure to carry its own manifold atlas. -/
@[ext] structure TGComposablePairs where
  /-- Underlying pair `(u, v) ∈ TG₀ × TG₀`. -/
  pair : TangentBundle IG G₀ × TangentBundle IG G₀
  /-- Tangential composability condition `T(src) u = T(tgt) v`. -/
  composable : _root_.tangentMap IG IM G.src pair.1 = _root_.tangentMap IG IM G.tgt pair.2

/-- Subspace topology on `G.TGComposablePairs` induced by `TGComposablePairs.pair`. -/
instance instTopologicalSpaceTGComposablePairs : TopologicalSpace G.TGComposablePairs :=
  TopologicalSpace.induced TGComposablePairs.pair inferInstance

/-- Canonical homeomorphism between `G.TGComposablePairs` and the subtype
`{P : TG₀ × TG₀ // T(src) P.1 = T(tgt) P.2}`. -/
@[expose] def tgComposablePairsHomeomorph :
    G.TGComposablePairs ≃ₜ
      {P : TangentBundle IG G₀ × TangentBundle IG G₀ //
        _root_.tangentMap IG IM G.src P.1 = _root_.tangentMap IG IM G.tgt P.2} where
  toFun P := ⟨P.pair, P.composable⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

omit [IM.Boundaryless] in
private theorem tgTransverse_src_tgt :
    ∀ P : TangentBundle IG G₀ × TangentBundle IG G₀,
      _root_.tangentMap IG IM G.src P.1 = _root_.tangentMap IG IM G.tgt P.2 →
      (mfderiv IG.tangent IM.tangent (_root_.tangentMap IG IM G.src) P.1).range ⊔
        (((tangentSpaceCast IM.tangent (_root_.tangentMap IG IM G.tgt P.2)
          (_root_.tangentMap IG IM G.src P.1)).toContinuousLinearMap).comp
          (mfderiv IG.tangent IM.tangent (_root_.tangentMap IG IM G.tgt) P.2)).range = ⊤ :=
  Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
    G.isSubmersion_src.tangentMap (_root_.tangentMap IG IM G.tgt)

private theorem tgTpIsManifold :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      (G.contMDiff_src.contMDiff_tangentMap le_rfl)
      (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
    IsManifold (tgComposableModel EG EM) ∞
      {P : TangentBundle IG G₀ × TangentBundle IG G₀ //
        _root_.tangentMap IG IM G.src P.1 = _root_.tangentMap IG IM G.tgt P.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  TauCeti.isManifold_transverseFiberProduct (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)

/-- Canonical transverse fiber-product `ChartedSpace` structure on `G.TGComposablePairs`. -/
instance instChartedSpaceTGComposablePairs :
    ChartedSpace (Fin (Module.finrank ℝ (EG × EG) + Module.finrank ℝ (EG × EG) -
      Module.finrank ℝ (EM × EM)) → ℝ) G.TGComposablePairs :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl)
    (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
      G.isSubmersion_src.tangentMap (_root_.tangentMap IG IM G.tgt))
  G.tgComposablePairsHomeomorph.pullbackChartedSpace

/-- Canonical `C^∞` manifold structure on `G.TGComposablePairs`. -/
instance instIsManifoldTGComposablePairs {n : ℕ∞ω} [ENat.LEInfty n] :
    IsManifold (tgComposableModel EG EM) n G.TGComposablePairs := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have _ := tgTpIsManifold G
  have _ : IsManifold (tgComposableModel EG EM) ∞ G.TGComposablePairs :=
    G.tgComposablePairsHomeomorph.pullback_isManifold (tgComposableModel EG EM) ∞
  exact IsManifold.of_le ENat.LEInfty.out

/-- Canonical `C^∞` diffeomorphism identifying `G.TGComposablePairs` with the transverse
fiber-product subtype `{P : TG₀ × TG₀ // T(src) P.1 = T(tgt) P.2}`. -/
def tgComposablePairsDiffeomorph :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      (G.contMDiff_src.contMDiff_tangentMap le_rfl)
      (G.contMDiff_tgt.contMDiff_tangentMap le_rfl)
      (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
        G.isSubmersion_src.tangentMap (_root_.tangentMap IG IM G.tgt))
    G.TGComposablePairs ≃ₘ^∞⟮tgComposableModel EG EM, tgComposableModel EG EM⟯
      {P : TangentBundle IG G₀ × TangentBundle IG G₀ //
        _root_.tangentMap IG IM G.src P.1 = _root_.tangentMap IG IM G.tgt P.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have _ := tgTpIsManifold G
  G.tgComposablePairsHomeomorph.pullbackDiffeomorph (tgComposableModel EG EM) ∞

@[simp] theorem tgComposablePairsDiffeomorph_apply (P : G.TGComposablePairs) :
    G.tgComposablePairsDiffeomorph P = ⟨P.pair, P.composable⟩ :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have _ := tgTpIsManifold G
  congrFun (G.tgComposablePairsHomeomorph.coe_pullbackDiffeomorph (tgComposableModel EG EM) ∞) P

@[simp] theorem tgComposablePairsDiffeomorph_symm_apply
    (P : {P : TangentBundle IG G₀ × TangentBundle IG G₀ //
      _root_.tangentMap IG IM G.src P.1 = _root_.tangentMap IG IM G.tgt P.2}) :
    (let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      (G.contMDiff_src.contMDiff_tangentMap le_rfl)
      (G.contMDiff_tgt.contMDiff_tangentMap le_rfl)
      (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
        G.isSubmersion_src.tangentMap (_root_.tangentMap IG IM G.tgt))
    G.tgComposablePairsDiffeomorph.symm P) = ⟨P.1, P.2⟩ :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have _ := tgTpIsManifold G
  congrFun
    (G.tgComposablePairsHomeomorph.coe_pullbackDiffeomorph_symm (tgComposableModel EG EM) ∞) P

/-- The inclusion `TGComposablePairs.pair : G.TGComposablePairs → TG₀ × TG₀` is a smooth
embedding. -/
theorem isSmoothEmbedding_coe_tgComposablePairs :
    Manifold.IsSmoothEmbedding (tgComposableModel EG EM) (IG.tangent.prod IG.tangent) ∞
      (TGComposablePairs.pair :
        G.TGComposablePairs → TangentBundle IG G₀ × TangentBundle IG G₀) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have _ := tgTpIsManifold G
  have hsub := TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) (G.contMDiff_src.contMDiff_tangentMap le_rfl)
    (G.contMDiff_tgt.contMDiff_tangentMap le_rfl) (tgTransverse_src_tgt G)
  have hcomp := TauCeti.isSmoothEmbedding_comp_diffeomorph G.tgComposablePairsDiffeomorph hsub
  rwa [show (Subtype.val ∘ G.tgComposablePairsDiffeomorph :
        G.TGComposablePairs → TangentBundle IG G₀ × TangentBundle IG G₀) =
      TGComposablePairs.pair from
    funext fun P ↦ congrArg Subtype.val (G.tgComposablePairsDiffeomorph_apply P)] at hcomp

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
private theorem mem_composableTangentSubmodule_of_tg (P : G.TGComposablePairs) :
    (P.pair.1.2, P.pair.2.2) ∈
      G.composableTangentSubmodule
        ⟨(P.pair.1.proj, P.pair.2.proj), congrArg TotalSpace.proj P.composable⟩ :=
  (G.mem_composableTangentSubmodule_iff _ _).mpr
    ((tangentBundle_eq_iff (IN := IM)).mp P.composable).2

/-- Tangent multiplication `TG^{(2)} → TG` defined via `G.mulTangent`. -/
def tgMul (P : G.TGComposablePairs) : TangentBundle IG G₀ :=
  ⟨G.mul P.pair.1.proj P.pair.2.proj,
    G.mulTangent ⟨(P.pair.1.proj, P.pair.2.proj), congrArg TotalSpace.proj P.composable⟩
      ⟨(P.pair.1.2, P.pair.2.2), G.mem_composableTangentSubmodule_of_tg P⟩⟩

@[simp] theorem tgMul_proj (P : G.TGComposablePairs) :
    (G.tgMul P).proj = G.mul P.pair.1.proj P.pair.2.proj := by
  dsimp only [tgMul]

/-- Canonical smooth map `T(G^{(2)}) → TG^{(2)}` induced by the two projections `pr₁, pr₂`. -/
def tangentComposableToTG (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    G.TGComposablePairs :=
  ⟨(_root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.1) z,
    _root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.2) z), by
    have hm := (G.mem_composableTangentSubmodule_iff z.proj
      (G.composableTangentEquiv z.proj z.2).1).mp (G.composableTangentEquiv z.proj z.2).2
    rw [G.composableTangentEquiv_fst, G.composableTangentEquiv_snd] at hm
    exact tangentBundle_ext z.proj.composable hm⟩

@[simp] theorem tangentComposableToTG_pair_fst
    (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    (G.tangentComposableToTG z).pair.1 =
      _root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.1) z := by
  rfl

@[simp] theorem tangentComposableToTG_pair_snd
    (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    (G.tangentComposableToTG z).pair.2 =
      _root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.2) z := by
  rfl

@[simp] theorem tgMul_tangentComposableToTG
    (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    G.tgMul (G.tangentComposableToTG z) =
      _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) z := by
  apply TotalSpace.mk_inj.mpr
  have harg : (⟨(mfderiv (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ q.pair.1) z.proj z.2,
      mfderiv (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.2) z.proj z.2),
      G.mem_composableTangentSubmodule_of_tg (G.tangentComposableToTG z)⟩ :
      G.composableTangentSubmodule z.proj) = G.composableTangentEquiv z.proj z.2 :=
    Subtype.ext (Prod.ext (G.composableTangentEquiv_fst z.proj z.2).symm
      (G.composableTangentEquiv_snd z.proj z.2).symm)
  exact (congrArg (G.mulTangent z.proj) harg).trans
    (G.mulTangent_composableTangentEquiv z.proj z.2)

/-- Bijectivity of `G.tangentComposableToTG : T(G^{(2)}) → TG^{(2)}`. -/
theorem bijective_tangentComposableToTG : Bijective G.tangentComposableToTG := by
  refine ⟨fun z₁ z₂ h ↦ ?_, fun P ↦ ?_⟩
  · have h₁ := congrArg (fun q : G.TGComposablePairs ↦ q.pair.1) h
    have h₂ := congrArg (fun q : G.TGComposablePairs ↦ q.pair.2) h
    have hp : z₁.proj = z₂.proj :=
      ComposablePairs.ext (Prod.ext (congrArg TotalSpace.proj h₁) (congrArg TotalSpace.proj h₂))
    rcases z₁ with ⟨p₁, ξ₁⟩; rcases z₂ with ⟨p₂, ξ₂⟩; dsimp only at hp; subst hp
    have hf₁ : (G.composableTangentEquiv p₁ ξ₁).1.1 = (G.composableTangentEquiv p₁ ξ₂).1.1 := by
      rw [G.composableTangentEquiv_fst, G.composableTangentEquiv_fst]; exact TotalSpace.mk_inj.mp h₁
    have hf₂ : (G.composableTangentEquiv p₁ ξ₁).1.2 = (G.composableTangentEquiv p₁ ξ₂).1.2 := by
      rw [G.composableTangentEquiv_snd, G.composableTangentEquiv_snd]; exact TotalSpace.mk_inj.mp h₂
    exact congrArg (TotalSpace.mk' _ p₁)
      ((G.composableTangentEquiv p₁).injective (Subtype.ext (Prod.ext hf₁ hf₂)))
  · let p : G.ComposablePairs :=
      ⟨(P.pair.1.proj, P.pair.2.proj), congrArg TotalSpace.proj P.composable⟩
    let uw : G.composableTangentSubmodule p :=
      ⟨(P.pair.1.2, P.pair.2.2), G.mem_composableTangentSubmodule_of_tg P⟩
    exact ⟨⟨p, (G.composableTangentEquiv p).symm uw⟩, TGComposablePairs.ext (Prod.ext
      (TotalSpace.mk_inj.mpr (G.mfderiv_fst_composableTangentEquiv_symm p uw))
      (TotalSpace.mk_inj.mpr (G.mfderiv_snd_composableTangentEquiv_symm p uw)))⟩

private theorem isLocalDiffeomorph_tangentComposableToTG :
    IsLocalDiffeomorph (composableModel EG EM).tangent (tgComposableModel EG EM) ∞
      G.tangentComposableToTG := by
  have hemb := G.isSmoothEmbedding_coe_tgComposablePairs
  have hΦ_smooth : ContMDiff (composableModel EG EM).tangent (tgComposableModel EG EM) ∞
      G.tangentComposableToTG :=
    hemb.contMDiff_iff_comp.mpr <|
      (G.contMDiff_fst_composablePairs.contMDiff_tangentMap le_rfl).prodMk
        (G.contMDiff_snd_composablePairs.contMDiff_tangentMap le_rfl)
  intro z
  have hinj_coe :=
    (G.isSmoothEmbedding_coe_composablePairs.isImmersion).injective_mfderiv_tangentMap z
  let Eprod : TangentBundle (IG.prod IG) (G₀ × G₀) ≃ₘ^∞⟮(IG.prod IG).tangent,
      IG.tangent.prod IG.tangent⟯ TangentBundle IG G₀ × TangentBundle IG G₀ :=
    { toEquiv := equivTangentBundleProd IG G₀ IG G₀
      contMDiff_toFun := contMDiff_equivTangentBundleProd
      contMDiff_invFun := contMDiff_equivTangentBundleProd_symm }
  have hcomp_eq : (TGComposablePairs.pair : G.TGComposablePairs → _) ∘ G.tangentComposableToTG =
      Eprod ∘ _root_.tangentMap (composableModel EG EM) (IG.prod IG) ComposablePairs.pair := by
    ext w : 1
    change (_root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.1) w,
        _root_.tangentMap (composableModel EG EM) IG (fun q : G.ComposablePairs ↦ q.pair.2) w) =
      equivTangentBundleProd IG G₀ IG G₀
        (_root_.tangentMap (composableModel EG EM) (IG.prod IG) ComposablePairs.pair w)
    rw [equivTangentBundleProd_eq_tangentMap_prod_tangentMap]; dsimp only
    have hval_diff := G.isSmoothEmbedding_coe_composablePairs.contMDiff.mdifferentiable (by simp)
    exact Prod.ext
      (congrFun (tangentMap_comp ((contMDiff_fst (n := ∞)).mdifferentiable (by simp)) hval_diff) w)
      (congrFun (tangentMap_comp ((contMDiff_snd (n := ∞)).mdifferentiable (by simp)) hval_diff) w)
  have hinj_sub : Injective (mfderiv (composableModel EG EM).tangent
      (IG.tangent.prod IG.tangent)
      ((TGComposablePairs.pair : G.TGComposablePairs → _) ∘ G.tangentComposableToTG) z) := by
    rw [hcomp_eq, Eprod.mfderiv_diffeomorph_comp (by simp), ContinuousLinearMap.coe_comp]
    exact (LeftInverse.injective (Eprod.mfderiv_symm_apply_mfderiv_apply (by simp) _)).comp hinj_coe
  have hinj_Φ : Injective (mfderiv (composableModel EG EM).tangent (tgComposableModel EG EM)
      G.tangentComposableToTG z) := by
    rw [mfderiv_comp z (hemb.contMDiff.mdifferentiableAt (by simp))
      (hΦ_smooth.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp] at hinj_sub
    exact Injective.of_comp hinj_sub
  have hdM_le_dG : Module.finrank ℝ EM ≤ Module.finrank ℝ EG :=
    LinearMap.finrank_le_finrank_of_surjective
      (G.isSubmersion_src.surjective_mfderiv (by simp) z.proj.pair.1)
  have hdim : Module.finrank ℝ
      ((Fin (Module.finrank ℝ EG + Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ) ×
        (Fin (Module.finrank ℝ EG + Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ)) =
      Module.finrank ℝ (Fin (Module.finrank ℝ (EG × EG) + Module.finrank ℝ (EG × EG) -
        Module.finrank ℝ (EM × EM)) → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΦ_smooth.contMDiffOn isOpen_univ
    (mem_univ z) BoundarylessManifold.isInteriorPoint (WithTop.coe_le_coe.mpr le_top) hinj_Φ hdim

/-- Canonical `C^∞` diffeomorphism `T(G^{(2)}) ≃ₘ^∞ TG^{(2)}`. -/
def tangentComposableDiffeomorph :
    TangentBundle (composableModel EG EM) G.ComposablePairs ≃ₘ^∞⟮(composableModel EG EM).tangent,
      tgComposableModel EG EM⟯ G.TGComposablePairs :=
  G.isLocalDiffeomorph_tangentComposableToTG.diffeomorphOfBijective
    G.bijective_tangentComposableToTG

@[simp] theorem tangentComposableDiffeomorph_apply
    (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    G.tangentComposableDiffeomorph z = G.tangentComposableToTG z :=
  congrFun
    (G.isLocalDiffeomorph_tangentComposableToTG.coe_diffeomorphOfBijective
      G.bijective_tangentComposableToTG) z

@[simp] theorem tangentComposableToTG_tangentComposableDiffeomorph_symm (P : G.TGComposablePairs) :
    G.tangentComposableToTG (G.tangentComposableDiffeomorph.symm P) = P := by
  rw [← G.tangentComposableDiffeomorph_apply]
  exact G.tangentComposableDiffeomorph.apply_symm_apply P

/-- Tangent multiplication intertwines `tangentComposableDiffeomorph` with `T(mul)`. -/
theorem tgMul_tangentComposableDiffeomorph
    (z : TangentBundle (composableModel EG EM) G.ComposablePairs) :
    G.tgMul (G.tangentComposableDiffeomorph z) =
      _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) z := by
  rw [G.tangentComposableDiffeomorph_apply, G.tgMul_tangentComposableToTG]

/-- Intertwining identity `T(m) ∘ Φ⁻¹ = tgMul`. -/
theorem tangentMap_mul_comp_tangentComposableDiffeomorph_symm :
    (_root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2)) ∘
      G.tangentComposableDiffeomorph.symm = G.tgMul := by
  ext P : 1
  rw [Function.comp_apply, ← G.tgMul_tangentComposableToTG,
    G.tangentComposableToTG_tangentComposableDiffeomorph_symm]

/-- Smoothness of tangent multiplication `G.tgMul : G.TGComposablePairs → TG₀`. -/
theorem contMDiff_tgMul : ContMDiff (tgComposableModel EG EM) IG.tangent ∞ G.tgMul := by
  rw [← G.tangentMap_mul_comp_tangentComposableDiffeomorph_symm]
  exact (G.contMDiff_mul_composablePairs.contMDiff_tangentMap le_rfl).comp
    G.tangentComposableDiffeomorph.symm.contMDiff

private theorem tgMul_eq_tangentMap {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G₀} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, G.src (f₁ z) = G.tgt (f₂ z)) (v : TangentBundle IZ Z)
    {u₁ u₂ : TangentBundle IG G₀}
    (hu₁ : _root_.tangentMap IZ IG f₁ v = u₁) (hu₂ : _root_.tangentMap IZ IG f₂ v = u₂)
    (huv : _root_.tangentMap IG IM G.src u₁ = _root_.tangentMap IG IM G.tgt u₂) :
    G.tgMul ⟨(u₁, u₂), huv⟩ =
      _root_.tangentMap IZ IG (fun z ↦ G.mul (f₁ z) (f₂ z)) v := by
  let γ : Z → G.ComposablePairs := fun z ↦ ⟨(f₁ z, f₂ z), h z⟩
  have hγ : ContMDiff IZ (composableModel EG EM) ∞ γ := G.contMDiff_mk_composablePairs hf₁ hf₂ h
  have hpair : G.tangentComposableToTG (_root_.tangentMap IZ (composableModel EG EM) γ v) =
      ⟨(u₁, u₂), huv⟩ := by
    apply TGComposablePairs.ext; apply Prod.ext
    · dsimp only [tangentComposableToTG]
      rw [← Function.comp_apply
          (f := _root_.tangentMap _ IG (fun q : G.ComposablePairs ↦ q.pair.1)),
        ← tangentMap_comp (G.contMDiff_fst_composablePairs.mdifferentiable (by simp))
          (hγ.mdifferentiable (by simp))]; exact hu₁
    · dsimp only [tangentComposableToTG]
      rw [← Function.comp_apply
          (f := _root_.tangentMap _ IG (fun q : G.ComposablePairs ↦ q.pair.2)),
        ← tangentMap_comp (G.contMDiff_snd_composablePairs.mdifferentiable (by simp))
          (hγ.mdifferentiable (by simp))]; exact hu₂
  rw [← hpair, G.tgMul_tangentComposableToTG,
    ← Function.comp_apply
      (f := _root_.tangentMap _ IG (fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2)),
    ← tangentMap_comp (G.contMDiff_mul_composablePairs.mdifferentiable (by simp))
      (hγ.mdifferentiable (by simp))]
  rfl

/-- Smooth Lie groupoid structure on `TangentBundle IG G₀ ⇉ TangentBundle IM M`. -/
def tangentLieGroupoid :
    LieGroupoid IM.tangent IG.tangent (TangentBundle IM M) (TangentBundle IG G₀) where
  src := _root_.tangentMap IG IM G.src; tgt := _root_.tangentMap IG IM G.tgt
  unit := _root_.tangentMap IM IG G.unit; inv := _root_.tangentMap IG IG G.inv
  mul u v := by
    classical
    exact if h : _root_.tangentMap IG IM G.src u = _root_.tangentMap IG IM G.tgt v then
      G.tgMul ⟨(u, v), h⟩ else u
  src_unit v := by
    rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
      ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
        (G.contMDiff_unit.mdifferentiable (by simp)),
      show G.src ∘ G.unit = id from funext G.src_unit, tangentMap_id]; rfl
  tgt_unit v := by
    rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
      ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
        (G.contMDiff_unit.mdifferentiable (by simp)),
      show G.tgt ∘ G.unit = id from funext G.tgt_unit, tangentMap_id]; rfl
  src_mul {u v} huv := by
    rw [dite_eq_left huv]
    obtain ⟨z, hz⟩ := G.bijective_tangentComposableToTG.2 ⟨(u, v), huv⟩
    have hv : _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ q.pair.2) z = v :=
      congrArg (fun P : G.TGComposablePairs ↦ P.pair.2) hz
    rw [← hz, G.tgMul_tangentComposableToTG,
      ← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
      ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
        (G.contMDiff_mul_composablePairs.mdifferentiable (by simp)),
      show (G.src ∘ fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) =
          G.src ∘ (fun q : G.ComposablePairs ↦ q.pair.2) from funext fun q ↦ G.src_mul q.composable,
      tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
        (G.contMDiff_snd_composablePairs.mdifferentiable (by simp)), Function.comp_apply, hv]
  tgt_mul {u v} huv := by
    rw [dite_eq_left huv]
    obtain ⟨z, hz⟩ := G.bijective_tangentComposableToTG.2 ⟨(u, v), huv⟩
    have hu : _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ q.pair.1) z = u :=
      congrArg (fun P : G.TGComposablePairs ↦ P.pair.1) hz
    rw [← hz, G.tgMul_tangentComposableToTG,
      ← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
      ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
        (G.contMDiff_mul_composablePairs.mdifferentiable (by simp)),
      show (G.tgt ∘ fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) =
          G.tgt ∘ (fun q : G.ComposablePairs ↦ q.pair.1) from funext fun q ↦ G.tgt_mul q.composable,
      tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
        (G.contMDiff_fst_composablePairs.mdifferentiable (by simp)), Function.comp_apply, hu]
  mul_unit_right v := by
    have hv : _root_.tangentMap IG IM G.src v =
        _root_.tangentMap IG IM G.tgt
          (_root_.tangentMap IM IG G.unit (_root_.tangentMap IG IM G.src v)) := by
      rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
        ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
          (G.contMDiff_unit.mdifferentiable (by simp)),
        show G.tgt ∘ G.unit = id from funext G.tgt_unit, tangentMap_id]; rfl
    rw [dite_eq_left hv]
    refine (G.tgMul_eq_tangentMap (f₁ := id) (f₂ := G.unit ∘ G.src) contMDiff_id
      (G.contMDiff_unit.comp G.contMDiff_src) (fun g ↦ (G.tgt_unit (G.src g)).symm) v
      (by rw [tangentMap_id]; rfl)
      (by rw [tangentMap_comp (G.contMDiff_unit.mdifferentiable (by simp))
        (G.contMDiff_src.mdifferentiable (by simp))]; rfl) _).trans ?_
    rw [show (fun z ↦ G.mul (id z) ((G.unit ∘ G.src) z)) = id from funext G.mul_unit_right,
      tangentMap_id]; rfl
  mul_unit_left v := by
    have hv : _root_.tangentMap IG IM G.src
          (_root_.tangentMap IM IG G.unit (_root_.tangentMap IG IM G.tgt v)) =
        _root_.tangentMap IG IM G.tgt v := by
      rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
        ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
          (G.contMDiff_unit.mdifferentiable (by simp)),
        show G.src ∘ G.unit = id from funext G.src_unit, tangentMap_id]; rfl
    rw [dite_eq_left hv]
    refine (G.tgMul_eq_tangentMap (f₁ := G.unit ∘ G.tgt) (f₂ := id)
      (G.contMDiff_unit.comp G.contMDiff_tgt) contMDiff_id (fun g ↦ G.src_unit (G.tgt g)) v
      (by rw [tangentMap_comp (G.contMDiff_unit.mdifferentiable (by simp))
        (G.contMDiff_tgt.mdifferentiable (by simp))]; rfl) (by rw [tangentMap_id]; rfl) _).trans ?_
    rw [show (fun z ↦ G.mul ((G.unit ∘ G.tgt) z) (id z)) = id from funext G.mul_unit_left,
      tangentMap_id]; rfl
  mul_assoc {u v w} huv hvw := by
    obtain ⟨z₁₂, hz₁₂⟩ := G.bijective_tangentComposableToTG.2 ⟨(u, v), huv⟩
    have hu : _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ q.pair.1) z₁₂ = u :=
      congrArg (fun P : G.TGComposablePairs ↦ P.pair.1) hz₁₂
    have hv : _root_.tangentMap (composableModel EG EM) IG
        (fun q : G.ComposablePairs ↦ q.pair.2) z₁₂ = v :=
      congrArg (fun P : G.TGComposablePairs ↦ P.pair.2) hz₁₂
    let s₂ : G.ComposablePairs → M := G.src ∘ (fun q : G.ComposablePairs ↦ q.pair.2)
    have hs₂ : ContMDiff (composableModel EG EM) IM ∞ s₂ :=
      G.contMDiff_src.comp G.contMDiff_snd_composablePairs
    have htrans₃ := Manifold.transverse_of_isSubmersion_right (IX := composableModel EG EM)
      (WithTop.coe_le_coe.mpr le_top) s₂ G.isSubmersion_tgt
    let _ : ChartedSpace _ {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} :=
      TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
        hs₂ G.contMDiff_tgt htrans₃
    have _ : IsManifold _ ∞ {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} :=
      TauCeti.isManifold_transverseFiberProduct (n := ∞) (WithTop.coe_le_coe.mpr le_top)
        hs₂ G.contMDiff_tgt htrans₃
    have hemb₃ := (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) hs₂ G.contMDiff_tgt htrans₃).contMDiff
    have hv_proj : s₂ z₁₂.proj = G.tgt w.proj :=
      (congrArg G.src (congrArg TotalSpace.proj hv)).trans (congrArg TotalSpace.proj hvw)
    let q₀ : {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} := ⟨(z₁₂.proj, w.proj), hv_proj⟩
    have hcomp_v : _root_.tangentMap (composableModel EG EM) IM s₂ z₁₂ =
        _root_.tangentMap IG IM G.tgt w := by
      rw [← hvw, ← hv, tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
        (G.contMDiff_snd_composablePairs.mdifferentiable (by simp))]; rfl
    obtain ⟨ζ, hζ₁, hζ₂⟩ := TauCeti.exists_mfderiv_eq_of_transverseFiberProduct (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) hs₂ G.contMDiff_tgt htrans₃ q₀ z₁₂.2 w.2
      ((tangentBundle_eq_iff (IN := IM)).mp hcomp_v).2
    let Z : TangentBundle _ {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} := ⟨q₀, ζ⟩
    let pr₁ : {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} → G.ComposablePairs :=
      Prod.fst ∘ Subtype.val
    let g₃ : {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} → G₀ := Prod.snd ∘ Subtype.val
    have hpr₁ : ContMDiff _ (composableModel EG EM) ∞ pr₁ := contMDiff_fst.comp hemb₃
    have hg₁ : ContMDiff _ IG ∞ (fun q ↦ (pr₁ q).pair.1) :=
      G.contMDiff_fst_composablePairs.comp hpr₁
    have hg₂ : ContMDiff _ IG ∞ (fun q ↦ (pr₁ q).pair.2) :=
      G.contMDiff_snd_composablePairs.comp hpr₁
    have hg₃ : ContMDiff _ IG ∞ g₃ := contMDiff_snd.comp hemb₃
    have hZ₁ : _root_.tangentMap _ (composableModel EG EM) pr₁ Z = z₁₂ := TotalSpace.mk_inj.mpr hζ₁
    have hg₁Z : _root_.tangentMap _ IG (fun q ↦ (pr₁ q).pair.1) Z = u := by
      rw [show (fun q ↦ (pr₁ q).pair.1) = (fun q : G.ComposablePairs ↦ q.pair.1) ∘ pr₁ from rfl,
        tangentMap_comp (G.contMDiff_fst_composablePairs.mdifferentiable (by simp))
          (hpr₁.mdifferentiable (by simp)), Function.comp_apply, hZ₁, hu]
    have hg₂Z : _root_.tangentMap _ IG (fun q ↦ (pr₁ q).pair.2) Z = v := by
      rw [show (fun q ↦ (pr₁ q).pair.2) = (fun q : G.ComposablePairs ↦ q.pair.2) ∘ pr₁ from rfl,
        tangentMap_comp (G.contMDiff_snd_composablePairs.mdifferentiable (by simp))
          (hpr₁.mdifferentiable (by simp)), Function.comp_apply, hZ₁, hv]
    have hg₃Z : _root_.tangentMap _ IG g₃ Z = w := TotalSpace.mk_inj.mpr hζ₂
    have huvZ := (G.tgMul_eq_tangentMap hg₁ hg₂ (fun q ↦ (pr₁ q).composable) Z hg₁Z hg₂Z huv).symm
    have hvwZ := (G.tgMul_eq_tangentMap hg₂ hg₃ (fun q ↦ q.2) Z hg₂Z hg₃Z hvw).symm
    have huv_w : _root_.tangentMap IG IM G.src (G.tgMul ⟨(u, v), huv⟩) =
        _root_.tangentMap IG IM G.tgt w := by
      rw [← hz₁₂, G.tgMul_tangentComposableToTG,
        ← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
        ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
          (G.contMDiff_mul_composablePairs.mdifferentiable (by simp)),
        show (G.src ∘ fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) = s₂ from
          funext fun q ↦ G.src_mul q.composable, hcomp_v]
    have hu_vw : _root_.tangentMap IG IM G.src u =
        _root_.tangentMap IG IM G.tgt (G.tgMul ⟨(v, w), hvw⟩) := by
      obtain ⟨z₂₃, hz₂₃⟩ := G.bijective_tangentComposableToTG.2 ⟨(v, w), hvw⟩
      have hv' : _root_.tangentMap (composableModel EG EM) IG
          (fun q : G.ComposablePairs ↦ q.pair.1) z₂₃ = v :=
        congrArg (fun P : G.TGComposablePairs ↦ P.pair.1) hz₂₃
      rw [← hz₂₃, G.tgMul_tangentComposableToTG,
        ← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
        ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
          (G.contMDiff_mul_composablePairs.mdifferentiable (by simp)),
        show (G.tgt ∘ fun q : G.ComposablePairs ↦ G.mul q.pair.1 q.pair.2) =
            G.tgt ∘ (fun q : G.ComposablePairs ↦ q.pair.1) from
          funext fun q ↦ G.tgt_mul q.composable,
        tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
          (G.contMDiff_fst_composablePairs.mdifferentiable (by simp)),
        Function.comp_apply, hv', huv]
    have hfun : (fun q : {q : G.ComposablePairs × G₀ // s₂ q.1 = G.tgt q.2} ↦
        G.mul (G.mul (pr₁ q).pair.1 (pr₁ q).pair.2) (g₃ q)) =
      fun q ↦ G.mul (pr₁ q).pair.1 (G.mul (pr₁ q).pair.2 (g₃ q)) :=
      funext fun q ↦ G.mul_assoc (pr₁ q).composable q.2
    rw [dite_eq_left huv, dite_eq_left hvw, dite_eq_left huv_w, dite_eq_left hu_vw]
    exact (G.tgMul_eq_tangentMap (G.contMDiff_mul_mk hg₁ hg₂ (fun q ↦ (pr₁ q).composable)) hg₃
        (fun q ↦ by rw [G.src_mul (pr₁ q).composable]; exact q.2) Z huvZ hg₃Z _).trans
      ((congrArg (fun F ↦ _root_.tangentMap _ IG F Z) hfun).trans
        (G.tgMul_eq_tangentMap hg₁ (G.contMDiff_mul_mk hg₂ hg₃ (fun q ↦ q.2))
          (fun q ↦ by
            have hq₂ : G.src (pr₁ q).pair.2 = G.tgt (g₃ q) := q.2
            change G.src (pr₁ q).pair.1 = _
            rw [G.tgt_mul hq₂]; exact (pr₁ q).composable) Z hg₁Z hvwZ _).symm)
  src_inv v := by
    rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
      ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
        (G.contMDiff_inv.mdifferentiable (by simp)),
      show G.src ∘ G.inv = G.tgt from funext G.src_inv]
  tgt_inv v := by
    rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
      ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
        (G.contMDiff_inv.mdifferentiable (by simp)),
      show G.tgt ∘ G.inv = G.src from funext G.tgt_inv]
  mul_inv_right v := by
    have hv : _root_.tangentMap IG IM G.src v =
        _root_.tangentMap IG IM G.tgt (_root_.tangentMap IG IG G.inv v) := by
      rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.tgt),
        ← tangentMap_comp (G.contMDiff_tgt.mdifferentiable (by simp))
          (G.contMDiff_inv.mdifferentiable (by simp)),
        show G.tgt ∘ G.inv = G.src from funext G.tgt_inv]
    rw [dite_eq_left hv]
    refine (G.tgMul_eq_tangentMap (f₁ := id) contMDiff_id G.contMDiff_inv
      (fun g ↦ (G.tgt_inv g).symm) v (by rw [tangentMap_id]; rfl) rfl _).trans ?_
    rw [show (fun z ↦ G.mul (id z) (G.inv z)) = G.unit ∘ G.tgt from funext G.mul_inv_right,
      tangentMap_comp (G.contMDiff_unit.mdifferentiable (by simp))
        (G.contMDiff_tgt.mdifferentiable (by simp))]; rfl
  mul_inv_left v := by
    have hv : _root_.tangentMap IG IM G.src (_root_.tangentMap IG IG G.inv v) =
        _root_.tangentMap IG IM G.tgt v := by
      rw [← Function.comp_apply (f := _root_.tangentMap IG IM G.src),
        ← tangentMap_comp (G.contMDiff_src.mdifferentiable (by simp))
          (G.contMDiff_inv.mdifferentiable (by simp)),
        show G.src ∘ G.inv = G.tgt from funext G.src_inv]
    rw [dite_eq_left hv]
    refine (G.tgMul_eq_tangentMap (f₂ := id) G.contMDiff_inv contMDiff_id
      G.src_inv v rfl (by rw [tangentMap_id]; rfl) _).trans ?_
    rw [show (fun z ↦ G.mul (G.inv z) (id z)) = G.unit ∘ G.src from funext G.mul_inv_left,
      tangentMap_comp (G.contMDiff_unit.mdifferentiable (by simp))
        (G.contMDiff_src.mdifferentiable (by simp))]; rfl
  contMDiff_src := G.contMDiff_src.contMDiff_tangentMap le_rfl
  contMDiff_tgt := G.contMDiff_tgt.contMDiff_tangentMap le_rfl
  contMDiff_unit := G.contMDiff_unit.contMDiff_tangentMap le_rfl
  contMDiff_inv := G.contMDiff_inv.contMDiff_tangentMap le_rfl
  contMDiffOn_mul p₀ hp₀ := by
    classical
    let S : Set (TangentBundle IG G₀ × TangentBundle IG G₀) :=
      {p | _root_.tangentMap IG IM G.src p.1 = _root_.tangentMap IG IM G.tgt p.2}
    let P₀ : G.TGComposablePairs := ⟨p₀, hp₀⟩
    have hemb := G.isSmoothEmbedding_coe_tgComposablePairs
    obtain ⟨V, hV, hp₀V, r, hr, hrf⟩ :=
      (hemb.isImmersion.isImmersionAt P₀).exists_contMDiffOn_retraction hemb.isEmbedding
    have hcomp : ContMDiffWithinAt (IG.tangent.prod IG.tangent) IG.tangent ∞
        (G.tgMul ∘ r) (S ∩ V) p₀ :=
      (G.contMDiff_tgMul.comp_contMDiffOn hr p₀ hp₀V).mono Set.inter_subset_right
    have heq : EqOn (fun p : TangentBundle IG G₀ × TangentBundle IG G₀ ↦
        if h : _root_.tangentMap IG IM G.src p.1 = _root_.tangentMap IG IM G.tgt p.2 then
          G.tgMul ⟨(p.1, p.2), h⟩ else p.1) (G.tgMul ∘ r) (S ∩ V) := by
      intro p ⟨hpS, hpV⟩
      let P : G.TGComposablePairs := ⟨p, hpS⟩
      have hpS' : _root_.tangentMap IG IM G.src p.1 = _root_.tangentMap IG IM G.tgt p.2 := hpS
      dsimp only; rw [dite_eq_left hpS', Function.comp_apply, show r p = P from hrf P hpV]
    exact (hcomp.congr heq (heq ⟨hp₀, hp₀V⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (hV.mem_nhds hp₀V))
  isSubmersion_src := G.isSubmersion_src.tangentMap
  isSubmersion_tgt := G.isSubmersion_tgt.tangentMap

@[simp] theorem tangentLieGroupoid_src :
    G.tangentLieGroupoid.src = _root_.tangentMap IG IM G.src := by
  dsimp only [tangentLieGroupoid]

@[simp] theorem tangentLieGroupoid_tgt :
    G.tangentLieGroupoid.tgt = _root_.tangentMap IG IM G.tgt := by
  dsimp only [tangentLieGroupoid]

@[simp] theorem tangentLieGroupoid_unit :
    G.tangentLieGroupoid.unit = _root_.tangentMap IM IG G.unit := by
  dsimp only [tangentLieGroupoid]

@[simp] theorem tangentLieGroupoid_inv :
    G.tangentLieGroupoid.inv = _root_.tangentMap IG IG G.inv := by
  dsimp only [tangentLieGroupoid]

@[simp, grind =] theorem tangentLieGroupoid_mul {u v : TangentBundle IG G₀}
    (h : _root_.tangentMap IG IM G.src u = _root_.tangentMap IG IM G.tgt v) :
    G.tangentLieGroupoid.mul u v = G.tgMul ⟨(u, v), h⟩ := by
  dsimp only [tangentLieGroupoid]; exact dite_eq_left h

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
private theorem fiberCast_tangent_eq_of_totalSpace_eq
    {x y : M} {g₁ g₂ : G.toCategoryGroupoid.Hom x y} (hg : g₁ = g₂)
    {v₁ : TangentSpace IG g₁.1} {v₂ : TangentSpace IG g₂.1}
    (h : (⟨g₁.1, v₁⟩ : TangentBundle IG G₀) = ⟨g₂.1, v₂⟩) :
    let _ := G.toCategoryGroupoid
    VBGroupoid.fiberCast ℝ (V := fun {x y : M} (k : G.toCategoryGroupoid.Hom x y) ↦
      TangentSpace IG k.1) hg v₁ = v₂ := by
  subst hg; exact TotalSpace.mk_inj.mp h

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
private theorem mem_composable_of_vb
    {x y z : M} {g : G.toCategoryGroupoid.Hom x y} {h : G.toCategoryGroupoid.Hom y z}
    {v : TangentSpace IG g.1} {w : TangentSpace IG h.1}
    (hvw : tangentSpaceCast IM (G.tgt g.1) y (mfderiv IG IM G.tgt g.1 v) =
      tangentSpaceCast IM (G.src h.1) y (mfderiv IG IM G.src h.1 w)) :
    (w, v) ∈ G.composableTangentSubmodule ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩ := by
  rw [G.mem_composableTangentSubmodule_iff]
  have hc := congrArg (tangentSpaceCast IM y (G.src h.1)) hvw.symm
  rwa [tangentSpaceCast_symm_apply h.2.1, tangentSpaceCast_comp_apply g.2.2 h.2.1.symm] at hc

private def tgLinearSrc {x y : M} (g : G.toCategoryGroupoid.Hom x y) :
    TangentSpace IG g.1 →ₗ[ℝ] TangentSpace IM x :=
  (tangentSpaceCast IM (G.src g.1) x).toLinearMap.comp (mfderiv IG IM G.src g.1).toLinearMap

private def tgLinearTgt {x y : M} (g : G.toCategoryGroupoid.Hom x y) :
    TangentSpace IG g.1 →ₗ[ℝ] TangentSpace IM y :=
  (tangentSpaceCast IM (G.tgt g.1) y).toLinearMap.comp (mfderiv IG IM G.tgt g.1).toLinearMap

private theorem tgLinearSrc_tot {x y : M} (g : G.toCategoryGroupoid.Hom x y)
    (v : TangentSpace IG g.1) :
    G.tangentLieGroupoid.src ⟨g.1, v⟩ = ⟨x, G.tgLinearSrc g v⟩ :=
  tangentBundle_ext g.2.1 (tangentSpaceCast_comp_apply g.2.1 g.2.1.symm _).symm

private theorem tgLinearTgt_tot {x y : M} (g : G.toCategoryGroupoid.Hom x y)
    (v : TangentSpace IG g.1) :
    G.tangentLieGroupoid.tgt ⟨g.1, v⟩ = ⟨y, G.tgLinearTgt g v⟩ :=
  tangentBundle_ext g.2.2 (tangentSpaceCast_comp_apply g.2.2 g.2.2.symm _).symm

private def tangentFiberVBGroupoid :
    let _ := G.toCategoryGroupoid
    VBGroupoid ℝ M (TangentSpace IM)
      (fun {x y : M} (g : G.toCategoryGroupoid.Hom x y) ↦ TangentSpace IG g.1) :=
  let _ := G.toCategoryGroupoid
  { src := G.tgLinearSrc, tgt := G.tgLinearTgt
    src_surjective := fun g ↦ (tangentSpaceCast IM (G.src g.1) _).surjective.comp
      (G.isSubmersion_src.surjective_mfderiv (by simp) g.1)
    unit := fun x ↦ (mfderiv IM IG G.unit x).toLinearMap
    inv := fun g ↦ (mfderiv IG IG G.inv g.1).toLinearMap
    comp := fun {_ _ _} {g} {h} v w hvw ↦
      G.mulTangent ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩ ⟨(w, v), G.mem_composable_of_vb hvw⟩
    comp_add := fun {_ _ _} {g} {h} {v₁ v₂} {w₁ w₂} h₁ h₂ ↦ by
      have h₁₂ := (map_add (G.tgLinearTgt g) v₁ v₂).trans
        ((congrArg₂ (· + ·) h₁ h₂).trans (map_add (G.tgLinearSrc h) w₁ w₂).symm)
      have hsub : (⟨(w₁ + w₂, v₁ + v₂), G.mem_composable_of_vb h₁₂⟩ :
          G.composableTangentSubmodule ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩) =
          ⟨(w₁, v₁), G.mem_composable_of_vb h₁⟩ + ⟨(w₂, v₂), G.mem_composable_of_vb h₂⟩ := rfl
      exact (congrArg (G.mulTangent _) hsub).trans (map_add _ _ _)
    comp_smul := fun {_ _ _} {g} {h} {v} {w} r hvw ↦ by
      have hr := (map_smul (G.tgLinearTgt g) r v).trans
        ((congrArg (r • ·) hvw).trans (map_smul (G.tgLinearSrc h) r w).symm)
      have hsub : (⟨(r • w, r • v), G.mem_composable_of_vb hr⟩ :
          G.composableTangentSubmodule ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩) =
          r • ⟨(w, v), G.mem_composable_of_vb hvw⟩ := rfl
      exact (congrArg (G.mulTangent _) hsub).trans (map_smul _ _ _)
    src_unit := fun x e ↦ TotalSpace.mk_inj.mp
      ((G.tgLinearSrc_tot (𝟙 x) _).symm.trans (G.tangentLieGroupoid.src_unit ⟨x, e⟩))
    tgt_unit := fun x e ↦ TotalSpace.mk_inj.mp
      ((G.tgLinearTgt_tot (𝟙 x) _).symm.trans (G.tangentLieGroupoid.tgt_unit ⟨x, e⟩))
    src_comp := fun {_ _ _} {g} {h} {v} {w} hvw ↦ TotalSpace.mk_inj.mp <| by
      have hst : G.tangentLieGroupoid.src ⟨h.1, w⟩ = G.tangentLieGroupoid.tgt ⟨g.1, v⟩ := by
        rw [G.tgLinearSrc_tot, G.tgLinearTgt_tot, hvw]
      have hmul : G.tangentLieGroupoid.mul ⟨h.1, w⟩ ⟨g.1, v⟩ =
          ⟨(g ≫ h).1, G.mulTangent ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩
            ⟨(w, v), G.mem_composable_of_vb hvw⟩⟩ :=
        tangentLieGroupoid_mul G hst
      calc (⟨_, G.tgLinearSrc (g ≫ h) _⟩ : TangentBundle IM M)
          = G.tangentLieGroupoid.src ⟨(g ≫ h).1, _⟩ := (G.tgLinearSrc_tot (g ≫ h) _).symm
        _ = G.tangentLieGroupoid.src (G.tangentLieGroupoid.mul ⟨h.1, w⟩ ⟨g.1, v⟩) := by rw [hmul]
        _ = G.tangentLieGroupoid.src ⟨g.1, v⟩ := G.tangentLieGroupoid.src_mul hst
        _ = ⟨_, G.tgLinearSrc g v⟩ := G.tgLinearSrc_tot g v
    tgt_comp := fun {_ _ _} {g} {h} {v} {w} hvw ↦ TotalSpace.mk_inj.mp <| by
      have hst : G.tangentLieGroupoid.src ⟨h.1, w⟩ = G.tangentLieGroupoid.tgt ⟨g.1, v⟩ := by
        rw [G.tgLinearSrc_tot, G.tgLinearTgt_tot, hvw]
      have hmul : G.tangentLieGroupoid.mul ⟨h.1, w⟩ ⟨g.1, v⟩ =
          ⟨(g ≫ h).1, G.mulTangent ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩
            ⟨(w, v), G.mem_composable_of_vb hvw⟩⟩ :=
        tangentLieGroupoid_mul G hst
      calc (⟨_, G.tgLinearTgt (g ≫ h) _⟩ : TangentBundle IM M)
          = G.tangentLieGroupoid.tgt ⟨(g ≫ h).1, _⟩ := (G.tgLinearTgt_tot (g ≫ h) _).symm
        _ = G.tangentLieGroupoid.tgt (G.tangentLieGroupoid.mul ⟨h.1, w⟩ ⟨g.1, v⟩) := by rw [hmul]
        _ = G.tangentLieGroupoid.tgt ⟨h.1, w⟩ := G.tangentLieGroupoid.tgt_mul hst
        _ = ⟨_, G.tgLinearTgt h w⟩ := G.tgLinearTgt_tot h w
    comp_unit_left := fun {_ _} {g} v ↦
      G.fiberCast_tangent_eq_of_totalSpace_eq (Category.id_comp g) <|
        (tangentLieGroupoid_mul G (by
            rw [← tangentLieGroupoid_src, ← tangentLieGroupoid_tgt, G.tangentLieGroupoid.tgt_unit]
            exact G.tgLinearSrc_tot g v)).symm.trans <|
          G.tangentLieGroupoid.mul_eq_left_of_eq_unit
            (congrArg G.tangentLieGroupoid.unit (G.tgLinearSrc_tot g v).symm)
    comp_unit_right := fun {_ _} {g} v ↦
      G.fiberCast_tangent_eq_of_totalSpace_eq (Category.comp_id g) <|
        (tangentLieGroupoid_mul G (by
            rw [← tangentLieGroupoid_src, ← tangentLieGroupoid_tgt, G.tangentLieGroupoid.src_unit]
            exact (G.tgLinearTgt_tot g v).symm)).symm.trans
          <| G.tangentLieGroupoid.mul_eq_right_of_eq_unit
            (congrArg G.tangentLieGroupoid.unit (G.tgLinearTgt_tot g v).symm)
    comp_assoc := fun {_ _ _ _} {g} {h} {k} {u} {v} {t} huv hvt ↦
      G.fiberCast_tangent_eq_of_totalSpace_eq (Category.assoc g h k) <| by
        have huv' : G.tangentLieGroupoid.src ⟨h.1, v⟩ = G.tangentLieGroupoid.tgt ⟨g.1, u⟩ := by
          rw [G.tgLinearSrc_tot, G.tgLinearTgt_tot, huv]
        have hvt' : G.tangentLieGroupoid.src ⟨k.1, t⟩ = G.tangentLieGroupoid.tgt ⟨h.1, v⟩ := by
          rw [G.tgLinearSrc_tot, G.tgLinearTgt_tot, hvt]
        have hm₁ : G.tangentLieGroupoid.mul ⟨h.1, v⟩ ⟨g.1, u⟩ =
            ⟨(g ≫ h).1, G.mulTangent ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩ ⟨(v, u), _⟩⟩ :=
          tangentLieGroupoid_mul G huv'
        have hm₂ : G.tangentLieGroupoid.mul ⟨k.1, t⟩ ⟨h.1, v⟩ =
            ⟨(h ≫ k).1, G.mulTangent ⟨(k.1, h.1), k.2.1.trans h.2.2.symm⟩ ⟨(t, v), _⟩⟩ :=
          tangentLieGroupoid_mul G hvt'
        have hm₃ : G.tangentLieGroupoid.src ⟨k.1, t⟩ =
            G.tangentLieGroupoid.tgt (G.tangentLieGroupoid.mul ⟨h.1, v⟩ ⟨g.1, u⟩) := by
          rw [G.tangentLieGroupoid.tgt_mul huv']; exact hvt'
        have hm₄ : G.tangentLieGroupoid.src (G.tangentLieGroupoid.mul ⟨k.1, t⟩ ⟨h.1, v⟩) =
            G.tangentLieGroupoid.tgt ⟨g.1, u⟩ := by
          rw [G.tangentLieGroupoid.src_mul hvt']; exact huv'
        calc (⟨((g ≫ h) ≫ k).1, _⟩ : TangentBundle IG G₀)
            = G.tangentLieGroupoid.mul ⟨k.1, t⟩ (G.tangentLieGroupoid.mul ⟨h.1, v⟩ ⟨g.1, u⟩) := by
                rw [hm₁, tangentLieGroupoid_mul G (by rw [← hm₁]; exact hm₃)]; rfl
          _ = G.tangentLieGroupoid.mul (G.tangentLieGroupoid.mul ⟨k.1, t⟩ ⟨h.1, v⟩) ⟨g.1, u⟩ :=
                (G.tangentLieGroupoid.mul_assoc hvt' huv').symm
          _ = ⟨(g ≫ h ≫ k).1, _⟩ := by
                rw [hm₂, tangentLieGroupoid_mul G (by rw [← hm₂]; exact hm₄)]; rfl
    src_inv := fun {_ _} g v ↦ TotalSpace.mk_inj.mp <|
      (G.tgLinearSrc_tot (Groupoid.inv g) _).symm.trans <|
        (G.tangentLieGroupoid.src_inv ⟨g.1, v⟩).trans (G.tgLinearTgt_tot g v)
    tgt_inv := fun {_ _} g v ↦ TotalSpace.mk_inj.mp <|
      (G.tgLinearTgt_tot (Groupoid.inv g) _).symm.trans <|
        (G.tangentLieGroupoid.tgt_inv ⟨g.1, v⟩).trans (G.tgLinearSrc_tot g v)
    comp_inv_right := fun {_ _} {g} v ↦
      G.fiberCast_tangent_eq_of_totalSpace_eq (Groupoid.comp_inv g) <|
        (tangentLieGroupoid_mul G (G.tangentLieGroupoid.src_inv ⟨g.1, v⟩)).symm.trans <|
          (G.tangentLieGroupoid.mul_inv_left ⟨g.1, v⟩).trans
            (congrArg G.tangentLieGroupoid.unit (G.tgLinearSrc_tot g v))
    comp_inv_left := fun {_ _} {g} v ↦
      G.fiberCast_tangent_eq_of_totalSpace_eq (Groupoid.inv_comp g) <|
        (tangentLieGroupoid_mul G (G.tangentLieGroupoid.tgt_inv ⟨g.1, v⟩).symm).symm.trans <|
          (G.tangentLieGroupoid.mul_inv_right ⟨g.1, v⟩).trans
            (congrArg G.tangentLieGroupoid.unit (G.tgLinearTgt_tot g v)) }

/-- Canonical smooth VB-groupoid structure `(TG ⇉ TM; G ⇉ M)` associated with a Lie groupoid
`G`. -/
def tangentVBGroupoid :
    Manifold.SmoothVBGroupoid G (FE := EM) (FV := EG) (TangentSpace IM) (TangentSpace IG) where
  totalGroupoid := G.tangentLieGroupoid; toVBGroupoid := G.tangentFiberVBGroupoid
  totalGroupoid_src := G.tgLinearSrc_tot; totalGroupoid_tgt := G.tgLinearTgt_tot
  totalGroupoid_unit _ _ := rfl; totalGroupoid_inv _ _ := rfl
  totalGroupoid_mul {x y z} g h v w hvw := by
    have hst : G.tangentLieGroupoid.src ⟨h.1, w⟩ = G.tangentLieGroupoid.tgt ⟨g.1, v⟩ := by
      rw [G.tgLinearSrc_tot, G.tgLinearTgt_tot]
      exact congrArg (TotalSpace.mk' EM y) hvw.symm
    exact tangentLieGroupoid_mul G hst

@[simp] theorem tangentVBGroupoid_totalGroupoid :
    G.tangentVBGroupoid.totalGroupoid = G.tangentLieGroupoid := by
  dsimp only [tangentVBGroupoid]

@[simp] theorem tangentVBGroupoid_toVBGroupoid_src {x y : M}
    (g : G.toCategoryGroupoid.Hom x y) (v : TangentSpace IG g.1) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.src g v =
      tangentSpaceCast IM (G.src g.1) x (mfderiv IG IM G.src g.1 v) := by
  dsimp only [tangentVBGroupoid, tangentFiberVBGroupoid, tgLinearSrc]; rfl

@[simp] theorem tangentVBGroupoid_toVBGroupoid_tgt {x y : M}
    (g : G.toCategoryGroupoid.Hom x y) (v : TangentSpace IG g.1) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.tgt g v =
      tangentSpaceCast IM (G.tgt g.1) y (mfderiv IG IM G.tgt g.1 v) := by
  dsimp only [tangentVBGroupoid, tangentFiberVBGroupoid, tgLinearTgt]; rfl

@[simp] theorem tangentVBGroupoid_toVBGroupoid_unit (x : M) (e : TangentSpace IM x) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.unit x e = mfderiv IM IG G.unit x e := by
  dsimp only [tangentVBGroupoid, tangentFiberVBGroupoid]; rfl

@[simp] theorem tangentVBGroupoid_toVBGroupoid_inv {x y : M}
    (g : G.toCategoryGroupoid.Hom x y) (v : TangentSpace IG g.1) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.inv g v = mfderiv IG IG G.inv g.1 v := by
  dsimp only [tangentVBGroupoid, tangentFiberVBGroupoid]; rfl

@[simp] theorem tangentVBGroupoid_toVBGroupoid_comp {x y z : M}
    {g : G.toCategoryGroupoid.Hom x y} {h : G.toCategoryGroupoid.Hom y z}
    (v : TangentSpace IG g.1) (w : TangentSpace IG h.1)
    (hvw : let _ := G.toCategoryGroupoid
      G.tangentVBGroupoid.toVBGroupoid.tgt g v = G.tangentVBGroupoid.toVBGroupoid.src h w) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.comp v w hvw =
      G.mulTangent ⟨(h.1, g.1), h.2.1.trans g.2.2.symm⟩
        ⟨(w, v), by
          rw [G.mem_composableTangentSubmodule_iff]
          have hvw' : tangentSpaceCast IM (G.tgt g.1) y (mfderiv IG IM G.tgt g.1 v) =
              tangentSpaceCast IM (G.src h.1) y (mfderiv IG IM G.src h.1 w) := by
            simpa only [tangentVBGroupoid_toVBGroupoid_tgt,
              tangentVBGroupoid_toVBGroupoid_src] using hvw
          have hsymm : ∀ {a b : M}, a = b → ∀ (u : TangentSpace IM a),
              tangentSpaceCast IM b a (tangentSpaceCast IM a b u) = u := by rintro a _ rfl u; rfl
          have hcomp : ∀ {a b c : M}, a = b → b = c → ∀ (u : TangentSpace IM a),
              tangentSpaceCast IM b c (tangentSpaceCast IM a b u) =
                tangentSpaceCast IM a c u := by rintro a _ _ rfl rfl u; rfl
          have hc := congrArg (tangentSpaceCast IM y (G.src h.1)) hvw'.symm
          rwa [hsymm h.2.1, hcomp g.2.2 h.2.1.symm] at hc⟩ := by
  dsimp only [tangentVBGroupoid, tangentFiberVBGroupoid]

/-- The core of `G.tangentVBGroupoid` at `x : M` equals `ker(mfderiv G.src (G.unit x))`. -/
@[simp] theorem tangentVBGroupoid_core_eq (x : M) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.core x =
      LinearMap.ker (mfderiv IG IM G.src (G.unit x)).toLinearMap := by
  let _ := G.toCategoryGroupoid
  ext v; rw [VBGroupoid.mem_core_iff, LinearMap.mem_ker]
  dsimp [tangentVBGroupoid, tangentFiberVBGroupoid, tgLinearSrc]
  exact (tangentSpaceCast IM (G.src (G.unit x)) x).map_eq_zero_iff

/-- Canonical linear equivalence identifying the core of `TG ⇉ TM` at `x : M` with
`ker(mfderiv G.src (G.unit x))`. -/
def tangentCoreEquiv (x : M) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.core x ≃ₗ[ℝ]
      LinearMap.ker (mfderiv IG IM G.src (G.unit x)).toLinearMap :=
  LinearEquiv.ofEq _ _ (G.tangentVBGroupoid_core_eq x)

@[simp] theorem tangentCoreEquiv_coe (x : M)
    (c : let _ := G.toCategoryGroupoid; G.tangentVBGroupoid.toVBGroupoid.core x) :
    (G.tangentCoreEquiv x c : TangentSpace IG (G.unit x)) = c.1 := by
  dsimp only [tangentCoreEquiv]; rfl

@[simp] theorem tangentCoreEquiv_symm_coe (x : M)
    (c : LinearMap.ker (mfderiv IG IM G.src (G.unit x)).toLinearMap) :
    ((G.tangentCoreEquiv x).symm c : TangentSpace IG (G.unit x)) = c.1 := by
  dsimp only [tangentCoreEquiv]; rfl

/-- The core-anchor of `TG ⇉ TM` at `x : M` is the restriction of `mfderiv G.tgt (G.unit x)`. -/
theorem tangentVBGroupoid_coreAnchor_apply (x : M)
    (c : let _ := G.toCategoryGroupoid; G.tangentVBGroupoid.toVBGroupoid.core x) :
    let _ := G.toCategoryGroupoid
    G.tangentVBGroupoid.toVBGroupoid.coreAnchor x c =
      tangentSpaceCast IM (G.tgt (G.unit x)) x (mfderiv IG IM G.tgt (G.unit x) c.1) := by
  let _ := G.toCategoryGroupoid
  rw [VBGroupoid.coreAnchor_apply]
  dsimp [tangentVBGroupoid, tangentFiberVBGroupoid, tgLinearTgt]; rfl

/-- Right-invariant vector field `a^R` on `G₀` extending a section `a` of `ker(ds|_{u(M)})` along
`G.unit` via tangent multiplication with the zero section. -/
def rightInvariantVectorField (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) : TangentSpace IG g :=
  (G.rightTransEquiv g ⟨a (G.tgt g), ha_ker (G.tgt g)⟩).1

theorem rightInvariantVectorField_def (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) :
    G.rightInvariantVectorField a ha_ker g =
      tangentSpaceCast IG (G.mul (G.unit (G.tgt g)) g) g
        (G.mulTangent ⟨(G.unit (G.tgt g), g), G.src_unit (G.tgt g)⟩
          ⟨(a (G.tgt g), 0), G.ker_src_zero_mem_composableTangent
            ⟨(G.unit (G.tgt g), g), G.src_unit (G.tgt g)⟩ ⟨a (G.tgt g), ha_ker (G.tgt g)⟩⟩) :=
  G.rightTransEquiv_coe g ⟨a (G.tgt g), ha_ker (G.tgt g)⟩

/-- Any `G.src`-vertical tangent vector `⟨g, v⟩` is composable in `TG ⇉ TM` with `⟨h, 0⟩` whenever
`G.src g = G.tgt h`. -/
theorem tangentLieGroupoid_composable_zero {g h : G₀} {v : TangentSpace IG g}
    (hgh : G.src g = G.tgt h) (hv : mfderiv IG IM G.src g v = 0) :
    G.tangentLieGroupoid.src ⟨g, v⟩ = G.tangentLieGroupoid.tgt ⟨h, 0⟩ := by
  change (⟨G.src g, mfderiv IG IM G.src g v⟩ : TangentBundle IM M) =
    ⟨G.tgt h, mfderiv IG IM G.tgt h 0⟩
  rw [hv, map_zero]; exact tangentBundle_ext hgh (map_zero _).symm

/-- Total-space expression of `G.rightInvariantVectorField` as multiplication in `TG ⇉ TM` with the
zero section `g ↦ ⟨g, 0⟩`. -/
theorem totalSpace_rightInvariantVectorField (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) :
    (⟨g, G.rightInvariantVectorField a ha_ker g⟩ : TangentBundle IG G₀) =
      G.tangentLieGroupoid.mul ⟨G.unit (G.tgt g), a (G.tgt g)⟩ ⟨g, 0⟩ := by
  rw [tangentLieGroupoid_mul G
    (G.tangentLieGroupoid_composable_zero (G.src_unit (G.tgt g)) (ha_ker (G.tgt g)))]
  refine tangentBundle_ext (G.mul_unit_left g).symm ?_; rw [G.rightInvariantVectorField_def]

/-- Smoothness of `G.rightInvariantVectorField a ha_ker` whenever `x ↦ ⟨G.unit x, a x⟩` is smooth
into `TangentBundle IG G₀`. -/
theorem contMDiff_rightInvariantVectorField (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0)
    (ha_smooth : ContMDiff IM IG.tangent ∞
      (fun x ↦ (⟨G.unit x, a x⟩ : TangentBundle IG G₀))) :
    ContMDiff IG IG.tangent ∞ (T% (G.rightInvariantVectorField a ha_ker)) := by
  have hfun : (T% (G.rightInvariantVectorField a ha_ker)) = fun g ↦
      G.tangentLieGroupoid.mul ⟨G.unit (G.tgt g), a (G.tgt g)⟩ ⟨g, 0⟩ :=
    funext (G.totalSpace_rightInvariantVectorField a ha_ker)
  rw [hfun]
  exact G.tangentLieGroupoid.contMDiff_mul_mk (ha_smooth.comp G.contMDiff_tgt)
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IG))
    fun g ↦ G.tangentLieGroupoid_composable_zero (G.src_unit (G.tgt g)) (ha_ker (G.tgt g))

/-- Every right-invariant vector field is vertical for `G.src`: `ds_g(a^R(g)) = 0`. -/
@[simp, grind =] theorem mfderiv_src_rightInvariantVectorField
    (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) :
    mfderiv IG IM G.src g (G.rightInvariantVectorField a ha_ker g) = 0 :=
  (G.rightTransEquiv g ⟨a (G.tgt g), ha_ker (G.tgt g)⟩).2

/-- Every right-invariant vector field is `G.tgt`-related to `x ↦ dt_{u(x)}(a(x))`. -/
@[simp, grind =] theorem mfderiv_tgt_rightInvariantVectorField
    (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) :
    mfderiv IG IM G.tgt g (G.rightInvariantVectorField a ha_ker g) =
      tangentSpaceCast IM (G.tgt (G.unit (G.tgt g))) (G.tgt g)
        (mfderiv IG IM G.tgt (G.unit (G.tgt g)) (a (G.tgt g))) := by
  have htot := congrArg G.tangentLieGroupoid.tgt (G.totalSpace_rightInvariantVectorField a ha_ker g)
  rw [G.tangentLieGroupoid.tgt_mul
    (G.tangentLieGroupoid_composable_zero (G.src_unit (G.tgt g)) (ha_ker (G.tgt g)))] at htot
  exact TotalSpace.mk_inj.mp (htot.trans (tangentBundle_ext (G.tgt_unit (G.tgt g)) rfl))

/-- Evaluating `a^R` along `G.unit` recovers `a`. -/
@[simp, grind =] theorem rightInvariantVectorField_unit
    (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (x : M) :
    G.rightInvariantVectorField a ha_ker (G.unit x) = a x := by
  refine TotalSpace.mk_inj.mp
    ((G.totalSpace_rightInvariantVectorField a ha_ker (G.unit x)).trans ?_)
  have h₁ : (⟨G.unit (G.tgt (G.unit x)), a (G.tgt (G.unit x))⟩ : TangentBundle IG G₀) =
      ⟨G.unit x, a x⟩ :=
    congrArg (fun y ↦ (⟨G.unit y, a y⟩ : TangentBundle IG G₀)) (G.tgt_unit x)
  have h₂ : (⟨G.unit x, (0 : TangentSpace IG (G.unit x))⟩ : TangentBundle IG G₀) =
      G.tangentLieGroupoid.unit (G.tangentLieGroupoid.src ⟨G.unit x, a x⟩) := by
    change (⟨G.unit x, 0⟩ : TangentBundle IG G₀) =
      ⟨G.unit (G.src (G.unit x)),
        mfderiv IM IG G.unit (G.src (G.unit x)) (mfderiv IG IM G.src (G.unit x) (a x))⟩
    rw [ha_ker x, map_zero]
    exact congrArg (fun y ↦ (⟨G.unit y, 0⟩ : TangentBundle IG G₀)) (G.src_unit x).symm
  rw [h₁, h₂]; exact G.tangentLieGroupoid.mul_unit_right ⟨G.unit x, a x⟩

/-- Right-invariance of `a^R` under groupoid multiplication:
`d(mul)_p (a^R(p.pair.1), 0) = a^R(mul p.pair.1 p.pair.2)` for every composable pair `p`. -/
@[simp] theorem mulTangent_rightInvariantVectorField_zero
    (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (p : G.ComposablePairs) :
    G.mulTangent p ⟨(G.rightInvariantVectorField a ha_ker p.pair.1, 0),
      G.ker_src_zero_mem_composableTangent p
        ⟨G.rightInvariantVectorField a ha_ker p.pair.1,
          G.mfderiv_src_rightInvariantVectorField a ha_ker p.pair.1⟩⟩ =
      G.rightInvariantVectorField a ha_ker (G.mul p.pair.1 p.pair.2) := by
  have hL : G.tangentLieGroupoid.src ⟨p.pair.1, G.rightInvariantVectorField a ha_ker p.pair.1⟩ =
      G.tangentLieGroupoid.tgt ⟨p.pair.2, 0⟩ :=
    G.tangentLieGroupoid_composable_zero p.composable
      (G.mfderiv_src_rightInvariantVectorField a ha_ker p.pair.1)
  have hM : G.tangentLieGroupoid.src ⟨G.unit (G.tgt p.pair.1), a (G.tgt p.pair.1)⟩ =
      G.tangentLieGroupoid.tgt ⟨p.pair.1, 0⟩ :=
    G.tangentLieGroupoid_composable_zero (G.src_unit (G.tgt p.pair.1)) (ha_ker (G.tgt p.pair.1))
  have hzM : G.tangentLieGroupoid.src ⟨p.pair.1, 0⟩ = G.tangentLieGroupoid.tgt ⟨p.pair.2, 0⟩ :=
    G.tangentLieGroupoid_composable_zero p.composable (map_zero _)
  have htot : G.tangentLieGroupoid.mul
      ⟨p.pair.1, G.rightInvariantVectorField a ha_ker p.pair.1⟩ ⟨p.pair.2, 0⟩ =
      ⟨G.mul p.pair.1 p.pair.2,
        G.rightInvariantVectorField a ha_ker (G.mul p.pair.1 p.pair.2)⟩ := by
    rw [G.totalSpace_rightInvariantVectorField a ha_ker p.pair.1,
      G.tangentLieGroupoid.mul_assoc hM hzM,
      G.totalSpace_rightInvariantVectorField a ha_ker (G.mul p.pair.1 p.pair.2)]
    congr 1
    · exact congrArg (fun y ↦ (⟨G.unit y, a y⟩ : TangentBundle IG G₀)) (G.tgt_mul p.composable).symm
    · rw [tangentLieGroupoid_mul G hzM]; exact TotalSpace.mk_inj.mpr (map_zero (G.mulTangent p))
  rw [tangentLieGroupoid_mul G hL] at htot; exact TotalSpace.mk_inj.mp htot

@[simp] theorem rightInvariantVectorField_zero (g : G₀) :
    G.rightInvariantVectorField (fun _ ↦ 0) (fun _ ↦ map_zero _) g = 0 :=
  congrArg Subtype.val (map_zero (G.rightTransEquiv g))

theorem rightInvariantVectorField_add (a b : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0)
    (hb_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (b x) = 0) (g : G₀) :
    G.rightInvariantVectorField (fun x ↦ a x + b x)
      (fun x ↦ by rw [map_add, ha_ker x, hb_ker x, add_zero]) g =
      G.rightInvariantVectorField a ha_ker g + G.rightInvariantVectorField b hb_ker g :=
  congrArg Subtype.val ((G.rightTransEquiv g).map_add
    ⟨a (G.tgt g), ha_ker (G.tgt g)⟩ ⟨b (G.tgt g), hb_ker (G.tgt g)⟩)

theorem rightInvariantVectorField_smul (r : ℝ) (a : ∀ x : M, TangentSpace IG (G.unit x))
    (ha_ker : ∀ x : M, mfderiv IG IM G.src (G.unit x) (a x) = 0) (g : G₀) :
    G.rightInvariantVectorField (fun x ↦ r • a x)
      (fun x ↦ by rw [map_smul, ha_ker x, smul_zero]) g =
      r • G.rightInvariantVectorField a ha_ker g :=
  congrArg Subtype.val ((G.rightTransEquiv g).map_smul r ⟨a (G.tgt g), ha_ker (G.tgt g)⟩)

end TangentVBGroupoid

end LieGroupoid

end
