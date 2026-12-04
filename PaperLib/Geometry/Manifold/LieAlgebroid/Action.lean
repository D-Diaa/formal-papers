/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Normed
public import TauCeti.Geometry.Manifold.LieAlgebroid.Basic
public import TauCeti.Geometry.Manifold.VectorField.InfinitesimalAction

import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Action Lie Algebroids of Smooth Infinitesimal Actions

This module constructs the action Lie algebroid `𝔤 ⋉_α M` on the trivial bundle `M × 𝔤 → M`
attached to a smooth infinitesimal action `α : TauCeti.InfinitesimalAction 𝔤 I M` of a
finite-dimensional real normed Lie algebra `𝔤` on a finite-dimensional smooth manifold `M`,
proves that constant sections form a Lie subalgebra via `constSectionLieHom`, and gives the
explicit anchor formula for translation actions.

## Main declarations

* `PaperLib.InfinitesimalAction.constSection` and
  `PaperLib.InfinitesimalAction.constSection_apply`: constant smooth sections of `M × 𝔤 → M`.
* `PaperLib.InfinitesimalAction.actionLieAlgebroid`,
  `PaperLib.InfinitesimalAction.actionLieAlgebroid_anchor_apply`,
  `PaperLib.InfinitesimalAction.actionLieAlgebroid_bracket_apply`,
  `PaperLib.InfinitesimalAction.actionLieAlgebroid_bracket_constSection`,
  `PaperLib.InfinitesimalAction.constSectionLieHom`, and
  `PaperLib.InfinitesimalAction.sectionsEquiv_constSectionLieHom`: the action Lie algebroid
  `𝔤 ⋉_α M` and its constant-section Lie algebra homomorphism.
* `PaperLib.InfinitesimalAction.actionLieAlgebroid_translation_anchor_apply` and
  `PaperLib.InfinitesimalAction.actionLieAlgebroid_translation_anchor_ne_zero`: anchor formulas
  for translation infinitesimal actions.

## References

* P. J. Higgins and K. C. H. Mackenzie, *Algebraic constructions in the category of Lie
  algebroids*, J. Algebra 129 (1990), 194–230.
* Z.-J. Liu, A. Weinstein, and P. Xu, *Manin triples for Lie bialgebroids*, J. Differential
  Geom. 45 (1997), 547–574.
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, Cambridge University
  Press (2005).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge University
  Press (2003).
-/

public section

noncomputable section

open Bundle Manifold VectorField
open TauCeti (LieAlgebroid)
open scoped ContDiff

namespace PaperLib

private theorem contMDiff_trivialSection_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : N → F} :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun x ↦ TotalSpace.mk' F (E := Bundle.Trivial N F) x (s x)) ↔
      ContMDiff I 𝓘(ℝ, F) ∞ s :=
  forall_congr' fun _ ↦ by
    simp only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply]

namespace InfinitesimalAction

/-! ### Action Lie algebroid of a smooth infinitesimal action -/

section ActionLieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔤 : Type*} [NormedLieRing 𝔤] [NormedLieAlgebra ℝ 𝔤]

variable (I M) in
/-- The constant smooth section `x ↦ ξ` of the trivial bundle `M × 𝔤 → M`. -/
def constSection (ξ : 𝔤) : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ :=
  ⟨fun _ ↦ ξ, contMDiff_trivialSection_iff.2 contMDiff_const⟩

/-- Evaluating `constSection I M ξ` at any point `x : M` returns `ξ`. -/
@[simp] theorem constSection_apply (ξ : 𝔤) (x : M) :
    (constSection I M ξ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) x = ξ := (rfl)

section ActionAnchorAndBracket

variable [IsManifold I ∞ M] [FiniteDimensional ℝ 𝔤]

private def negEvalCLM (α : TauCeti.InfinitesimalAction 𝔤 I M) (x : M) :
    𝔤 →L[ℝ] TangentSpace I x :=
  ({ toFun ξ := -α ξ x
     map_add' _ _ := by simp only [map_add, Pi.add_apply, neg_add]
     map_smul' _ _ := by simp } : 𝔤 →ₗ[ℝ] TangentSpace I x).toContinuousLinearMap

private def actionAnchor (α : TauCeti.InfinitesimalAction 𝔤 I M) :
    Cₛ^∞⟮I; 𝔤 →L[ℝ] E, fun x ↦ Bundle.Trivial M 𝔤 x →L[ℝ] TangentSpace I x⟯ :=
  ⟨negEvalCLM α, by
    let b := Module.finBasis ℝ 𝔤
    have hsnd : ContMDiff (I.prod 𝓘(ℝ, 𝔤)) 𝓘(ℝ, 𝔤) ∞
        (fun p : TotalSpace 𝔤 (Bundle.Trivial M 𝔤) ↦ (p.2 : 𝔤)) := fun p ↦ by
      simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
        (Bundle.contMDiffAt_totalSpace_iff.1
          (contMDiffAt_id (I := I.prod 𝓘(ℝ, 𝔤)) (x := p))).2
    have hsum : (fun x : M ↦ TotalSpace.mk' (𝔤 →L[ℝ] E)
        (E := fun y ↦ Bundle.Trivial M 𝔤 y →L[ℝ] TangentSpace I y) x (negEvalCLM α x)) =
        fun x ↦ TotalSpace.mk' (𝔤 →L[ℝ] E)
          (E := fun y ↦ Bundle.Trivial M 𝔤 y →L[ℝ] TangentSpace I y) x
            (∑ i, (b.coord i).toContinuousLinearMap.smulRight (-α (b i) x)) := by
      funext x; congr 1; ext ξ
      simp only [negEvalCLM, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.coord_apply, smul_neg,
        Finset.sum_neg_distrib]
      conv_lhs => rw [← b.sum_repr ξ]
      rw [map_sum, Finset.sum_apply]; simp only [map_smul, Pi.smul_apply]
    rw [hsum]; refine ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ ?_
    rw [TauCeti.contMDiff_hom_bundle_iff]
    exact ((b.coord i).toContinuousLinearMap.contMDiff.comp hsnd).smul_totalSpace
      ((α.contMDiff (b i)).neg_section.comp (Bundle.contMDiff_proj (Bundle.Trivial M 𝔤)))⟩

private def actionBracketSection (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ :=
  ⟨fun x ↦ ⁅(ξ x : 𝔤), (η x : 𝔤)⁆ + mvfderiv I (fun y ↦ (η y : 𝔤)) x (-α (ξ x) x) -
      mvfderiv I (fun y ↦ (ξ y : 𝔤)) x (-α (η x) x), by
    let B : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := NormedLieAlgebra.lieBracketCLM ℝ 𝔤
    have hlie' := (B.contDiff.contMDiff.comp (contMDiff_trivialSection_iff.1 ξ.contMDiff)).clm_apply
      (contMDiff_trivialSection_iff.1 η.contMDiff)
    have hlie : ContMDiff I 𝓘(ℝ, 𝔤) ∞ (fun x ↦ ⁅(ξ x : 𝔤), (η x : 𝔤)⁆) := by
      simpa only [Function.comp_apply, B, NormedLieAlgebra.lieBracketCLM_apply] using hlie'
    have hd (ζ₁ ζ₂ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
        ContMDiff I 𝓘(ℝ, 𝔤) ∞ (fun x ↦ mvfderiv I (fun y ↦ (ζ₁ y : 𝔤)) x (-α (ζ₂ x) x)) :=
      contMDiffOn_univ.1 <|
        (contMDiff_trivialSection_iff.1 ζ₁.contMDiff).contMDiffOn.contMDiffOn_mvfderiv_apply
          isOpen_univ ((actionAnchor α).contMDiff.clm_bundle_apply ζ₂.contMDiff).contMDiffOn
          (by simp)
    exact contMDiff_trivialSection_iff.2 ((hlie.add (hd η ξ)).sub (hd ξ η))⟩

private theorem actionBracketSection_swap (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
    actionBracketSection α ξ η = -actionBracketSection α η ξ :=
  ContMDiffSection.ext fun x ↦ by
    dsimp only [actionBracketSection, ContMDiffSection.coeFn_mk, ContMDiffSection.coe_neg,
      Pi.neg_apply]
    rw [← lie_skew (ξ x : 𝔤) (η x : 𝔤)]; abel_nf

private def actionBracketLinear (α : TauCeti.InfinitesimalAction 𝔤 I M) :
    Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ →ₗ[ℝ] Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ :=
  have hadd (ξ₁ ξ₂ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
      actionBracketSection α (ξ₁ + ξ₂) η =
        actionBracketSection α ξ₁ η + actionBracketSection α ξ₂ η :=
    ContMDiffSection.ext fun x ↦ by
      have h1 := ((contMDiff_trivialSection_iff.1 ξ₁.contMDiff) x).mdifferentiableAt (by simp)
      have h2 := ((contMDiff_trivialSection_iff.1 ξ₂.contMDiff) x).mdifferentiableAt (by simp)
      dsimp only [actionBracketSection, ContMDiffSection.coeFn_mk, ContMDiffSection.coe_add,
        Pi.add_apply]
      rw [add_lie, map_add, Pi.add_apply, neg_add, map_add,
        show (fun y ↦ (ξ₁ y : 𝔤) + (ξ₂ y : 𝔤)) = (fun y ↦ (ξ₁ y : 𝔤)) + fun y ↦ (ξ₂ y : 𝔤) from
          rfl, mvfderiv_add h1 h2, _root_.add_apply]
      abel_nf
  have hsmul (c : ℝ) (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
      actionBracketSection α (c • ξ) η = c • actionBracketSection α ξ η :=
    ContMDiffSection.ext fun x ↦ by
      dsimp only [actionBracketSection, ContMDiffSection.coeFn_mk, ContMDiffSection.coe_smul,
        Pi.smul_apply]
      rw [smul_lie, map_smul, Pi.smul_apply, ← smul_neg, map_smul,
        show (fun y ↦ c • (ξ y : 𝔤)) = c • fun y ↦ (ξ y : 𝔤) from rfl,
        TauCeti.mvfderiv_const_smul_field, _root_.smul_apply, smul_sub, smul_add]
  LinearMap.mk₂ ℝ (actionBracketSection α) hadd hsmul
    (fun ξ η₁ η₂ ↦ by
      rw [actionBracketSection_swap, hadd, neg_add, ← actionBracketSection_swap,
        ← actionBracketSection_swap])
    (fun c ξ η ↦ by
      rw [actionBracketSection_swap, hsmul, ← smul_neg, ← actionBracketSection_swap])

private def actionAnchorField (α : TauCeti.InfinitesimalAction 𝔤 I M) :
    Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
    where
  toFun ζ := ⟨fun y ↦ actionAnchor α y (ζ y),
    (actionAnchor α).contMDiff.clm_bundle_apply ζ.contMDiff⟩
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

private def actionAnchorDeriv (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (a : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ mvfderiv I f x (actionAnchor α x (a x)),
    contMDiffOn_univ.1 <| f.contMDiff.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
      (actionAnchorField α a).contMDiff.contMDiffOn (by simp)⟩

private theorem actionBracketLinear_smul_right (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (f : C^∞⟮I, M; ℝ⟯) :
    actionBracketLinear α ξ (f • η) =
      f • actionBracketLinear α ξ η + actionAnchorDeriv α ξ f • η :=
  ContMDiffSection.ext fun x ↦ by
    have hf := (f.contMDiff x).mdifferentiableAt (by simp)
    have hη := ((contMDiff_trivialSection_iff.1 η.contMDiff) x).mdifferentiableAt (by simp)
    have hfη : (fun y ↦ ((f • η) y : 𝔤)) = (f : M → ℝ) • fun y ↦ (η y : 𝔤) :=
      funext fun y ↦ ContMDiffSection.smul_apply f η y
    have hder : actionAnchorDeriv α ξ f x = mvfderiv I f x (-α (ξ x) x) := rfl
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply, hder]
    dsimp only [actionBracketLinear, LinearMap.mk₂_apply, actionBracketSection,
      ContMDiffSection.coeFn_mk]
    rw [hfη, ContMDiffSection.smul_apply, lie_smul, mvfderiv_smul hf hη, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, Pi.smul_apply, ← smul_neg,
      map_smul, smul_sub, smul_add]; abel_nf

private theorem actionBracket_constSection (α : TauCeti.InfinitesimalAction 𝔤 I M) (ξ η : 𝔤) :
    actionBracketLinear α (constSection I M ξ) (constSection I M η) = constSection I M ⁅ξ, η⁆ :=
  ContMDiffSection.ext fun x ↦ by
    change ⁅ξ, η⁆ + mvfderiv I (fun _ : M ↦ η) x (-α ξ x) -
      mvfderiv I (fun _ : M ↦ ξ) x (-α η x) = ⁅ξ, η⁆
    simp [mvfderiv_const]

private def coordSmoothMap (ξ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯)
    (i : Fin (Module.finrank ℝ 𝔤)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (Module.finBasis ℝ 𝔤).coord i (ξ x),
    ((Module.finBasis ℝ 𝔤).coord i).toContinuousLinearMap.contMDiff.comp
      (contMDiff_trivialSection_iff.1 ξ.contMDiff)⟩

omit [IsManifold I ∞ M] in
private theorem actionSection_eq_sum_finBasis (ξ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
    ξ = ∑ i, coordSmoothMap ξ i • constSection I M (Module.finBasis ℝ 𝔤 i) :=
  ContMDiffSection.ext fun x ↦ by
    rw [← ContMDiffSection.evalLinearMap_apply (I := I) (F := 𝔤) (n := ∞)
      (V := Bundle.Trivial M 𝔤) x (∑ i, _), map_sum]
    refine Eq.trans ((Module.finBasis ℝ 𝔤).sum_repr (ξ x)).symm
      (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [ContMDiffSection.evalLinearMap_apply, ContMDiffSection.smul_apply]; rfl

end ActionAnchorAndBracket

section FiniteDim

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ 𝔤]

private theorem actionAnchorField_bracket (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
    actionAnchorField α (actionBracketLinear α ξ η) =
      (LieAlgebroid.tangent I M).bracket (actionAnchorField α ξ) (actionAnchorField α η) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let ρ := actionAnchorField α
  let br := actionBracketLinear α
  let T := LieAlgebroid.tangent I M
  have hconst (u v : 𝔤) :
      ρ (br (constSection I M u) (constSection I M v)) =
        T.bracket (ρ (constSection I M u)) (ρ (constSection I M v)) := by
    rw [show br (constSection I M u) (constSection I M v) = constSection I M ⁅u, v⁆ from
      actionBracket_constSection α u v]
    ext y; rw [LieAlgebroid.tangent_bracket_apply]
    have h1 : (⇑(ρ (constSection I M u)) : ∀ z, TangentSpace I z) = -α u := rfl
    have h2 : (⇑(ρ (constSection I M v)) : ∀ z, TangentSpace I z) = -α v := rfl
    rw [h1, h2, mlieBracket_neg_left, mlieBracket_neg_right, neg_neg]
    change -α ⁅u, v⁆ y = mlieBracket I (α u) (α v) y; rw [α.map_lie, Pi.neg_apply, neg_neg]
  have hsmul_r (ζ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (v : 𝔤) (g : C^∞⟮I, M; ℝ⟯)
      (hζ : ρ (br ζ (constSection I M v)) = T.bracket (ρ ζ) (ρ (constSection I M v))) :
      ρ (br ζ (g • constSection I M v)) = T.bracket (ρ ζ) (ρ (g • constSection I M v)) := by
    have hd : actionAnchorDeriv α ζ g = T.anchorDeriv (ρ ζ) g := by
      ext y; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply]; rfl
    rw [show br ζ (g • constSection I M v) = g • br ζ (constSection I M v) +
        actionAnchorDeriv α ζ g • constSection I M v from
      actionBracketLinear_smul_right α ζ (constSection I M v) g,
      hd, map_add, map_smul, map_smul, map_smul, T.bracket_smul_right, hζ]
  have hsmul_l (u v : 𝔤) (f g : C^∞⟮I, M; ℝ⟯) :
      ρ (br (f • constSection I M u) (g • constSection I M v)) =
        T.bracket (ρ (f • constSection I M u)) (ρ (g • constSection I M v)) := by
    refine hsmul_r (f • constSection I M u) v g ?_
    rw [show br (f • constSection I M u) (constSection I M v) =
          -br (constSection I M v) (f • constSection I M u) from
        actionBracketSection_swap α _ _, map_neg,
      hsmul_r (constSection I M v) u f (hconst v u), T.bracket_swap, neg_neg]
  change ρ (br ξ η) = T.bracket (ρ ξ) (ρ η)
  rw [actionSection_eq_sum_finBasis ξ, actionSection_eq_sum_finBasis η]
  simp only [map_sum, LinearMap.sum_apply, hsmul_l]

private def actionJacobiator (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (a b c : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯ :=
  actionBracketLinear α a (actionBracketLinear α b c) -
    (actionBracketLinear α (actionBracketLinear α a b) c +
      actionBracketLinear α b (actionBracketLinear α a c))

private theorem actionJacobiator_eq_zero (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η ζ : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : actionJacobiator α ξ η ζ = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let J := actionJacobiator α
  let br := actionBracketLinear α
  have hswap (a b : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : br a b = -br b a :=
    actionBracketSection_swap α a b
  have had_br (a b : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (f : C^∞⟮I, M; ℝ⟯) :
      actionAnchorDeriv α (br a b) f =
        actionAnchorDeriv α a (actionAnchorDeriv α b f) -
          actionAnchorDeriv α b (actionAnchorDeriv α a f) := by
    ext x
    have hab := congr($(actionAnchorField_bracket α a b) x)
    rw [LieAlgebroid.tangent_bracket_apply] at hab
    change mvfderiv I f x (actionAnchorField α (br a b) x) =
      mvfderiv I (actionAnchorDeriv α b f) x (actionAnchor α x (a x)) -
        mvfderiv I (actionAnchorDeriv α a f) x (actionAnchor α x (b x))
    rw [hab]
    exact _root_.mvfderiv_mlieBracket f.contMDiff.contMDiffAt (by simp)
      ((actionAnchorField α a).contMDiff.mdifferentiableAt (by simp))
      ((actionAnchorField α b).contMDiff.mdifferentiableAt (by simp))
  have hsmul3 (a b c : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (f : C^∞⟮I, M; ℝ⟯) :
      J a b (f • c) = f • J a b c := by
    have hR (u v : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (g : C^∞⟮I, M; ℝ⟯) :
        br u (g • v) = g • br u v + actionAnchorDeriv α u g • v :=
      actionBracketLinear_smul_right α u v g
    dsimp only [J, actionJacobiator]
    rw [hR b c f, map_add, hR a (br b c) f, hR a c (actionAnchorDeriv α b f), hR (br a b) c f,
      had_br a b f, hR a c f, map_add, hR b (br a c) f, hR b c (actionAnchorDeriv α a f),
      sub_smul, smul_sub, smul_add]; dsimp only [br]; abel_nf
  have hswap12 (a b c : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : J a b c = -J b a c := by
    dsimp only [J, actionJacobiator]
    rw [hswap b a, map_neg, LinearMap.neg_apply]; dsimp only [br]; abel_nf
  have hswap23 (a b c : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) : J a b c = -J a c b := by
    dsimp only [J, actionJacobiator]
    rw [hswap c b, map_neg, hswap (br a b) c, hswap (br a c) b]; dsimp only [br]; abel_nf
  have hadd1 (a₁ a₂ b c : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) :
      J (a₁ + a₂) b c = J a₁ b c + J a₂ b c := by
    dsimp only [J, actionJacobiator]; simp only [map_add, LinearMap.add_apply]; abel_nf
  have hadd2 (a b₁ b₂ c) : J a (b₁ + b₂) c = J a b₁ c + J a b₂ c := by
    rw [hswap12, hadd1, neg_add, ← hswap12 a, ← hswap12 a]
  have hconst (u v w : 𝔤) : J (constSection I M u) (constSection I M v) (constSection I M w) = 0 :=
    ContMDiffSection.ext fun x ↦ by
      have hc (p q : 𝔤) :
          br (constSection I M p) (constSection I M q) = constSection I M ⁅p, q⁆ :=
        actionBracket_constSection α p q
      dsimp only [J, actionJacobiator]; repeat rw [hc]
      change ⁅u, ⁅v, w⁆⁆ - (⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆) = 0; rw [leibniz_lie u v w, sub_self]
  change J ξ η ζ = 0
  rw [actionSection_eq_sum_finBasis ξ, actionSection_eq_sum_finBasis η,
    actionSection_eq_sum_finBasis ζ]
  refine Finset.sum_induction _ (fun s ↦ J s _ _ = 0)
    (fun _ _ h1 h2 ↦ by rw [hadd1, h1, h2, add_zero]) (by simp [J, actionJacobiator]) fun i _ ↦ ?_
  refine Finset.sum_induction _ (fun s ↦ J _ s _ = 0)
    (fun _ _ h1 h2 ↦ by rw [hadd2, h1, h2, add_zero]) (by simp [J, actionJacobiator]) fun j _ ↦ ?_
  refine Finset.sum_induction _ (fun s ↦ J _ _ s = 0)
    (fun _ _ h1 h2 ↦ by rw [hswap23, hadd2, neg_add, ← hswap23, ← hswap23, h1, h2, add_zero])
    (by simp [J, actionJacobiator]) fun k _ ↦ ?_
  rw [hswap12, hswap23, hsmul3, ← smul_neg, ← hswap23, ← smul_neg, ← hswap12,
    hswap23, hsmul3, ← smul_neg, ← hswap23, hsmul3, hconst, smul_zero, smul_zero, smul_zero]

/-- Given a finite-dimensional real normed Lie algebra `𝔤` and a smooth infinitesimal action
`α : TauCeti.InfinitesimalAction 𝔤 I M` on a finite-dimensional smooth manifold `M`, the action Lie
algebroid `𝔤 ⋉_α M` on the trivial bundle `M × 𝔤 → M` has anchor `(x, ξ) ↦ -α(ξ)(x)` and section
bracket `[ξ, η]_α(x) = ⁅ξ(x), η(x)⁆ + dη_x(-α(ξ(x))(x)) - dξ_x(-α(η(x))(x))`. -/
def actionLieAlgebroid (α : TauCeti.InfinitesimalAction 𝔤 I M) :
    LieAlgebroid I 𝔤 (Bundle.Trivial M 𝔤) where
  anchor := actionAnchor α
  bracket := actionBracketLinear α
  bracket_self ξ := ContMDiffSection.ext fun x ↦ by
    dsimp only [actionBracketLinear, LinearMap.mk₂_apply, actionBracketSection,
      ContMDiffSection.coeFn_mk]; rw [lie_self, zero_add, sub_self]; rfl
  bracket_bracket ξ η ζ := sub_eq_zero.1 (actionJacobiator_eq_zero α ξ η ζ)
  bracket_smul_apply a b f x := by
    have h := congr($(actionBracketLinear_smul_right α a b f) x)
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply] at h
    exact h

/-- Pointwise formula `(actionLieAlgebroid α).anchor x ξ = -α ξ x` for the anchor of an action
Lie algebroid. -/
@[simp] theorem actionLieAlgebroid_anchor_apply (α : TauCeti.InfinitesimalAction 𝔤 I M) (x : M)
    (ξ : Bundle.Trivial M 𝔤 x) : (actionLieAlgebroid α).anchor x ξ = -α ξ x := (rfl)

/-- Pointwise formula for the section bracket of the action Lie algebroid `𝔤 ⋉_α M`. -/
@[simp] theorem actionLieAlgebroid_bracket_apply (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : Cₛ^∞⟮I; 𝔤, Bundle.Trivial M 𝔤⟯) (x : M) :
    (actionLieAlgebroid α).bracket ξ η x =
      ⁅(ξ x : 𝔤), (η x : 𝔤)⁆ + mvfderiv I (fun y ↦ (η y : 𝔤)) x (-α (ξ x) x) -
        mvfderiv I (fun y ↦ (ξ y : 𝔤)) x (-α (η x) x) := (rfl)

/-- On constant sections of `M × 𝔤`, the section bracket of the action Lie algebroid `𝔤 ⋉_α M`
reduces to the constant section of the Lie algebra bracket `⁅ξ, η⁆`. -/
@[simp] theorem actionLieAlgebroid_bracket_constSection (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ η : 𝔤) :
    (actionLieAlgebroid α).bracket (constSection I M ξ) (constSection I M η) =
      constSection I M ⁅ξ, η⁆ := actionBracket_constSection α ξ η

/-- The constant-section map `ξ ↦ constSection I M ξ` as a Lie algebra homomorphism from `𝔤`
into the sections Lie algebra `(actionLieAlgebroid α).Sections`. -/
def constSectionLieHom (α : TauCeti.InfinitesimalAction 𝔤 I M) :
    𝔤 →ₗ⁅ℝ⁆ (actionLieAlgebroid α).Sections where
  toFun ξ := (actionLieAlgebroid α).sectionsEquiv.symm (constSection I M ξ)
  map_add' ξ₁ ξ₂ := by
    apply (actionLieAlgebroid α).sectionsEquiv.injective
    ext x
    simp
  map_smul' c ξ := by
    apply (actionLieAlgebroid α).sectionsEquiv.injective
    rw [RingHom.id_apply, LinearMapClass.map_smul_of_tower (actionLieAlgebroid α).sectionsEquiv c,
      (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply,
      (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply]
    ext x
    simp
  map_lie' {ξ η} := by
    apply (actionLieAlgebroid α).sectionsEquiv.injective
    rw [LieAlgebroid.sectionsEquiv_lie, (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply,
      (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply,
      (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply]
    exact (actionLieAlgebroid_bracket_constSection α ξ η).symm

/-- Applying `sectionsEquiv` to `constSectionLieHom α ξ` recovers `constSection I M ξ`. -/
@[simp] theorem sectionsEquiv_constSectionLieHom (α : TauCeti.InfinitesimalAction 𝔤 I M)
    (ξ : 𝔤) :
    (actionLieAlgebroid α).sectionsEquiv (constSectionLieHom α ξ) = constSection I M ξ :=
  (actionLieAlgebroid α).sectionsEquiv.apply_symm_apply _

end FiniteDim

end ActionLieAlgebroid

section Translation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {𝔤 : Type*} [NormedLieRing 𝔤] [NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [IsLieAbelian 𝔤]

/-- For the translation infinitesimal action `TauCeti.InfinitesimalAction.translation f`, the
action Lie algebroid anchor at `x : V` sends `ξ : 𝔤` to `-f ξ`. -/
theorem actionLieAlgebroid_translation_anchor_apply (f : 𝔤 →ₗ[ℝ] V) (x : V) (ξ : 𝔤) :
    (actionLieAlgebroid (TauCeti.InfinitesimalAction.translation f)).anchor x ξ = -f ξ := by
  rw [actionLieAlgebroid_anchor_apply, TauCeti.InfinitesimalAction.translation_apply]; rfl

/-- For the translation infinitesimal action `TauCeti.InfinitesimalAction.translation f`, the
action Lie algebroid anchor at `x` is nonzero on `ξ` whenever `f ξ ≠ 0`. -/
theorem actionLieAlgebroid_translation_anchor_ne_zero (f : 𝔤 →ₗ[ℝ] V) (x : V) {ξ : 𝔤}
    (hξ : f ξ ≠ 0) :
    (actionLieAlgebroid (TauCeti.InfinitesimalAction.translation f)).anchor x ξ ≠ 0 := by
  rw [actionLieAlgebroid_translation_anchor_apply]
  exact neg_ne_zero.2 hξ

end Translation

example :
    let _ : NormedLieRing ℝ := NormedLieRing.ofNormedRing ℝ
    let _ : NormedLieAlgebra ℝ ℝ := NormedLieAlgebra.ofNormedAlgebra ℝ ℝ
    let _ : IsLieAbelian ℝ := ⟨fun x y ↦ sub_eq_zero.2 (mul_comm x y)⟩
    (actionLieAlgebroid (TauCeti.InfinitesimalAction.translation
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).anchor (0 : ℝ) (1 : ℝ) ≠ 0 :=
  let _ : NormedLieRing ℝ := NormedLieRing.ofNormedRing ℝ
  let _ : NormedLieAlgebra ℝ ℝ := NormedLieAlgebra.ofNormedAlgebra ℝ ℝ
  let _ : IsLieAbelian ℝ := ⟨fun x y ↦ sub_eq_zero.2 (mul_comm x y)⟩
  actionLieAlgebroid_translation_anchor_ne_zero LinearMap.id 0 one_ne_zero

end InfinitesimalAction

end PaperLib

end
