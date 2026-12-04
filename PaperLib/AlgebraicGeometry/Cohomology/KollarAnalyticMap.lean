module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hyperplane
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.RingTheory.Flat.LocalCriterion
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Analytic Comparison Morphisms and Stalk Flatness

This module builds comparison morphisms in `LocallyRingedSpace` from complex manifolds to complex
schemes, constructs the projective comparison morphism `projectiveSpaceComparison n` from
`TauCeti.ComplexProjectiveSpace n` to `(projectiveSpace ℂ n).toLocallyRingedSpace`, and proves
stalk flatness of both affine and projective comparison morphisms.

## Main declarations

* `AlgebraicGeometry.Kollar.holomorphicToScheme`: constructs a morphism of locally ringed spaces
  `holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace` from a continuous map
  `M → X.Analytification ℂ` whose local section evaluations are `ℂ`-smooth.
* `AlgebraicGeometry.Kollar.holomorphicToSchemeOfAffineCover`: localizes the holomorphicity
  check to an affine open cover of `X`.
* `AlgebraicGeometry.Kollar.holomorphicToScheme_naturality`: naturality of `holomorphicToScheme`
  with respect to `ℂ`-smooth maps and `Spec ℂ`-scheme morphisms.
* `AlgebraicGeometry.Kollar.projectiveSpaceComparison`: canonical comparison morphism from
  `TauCeti.ComplexProjectiveSpace n` to `(projectiveSpace ℂ n).toLocallyRingedSpace`.
* `AlgebraicGeometry.Kollar.flat_stalkMap_complexAffineSpaceComparison` and
  `AlgebraicGeometry.Kollar.flat_stalkMap_projectiveSpaceComparison`: flatness of all stalk maps
  of the affine and projective comparison morphisms.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite HomogeneousLocalization
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Kollar

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

/-! ### 1. Holomorphic morphisms to complex schemes -/

section HolomorphicToScheme

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The underlying continuous map `M ⟶ X` obtained by composing `e : M → X.Analytification ℂ`
with `Scheme.Analytification.toScheme`. -/
@[expose]
noncomputable def analytificationBaseHom {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e) :
    (holomorphicLocallyRingedSpace E M).carrier ⟶ X.toTopCat :=
  TopCat.ofHom ⟨fun m ↦ (e m).toScheme, Scheme.Analytification.continuous_toScheme.comp he⟩

@[simp]
theorem analytificationBaseHom_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e) (m : M) :
    analytificationBaseHom (E := E) e he m = (e m).toScheme := rfl

/-- Constructs a morphism of locally ringed spaces
`holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace` from a continuous map
`e : M → X.Analytification ℂ` whose local section evaluations are `ℂ`-smooth. -/
@[expose]
noncomputable def holomorphicToScheme {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hhol : ∀ (U : X.Opens) (s : Γ(X, U)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x : (Opens.map (analytificationBaseHom (E := E) e he)).obj U ↦
          (e x.1).evalSection U
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s)) :
    holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace where
  base := analytificationBaseHom (E := E) e he
  c :=
    { app := fun U ↦ CommRingCat.ofHom
        { toFun := fun s ↦
            ⟨fun x ↦ (e x.1).evalSection U.unop
              (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s,
              hhol U.unop s⟩
          map_one' := Subtype.ext (funext fun _ ↦ map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_mul _ _ _)
          map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _) }
      naturality := fun {U V} i ↦ by
        apply CommRingCat.hom_ext
        ext s : 1
        refine Subtype.ext (funext fun x ↦ ?_)
        exact Scheme.Analytification.evalSection_res i.unop.le (e x.1)
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2)
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (i.unop.le x.2)) s }
  prop x := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [PresheafedSpace.stalkMap_germ_apply] at ha
    let U' : Opens M := (Opens.map (analytificationBaseHom (E := E) e he)).obj U
    let s' : (holomorphicLocallyRingedSpace E M).presheaf.obj (op U') :=
      ⟨fun y ↦ (e y.1).evalSection U
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s, hhol U s⟩
    have hxU' : x ∈ U' := hxU
    have hne : smoothSheafCommRing.eval 𝓘(ℂ, E) 𝓘(ℂ) M ℂ x
        ((smoothSheafCommRing 𝓘(ℂ, E) 𝓘(ℂ) M ℂ).presheaf.germ U' x hxU' s') ≠ 0 := by
      intro h0
      have hmem : (holomorphicLocallyRingedSpace E M).presheaf.germ U' x hxU' s' ∈
          IsLocalRing.maximalIdeal ((holomorphicLocallyRingedSpace E M).presheaf.stalk x) := by
        rw [maximalIdeal_holomorphicLocallyRingedSpace_eq_ker_eval]
        exact h0
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem ha
    rw [smoothSheafCommRing.eval_germ] at hne
    have hmem : (e x).toScheme ∈ X.basicOpen s :=
      (Scheme.Analytification.toScheme_mem_basicOpen_iff (e x)
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxU) s).mpr hne
    exact (Scheme.mem_basicOpen X s (e x).toScheme hxU).mp hmem

@[simp]
theorem holomorphicToScheme_base_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hhol : ∀ (U : X.Opens) (s : Γ(X, U)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x : (Opens.map (analytificationBaseHom (E := E) e he)).obj U ↦
          (e x.1).evalSection U
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s))
    (m : M) :
    (holomorphicToScheme (E := E) e he hhol).base m = (e m).toScheme := rfl

theorem holomorphicToScheme_c_app_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hhol : ∀ (U : X.Opens) (s : Γ(X, U)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x : (Opens.map (analytificationBaseHom (E := E) e he)).obj U ↦
          (e x.1).evalSection U
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s))
    (U : X.Opens) (s : Γ(X, U))
    (x : (Opens.map (holomorphicToScheme (E := E) e he hhol).base).obj U) :
    ((holomorphicToScheme (E := E) e he hhol).c.app (op U) s) x =
      (e x.1).evalSection U
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s := rfl

/-- Holomorphicity of section evaluations on every Zariski open follows from holomorphicity on an
affine open cover of `X`. -/
theorem contMDiff_evalSection_of_affine_cover {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hcov : ∀ m : M, ∃ W : X.affineOpens, (e m).toScheme ∈ W.1 ∧
      ∀ s : Γ(X, W.1), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun y : (Opens.map (analytificationBaseHom (E := E) e he)).obj W.1 ↦
          (e y.1).evalSection W.1
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s))
    (U : X.Opens) (s : Γ(X, U)) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun x : (Opens.map (analytificationBaseHom (E := E) e he)).obj U ↦
        (e x.1).evalSection U
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s) := by
  classical
  let b := analytificationBaseHom (E := E) e he
  intro x
  obtain ⟨W, hxW, hW⟩ := hcov x.1
  obtain ⟨r, hr_le, hxr⟩ :=
    W.2.exists_basicOpen_le (V := U ⊓ W.1) ⟨(e x.1).toScheme, ⟨x.2, hxW⟩⟩ hxW
  have hrU : X.basicOpen r ≤ U := hr_le.trans inf_le_left
  have hrW : X.basicOpen r ≤ W.1 := hr_le.trans inf_le_right
  let s' : Γ(X, X.basicOpen r) := X.presheaf.map (homOfLE hrU).op s
  have hloc : IsLocalization.Away r Γ(X, X.basicOpen r) := W.2.isLocalization_basicOpen r
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers r) s'
  let VW : Opens M := (Opens.map b).obj W.1
  let VR : Opens M := (Opens.map b).obj (X.basicOpen r)
  let fa : M → ℂ := fun m ↦
    if hm : m ∈ VW then
      (e m).evalSection W.1 (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hm) a
    else 0
  let fr : M → ℂ := fun m ↦
    if hm : m ∈ VW then
      (e m).evalSection W.1 (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hm) r
    else 0
  have hfa_sub : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : VW ↦ fa y.1) ⟨x.1, hxW⟩ := by
    have heq : (fun y : VW ↦ fa y.1) = fun y : VW ↦
        (e y.1).evalSection W.1
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) a := by
      ext y; simp only [fa, y.2, ↓reduceDIte]
    rw [heq]; exact (hW a).contMDiffAt
  have hfr_sub : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : VW ↦ fr y.1) ⟨x.1, hxW⟩ := by
    have heq : (fun y : VW ↦ fr y.1) = fun y : VW ↦
        (e y.1).evalSection W.1
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) r := by
      ext y; simp only [fr, y.2, ↓reduceDIte]
    rw [heq]; exact (hW r).contMDiffAt
  have hfa_M : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ fa x.1 :=
    (contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) (U := VW) (f := fa)
      (x := ⟨x.1, hxW⟩)).mp hfa_sub
  have hfr_M : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ fr x.1 :=
    (contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) (U := VW) (f := fr)
      (x := ⟨x.1, hxW⟩)).mp hfr_sub
  have hfr_ne : ∀ m, (hm : m ∈ VR) → fr m ≠ 0 := fun m hm ↦ by
    have hmW : m ∈ VW := hrW hm
    simp only [fr, hmW, ↓reduceDIte]
    exact (Scheme.Analytification.toScheme_mem_basicOpen_iff (e m)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hmW) r).mp hm
  have hdiv_M : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun m : M ↦ fa m / (fr m) ^ k) x.1 :=
    hfa_M.div₀ (hfr_M.pow k) (pow_ne_zero k (hfr_ne x.1 hxr))
  have hdiv_U : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y : (Opens.map b).obj U ↦ fa y.1 / (fr y.1) ^ k) x :=
    (contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) (U := (Opens.map b).obj U)
      (f := fun m : M ↦ fa m / (fr m) ^ k) (x := x)).mpr hdiv_M
  refine hdiv_U.congr_of_eventuallyEq ?_
  have hopen : IsOpen { y : (Opens.map b).obj U | y.1 ∈ VR } :=
    VR.2.preimage continuous_subtype_val
  refine Filter.eventually_of_mem (hopen.mem_nhds hxr) fun y hy ↦ ?_
  have hyW : y.1 ∈ VW := hrW hy
  have hmul' := congrArg
    ((e y.1).evalSection (X.basicOpen r)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hy)) hmul
  rw [map_mul] at hmul'
  have hs_eq : (e y.1).evalSection (X.basicOpen r)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hy) s' =
      (e y.1).evalSection U
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s :=
    Scheme.Analytification.evalSection_res hrU (e y.1) _ _ s
  have halg (t : Γ(X, W.1)) :
      (e y.1).evalSection (X.basicOpen r)
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hy)
        (algebraMap Γ(X, W.1) Γ(X, X.basicOpen r) t) =
      (e y.1).evalSection W.1
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hyW) t :=
    Scheme.Analytification.evalSection_res hrW (e y.1) _ _ t
  rw [hs_eq, halg (r ^ k), halg a, map_pow] at hmul'
  have hfa_y : fa y.1 = (e y.1).evalSection W.1
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hyW) a := by
    simp only [fa, hyW, ↓reduceDIte]
  have hfr_y : fr y.1 = (e y.1).evalSection W.1
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hyW) r := by
    simp only [fr, hyW, ↓reduceDIte]
  change (e y.1).evalSection U
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s =
    fa y.1 / (fr y.1) ^ k
  rw [hfa_y, hfr_y]
  exact eq_div_of_mul_eq (pow_ne_zero k (by rw [← hfr_y]; exact hfr_ne y.1 hy)) hmul'

/-- Constructs `holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace` by checking
holomorphicity of section evaluations only on an affine open cover of `X`. -/
@[expose]
noncomputable def holomorphicToSchemeOfAffineCover {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hcov : ∀ m : M, ∃ W : X.affineOpens, (e m).toScheme ∈ W.1 ∧
      ∀ s : Γ(X, W.1), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun y : (Opens.map (analytificationBaseHom (E := E) e he)).obj W.1 ↦
          (e y.1).evalSection W.1
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s)) :
    holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace :=
  holomorphicToScheme (E := E) e he (contMDiff_evalSection_of_affine_cover (E := E) e he hcov)

@[simp]
theorem holomorphicToSchemeOfAffineCover_base_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (e : M → X.Analytification ℂ) (he : Continuous e)
    (hcov : ∀ m : M, ∃ W : X.affineOpens, (e m).toScheme ∈ W.1 ∧
      ∀ s : Γ(X, W.1), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun y : (Opens.map (analytificationBaseHom (E := E) e he)).obj W.1 ↦
          (e y.1).evalSection W.1
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s))
    (m : M) :
    (holomorphicToSchemeOfAffineCover (E := E) e he hcov).base m = (e m).toScheme := rfl

/-- Naturality of `holomorphicToScheme` with respect to `ℂ`-smooth maps and `Spec ℂ`-morphisms of
schemes. -/
theorem holomorphicToScheme_naturality
    {F N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N]
    {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (h : M → N) (hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ h)
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]
    (eM : M → X.Analytification ℂ) (heM : Continuous eM)
    (hholM : ∀ (U : X.Opens) (s : Γ(X, U)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x : (Opens.map (analytificationBaseHom (E := E) eM heM)).obj U ↦
          (eM x.1).evalSection U
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s))
    (eN : N → Y.Analytification ℂ) (heN : Continuous eN)
    (hholN : ∀ (V : Y.Opens) (s : Γ(Y, V)),
      ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞
        (fun y : (Opens.map (analytificationBaseHom (E := F) eN heN)).obj V ↦
          (eN y.1).evalSection V
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s))
    (hcomm : ∀ m : M, eN (h m) = f.analytificationMap (eM m)) :
    ChartedSpace.locallyRingedSpaceMap h hh ≫ holomorphicToScheme (E := F) eN heN hholN =
      holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom := by
  have hbase :
      (ChartedSpace.locallyRingedSpaceMap h hh ≫ holomorphicToScheme (E := F) eN heN hholN).base =
        (holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).base := by
    ext m
    exact (congrArg Scheme.Analytification.toScheme (hcomm m)).trans
      (Scheme.Analytification.toScheme_analytificationMap f (eM m))
  ext : 1
  refine PresheafedSpace.ext _ _ hbase ?_
  ext V : 2
  ext s : 1
  refine Subtype.ext (funext fun x ↦ ?_)
  have hopen :
      (Opens.map (ChartedSpace.locallyRingedSpaceMap h hh ≫
          holomorphicToScheme (E := F) eN heN hholN).base).obj V =
        (Opens.map (holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).base).obj V := by
    rw [hbase]
  have hx1 : h x.1 ∈ (Opens.map (holomorphicToScheme (E := F) eN heN hholN).base).obj V := by
    change (eN (h x.1)).toScheme ∈ V
    rw [hcomm x.1, Scheme.Analytification.toScheme_analytificationMap]
    exact x.2
  have heqHom :
      (Functor.whiskerRight (eqToHom (show (Opens.map
          (ChartedSpace.locallyRingedSpaceMap h hh ≫
            holomorphicToScheme (E := F) eN heN hholN).base).op =
          (Opens.map (holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).base).op by
        rw [hbase])) (holomorphicLocallyRingedSpace E M).presheaf).app (op V) =
      (holomorphicLocallyRingedSpace E M).presheaf.map (eqToHom hopen.symm).op := by
    simp only [Functor.whiskerRight_app]
    congr 1
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim _ _
  have hL : ((((ChartedSpace.locallyRingedSpaceMap h hh ≫
        holomorphicToScheme (E := F) eN heN hholN).c ≫
      Functor.whiskerRight (eqToHom (show (Opens.map
          (ChartedSpace.locallyRingedSpaceMap h hh ≫
            holomorphicToScheme (E := F) eN heN hholN).base).op =
          (Opens.map (holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).base).op by
        rw [hbase])) (holomorphicLocallyRingedSpace E M).presheaf).app (op V) s)).1 x =
      (eN (h x.1)).evalSection V
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hx1) s := by
    rw [NatTrans.comp_app, CommRingCat.comp_apply, heqHom]
    rfl
  change (((((ChartedSpace.locallyRingedSpaceMap h hh ≫
        holomorphicToScheme (E := F) eN heN hholN).c ≫
      Functor.whiskerRight (eqToHom (show (Opens.map
          (ChartedSpace.locallyRingedSpaceMap h hh ≫
            holomorphicToScheme (E := F) eN heN hholN).base).op =
          (Opens.map (holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).base).op by
        rw [hbase])) (holomorphicLocallyRingedSpace E M).presheaf).app (op V) s)).1 x) = _
  rw [hL]
  have hR : ((holomorphicToScheme (E := E) eM heM hholM ≫ f.toLRSHom).c.app (op V) s).1 x =
      (eM x.1).evalSection (f ⁻¹ᵁ V)
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) (f.app V s) := rfl
  rw [hR]
  have hpt := hcomm x.1
  have h1 : (eN (h x.1)).evalSection V
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hx1) s =
      (f.analytificationMap (eM x.1)).evalSection V
        (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr
          (by rw [Scheme.Analytification.toScheme_analytificationMap]; exact x.2)) s := by
    generalize_proofs hpf1 hpf2
    revert hpf1 hpf2
    rw [hpt]
    intro _ _
    rfl
  exact h1.trans (Scheme.Hom.evalSection_analytificationMap f (eM x.1) V _ s)

/-- `complexAffineSpaceComparison n` agrees with `holomorphicToScheme` applied to
`(Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm`. -/
theorem complexAffineSpaceComparison_eq_holomorphicToScheme (n : ℕ)
    (hhol : ∀ (U : (Spec (.of (MvPolynomial (Fin n) ℂ))).Opens)
      (s : Γ(Spec (.of (MvPolynomial (Fin n) ℂ)), U)),
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
        (fun x : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
            (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
            (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous)).obj U ↦
          ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm x.1).evalSection U
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr x.2) s)) :
    complexAffineSpaceComparison n =
      holomorphicToScheme (E := Fin n → ℂ)
        (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
        (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous hhol := by
  let Z := holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)
  let R := CommRingCat.of (MvPolynomial (Fin n) ℂ)
  let f₁ : Z ⟶ Spec.toLocallyRingedSpace.obj (op R) := complexAffineSpaceComparison n
  let f₂ : Z ⟶ Spec.toLocallyRingedSpace.obj (op R) :=
    holomorphicToScheme (E := Fin n → ℂ)
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous hhol
  change f₁ = f₂
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z (op R)).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  congr 1
  apply Quiver.Hom.unop_inj
  change (complexAffineSpaceComparison n).c.app (op ⊤) =
    (holomorphicToScheme (E := Fin n → ℂ)
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous hhol).c.app (op ⊤)
  rw [complexAffineSpaceComparison_c_app_top]
  apply (cancel_epi (Scheme.ΓSpecIso R).inv).mp
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  refine Subtype.ext (funext fun z ↦ ?_)
  have hL : ((mvPolynomialEvalSectionHom n).hom P).1 z = MvPolynomial.eval z.1 P :=
    mvPolynomialEvalSectionHom_apply n P z
  have hR : (((Scheme.ΓSpecIso R).inv ≫ (holomorphicToScheme (E := Fin n → ℂ)
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous hhol).c.app (op ⊤)).hom
      P).1 z =
    ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm z.1).evalSection ⊤
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (Set.mem_univ _))
      ((Scheme.ΓSpecIso R).inv P) := rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [Scheme.Analytification.evalSection_top, ← Spec.analytificationEquivAlgHom_apply,
    Spec.mvPolynomialAnalytificationHomeomorph_symm_apply, Equiv.apply_symm_apply,
    MvPolynomial.aeval_eq_eval]

end HolomorphicToScheme

/-! ### 2. The projective comparison morphism and chart compatibility -/

section ProjectiveSpaceComparison

private noncomputable def projChartAwayEquiv (n : ℕ) (i : Fin (n + 1)) :
    Away (botHomIdeal ℂ n).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal ℂ n).toIdeal (MvPolynomial.X i)) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ :=
  ((botHomIdeal ℂ n).awayEquivDehomogenize i).trans
    ((Ideal.quotientEquivAlgOfEq ℂ
      (show (botHomIdeal ℂ n).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot ℂ (MvPolynomial (Fin n) ℂ)))

private lemma projChartAwayEquiv_mk (n : ℕ) (i : Fin (n + 1)) {m : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℂ}
    (hp : Ideal.Quotient.mk (botHomIdeal ℂ n).toIdeal p ∈
      (botHomIdeal ℂ n).quotientGrading (m • 1)) :
    projChartAwayEquiv n i
        (Away.mk _ ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i) m _ hp) =
      TauCeti.dehomogenize i p := by
  simp only [projChartAwayEquiv, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i p)

/-- Explicit dehomogenization isomorphism identifying the `i`-th standard chart `D₊(Zᵢ)` of
`projectiveSpace ℂ n` with `Spec ℂ[Y₀, …, Yₙ₋₁]`. -/
noncomputable def kollarChartIso (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen ℂ n i : Scheme.{0}) ≅ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
  Proj.basicOpenIsoSpec (botHomIdeal ℂ n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal ℂ n).toIdeal (MvPolynomial.X i))
      ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i) Nat.one_pos ≪≫
    { hom := Spec.map (CommRingCat.ofHom (projChartAwayEquiv n i).symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom (projChartAwayEquiv n i).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h : (projChartAwayEquiv n i).symm.toRingHom.comp
            (projChartAwayEquiv n i).toRingHom = RingHom.id _ :=
          RingHom.ext fun x ↦ (projChartAwayEquiv n i).symm_apply_apply x
        rw [h, CommRingCat.ofHom_id, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h : (projChartAwayEquiv n i).toRingHom.comp
            (projChartAwayEquiv n i).symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x ↦ (projChartAwayEquiv n i).apply_symm_apply x
        rw [h, CommRingCat.ofHom_id, Spec.map_id] }

/-- The standard chart immersion `(kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i`
factors as `Spec.map` of dehomogenization followed by `Proj.awayι`. -/
theorem kollarChartIso_inv_comp_ι (n : ℕ) (i : Fin (n + 1)) :
    (kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i =
      Spec.map (CommRingCat.ofHom
        ((((botHomIdeal ℂ n).awayEquivDehomogenize i).trans
          ((Ideal.quotientEquivAlgOfEq ℂ
            (show (botHomIdeal ℂ n).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from
              Ideal.map_bot)).trans
            (AlgEquiv.quotientBot ℂ (MvPolynomial (Fin n) ℂ)))).toRingHom)) ≫
        Proj.awayι (botHomIdeal ℂ n).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal ℂ n).toIdeal (MvPolynomial.X i))
          ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i) Nat.one_pos := by
  change (Spec.map (CommRingCat.ofHom (projChartAwayEquiv n i).toRingHom) ≫
    (Proj.basicOpenIsoSpec _ _ _ _).inv) ≫ (Proj.basicOpen _ _).ι = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  rfl

/-- `(kollarChartIso n i).inv` is a morphism over `Spec ℂ`. -/
instance instIsOverProjChartIsoSpecInv (n : ℕ) (i : Fin (n + 1)) :
    Scheme.Hom.IsOver (kollarChartIso n i).inv (Spec (.of ℂ)) where
  comp_over := by
    let I := botHomIdeal ℂ n
    change (Spec.map (CommRingCat.ofHom (projChartAwayEquiv n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      ((Proj.basicOpen I.quotientGrading _).ι ≫ Proj.toSpecCoeff I.quotientGrading) = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecCoeff,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, specOverSpec_over]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (projChartAwayEquiv n i).commutes))

/-- `(kollarChartIso n i).hom` is a morphism over `Spec ℂ`. -/
instance instIsOverProjChartIsoSpecHom (n : ℕ) (i : Fin (n + 1)) :
    Scheme.Hom.IsOver (kollarChartIso n i).hom (Spec (.of ℂ)) where
  comp_over := by
    rw [← Iso.eq_inv_comp, comp_over (kollarChartIso n i).inv (Spec (.of ℂ))]

private noncomputable def projChartEmbedding (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    (projectiveSpace ℂ n).Analytification ℂ :=
  ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).analytificationMap
    ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w)

private lemma projChartEmbedding_hom (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    let I := botHomIdeal ℂ n
    let ev : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
      (MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w)).toRingHom.comp
        (RingEquiv.quotientBot _).toRingHom
    have hu : IsUnit (ev (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) := by
      change IsUnit (MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w)
        (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ (MvPolynomial.X i))))
      rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
      exact isUnit_one
    (projChartEmbedding n i w).hom =
      Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading ev hu)) ≫
        Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
          (I.mk_X_mem_quotientGrading i) Nat.one_pos := by
  intro I ev hu
  have h1 : (projChartEmbedding n i w).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
        (kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i := by
    rw [projChartEmbedding, Scheme.Hom.analytificationMap_hom,
      Spec.mvPolynomialAnalytificationHomeomorph_symm_apply]
    rfl
  rw [h1]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
    ((Spec.map (CommRingCat.ofHom (projChartAwayEquiv n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      (Proj.basicOpen I.quotientGrading _).ι) = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ (I.mk_X_mem_quotientGrading i) z
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  have hu1 : hu.unit = 1 := Units.ext <| by
    change ev (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) = 1
    change MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w)
      (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ (MvPolynomial.X i))) = 1
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
  change MvPolynomial.aeval w (projChartAwayEquiv n i _) = Away.lift _ _ _ _
  rw [projChartAwayEquiv_mk, TauCeti.aeval_dehomogenize, Away.lift_mk, hu1, one_pow, inv_one,
    Units.val_one, mul_one]
  change MvPolynomial.aeval _ p =
    MvPolynomial.aeval _ (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p))
  rw [RingEquiv.quotientBot_mk]

private lemma projChartEmbedding_eq_of_affineParam_eq {n : ℕ} {i k : Fin (n + 1)}
    {w u : Fin n → ℂ}
    (h : TauCeti.ComplexProjectiveSpace.affineParam i w =
      TauCeti.ComplexProjectiveSpace.affineParam k u) :
    projChartEmbedding n i w = projChartEmbedding n k u := by
  let I := botHomIdeal ℂ n
  let zi : Fin (n + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 1 w
  let zk : Fin (n + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) k 1 u
  have hi_mem : TauCeti.ComplexProjectiveSpace.affineParam i w ∈
      TauCeti.ComplexProjectiveSpace.affineOpen k := h.symm ▸ by simp
  have hc0 : zi k ≠ 0 := by simpa [zi] using hi_mem
  have hrel : zi = zi k • zk := by
    ext r
    refine Fin.succAboveCases k (by simp [zi, zk]) (fun j ↦ ?_) r
    have hj := congrArg (fun p ↦ TauCeti.ComplexProjectiveSpace.affineChart k p j) h
    simp only [TauCeti.ComplexProjectiveSpace.affineChart_apply,
      TauCeti.ComplexProjectiveSpace.ratio_affineParam, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, div_one] at hj
    simpa only [zi, zk, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, ← hj] using
      (mul_div_cancel₀ _ hc0).symm
  let evi : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
    (MvPolynomial.aeval zi).toRingHom.comp (RingEquiv.quotientBot _).toRingHom
  let evk : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
    (MvPolynomial.aeval zk).toRingHom.comp (RingEquiv.quotientBot _).toRingHom
  have hui : IsUnit (evi (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) := by
    change IsUnit (MvPolynomial.aeval zi (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)))
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
    simp [zi]
  have huk : IsUnit (evk (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) := by
    change IsUnit (MvPolynomial.aeval zk (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)))
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
    simp [zk]
  have hki : IsUnit (evi (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) := by
    change IsUnit (MvPolynomial.aeval zi (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)))
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
    exact hc0.isUnit
  have hlift : Away.lift I.quotientGrading evi hki = Away.lift I.quotientGrading evk huk := by
    ext z
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ (I.mk_X_mem_quotientGrading k) z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    rw [smul_eq_mul, mul_one] at hp
    have hhom := (MvPolynomial.mem_homogeneousSubmodule m p).mp hp
    rw [Away.lift_mk, Away.lift_mk]
    have hevi_p : evi (Ideal.Quotient.mk I.toIdeal p) =
        zi k ^ m * evk (Ideal.Quotient.mk I.toIdeal p) := by
      change MvPolynomial.aeval zi (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p)) =
        zi k ^ m * MvPolynomial.aeval zk (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p))
      rw [RingEquiv.quotientBot_mk]
      conv_lhs => rw [hrel]
      rw [hhom.aeval_smul, smul_eq_mul]
    have hevi_k : (hki.unit : ℂ) = zi k := by
      change MvPolynomial.aeval zi (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)) = zi k
      rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
    have hevk_k : (huk.unit : ℂ) = 1 := by
      change MvPolynomial.aeval zk (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)) = 1
      rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
      simp [zk]
    rw [hevi_p, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hevi_k, hevk_k, one_pow, inv_one,
      mul_one, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero m hc0), one_mul]
  ext1
  rw [projChartEmbedding_hom n i w, projChartEmbedding_hom n k u,
    Proj.SpecMap_awayLift_awayι_eq evi (I.mk_X_mem_quotientGrading i) Nat.one_pos
      (I.mk_X_mem_quotientGrading k) Nat.one_pos hui hki, hlift]

/-- Canonical continuous map from `TauCeti.ComplexProjectiveSpace n` to
`(projectiveSpace ℂ n).Analytification ℂ`. -/
noncomputable def cpnToAnalytification (n : ℕ) (q : TauCeti.ComplexProjectiveSpace n) :
    (projectiveSpace ℂ n).Analytification ℂ :=
  let k := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose
  projChartEmbedding n k (TauCeti.ComplexProjectiveSpace.affineChart k q)

private lemma cpnToAnalytification_eq_of_mem_affineOpen (n : ℕ)
    {q : TauCeti.ComplexProjectiveSpace n} {i : Fin (n + 1)}
    (hq : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    cpnToAnalytification n q =
      projChartEmbedding n i (TauCeti.ComplexProjectiveSpace.affineChart i q) := by
  let k := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose
  have hk : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen k :=
    (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose_spec
  have hck : TauCeti.ComplexProjectiveSpace.affineParam k
      (TauCeti.ComplexProjectiveSpace.affineChart k q) = q := by
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply k q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio k hk
  have hci : TauCeti.ComplexProjectiveSpace.affineParam i
      (TauCeti.ComplexProjectiveSpace.affineChart i q) = q := by
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hq
  exact projChartEmbedding_eq_of_affineParam_eq (hck.trans hci.symm)

@[simp]
theorem cpnToAnalytification_affineParam (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    cpnToAnalytification n (TauCeti.ComplexProjectiveSpace.affineParam i w) =
      ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).analytificationMap
        ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w) := by
  rw [cpnToAnalytification_eq_of_mem_affineOpen n (i := i) (by simp)]
  have hchart : TauCeti.ComplexProjectiveSpace.affineChart i
      (TauCeti.ComplexProjectiveSpace.affineParam i w) = w := by
    ext j
    simp
  rw [hchart]
  rfl

theorem continuous_cpnToAnalytification (n : ℕ) : Continuous (cpnToAnalytification n) := by
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  obtain ⟨i, hq⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q
  have hEmbCont : Continuous (projChartEmbedding n i) :=
    ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).continuous_analytificationMap.comp
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous
  have hcont : ContinuousOn
      (fun x ↦ projChartEmbedding n i (TauCeti.ComplexProjectiveSpace.affineChart i x))
      (TauCeti.ComplexProjectiveSpace.affineOpen i) :=
    hEmbCont.comp_continuousOn
      (TauCeti.ComplexProjectiveSpace.affineChart_source i ▸
        (TauCeti.ComplexProjectiveSpace.affineChart i).continuousOn)
  have hcongr : ContinuousOn (cpnToAnalytification n)
      (TauCeti.ComplexProjectiveSpace.affineOpen i) :=
    hcont.congr fun x hx ↦ cpnToAnalytification_eq_of_mem_affineOpen n hx
  exact hcongr.continuousAt ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i).mem_nhds hq)

private lemma cpnToAnalytification_toScheme_mem_basicOpen_iff (n : ℕ)
    (q : TauCeti.ComplexProjectiveSpace n) (i : Fin (n + 1)) :
    (cpnToAnalytification n q).toScheme ∈ projectiveSpaceBasicOpen ℂ n i ↔
      q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
  obtain ⟨k, hqk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q
  set w := TauCeti.ComplexProjectiveSpace.affineChart k q
  have hq_eq : q = TauCeti.ComplexProjectiveSpace.affineParam k w := by
    dsimp only [w]
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply k q)]
    exact (TauCeti.ComplexProjectiveSpace.affineParam_ratio k hqk).symm
  rw [hq_eq, cpnToAnalytification_affineParam,
    TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff]
  change (projChartEmbedding n k w).toScheme ∈ projectiveSpaceBasicOpen ℂ n i ↔ _
  rw [← Scheme.Analytification.preimage_eq_top_iff_toScheme_mem]
  let I := botHomIdeal ℂ n
  let ev : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) →+* ℂ :=
    (MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w)).toRingHom.comp
      (RingEquiv.quotientBot _).toRingHom
  have hu : IsUnit (ev (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) := by
    change IsUnit (MvPolynomial.aeval _ (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)))
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
    exact isUnit_one
  have hhom := projChartEmbedding_hom n k w
  have hf : (projChartEmbedding n k w).hom ⁻¹ᵁ projectiveSpaceBasicOpen ℂ n i =
      (Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading ev hu)) ≫
        Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
          (I.mk_X_mem_quotientGrading k) Nat.one_pos) ⁻¹ᵁ
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) := by
    rw [hhom]; rfl
  rw [hf, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (I.mk_X_mem_quotientGrading k) Nat.one_pos
      (I.mk_X_mem_quotientGrading i) Nat.one_pos, SpecMap_preimage_basicOpen]
  have hu1 : hu.unit = 1 := Units.ext <| by
    change MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w)
      (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ (MvPolynomial.X k))) = 1
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
  have hval : Away.lift I.quotientGrading ev hu
      (Away.isLocalizationElem (I.mk_X_mem_quotientGrading k) (I.mk_X_mem_quotientGrading i)) =
      Fin.insertNth (α := fun _ ↦ ℂ) k 1 w i := by
    change Away.lift I.quotientGrading ev hu
      (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading k) 1
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) ^ 1) _) = _
    rw [Away.lift_mk, pow_one, hu1, one_pow, inv_one, Units.val_one, mul_one]
    change MvPolynomial.aeval _ (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ _)) = _
    rw [RingEquiv.quotientBot_mk, MvPolynomial.aeval_X]
  change (PrimeSpectrum.basicOpen (Away.lift I.quotientGrading ev hu _) :
    Opens (PrimeSpectrum ℂ)) = ⊤ ↔ _
  rw [hval, ← top_le_iff]
  constructor
  · intro htop h0
    have hmem : IsLocalRing.closedPoint ℂ ∈ PrimeSpectrum.basicOpen (0 : ℂ) := h0 ▸ htop trivial
    exact hmem (zero_mem _)
  · intro hne x _
    change Fin.insertNth (α := fun _ ↦ ℂ) k 1 w i ∉ x.asIdeal
    intro hmem
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hne.isUnit)

private lemma contMDiff_mvPoly_eval (n : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (fun w : Fin n → ℂ ↦ MvPolynomial.eval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : (fun w : Fin n → ℂ ↦ MvPolynomial.eval w (MvPolynomial.C a)) = fun _ ↦ a :=
      funext fun _ ↦ MvPolynomial.eval_C a
    exact h ▸ contMDiff_const
  | add p q hp hq =>
    have h : (fun w : Fin n → ℂ ↦ MvPolynomial.eval w (p + q)) =
        (fun w ↦ MvPolynomial.eval w p) + (fun w ↦ MvPolynomial.eval w q) :=
      funext fun _ ↦ map_add _ _ _
    exact h ▸ hp.add hq
  | mul_X p j hp =>
    have hproj : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (fun w : Fin n → ℂ ↦ w j) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff.contMDiff
    have h : (fun w : Fin n → ℂ ↦ MvPolynomial.eval w (p * MvPolynomial.X j)) =
        (fun w ↦ MvPolynomial.eval w p) * (fun w ↦ w j) :=
      funext fun _ ↦ MvPolynomial.eval_mul.trans (by rw [MvPolynomial.eval_X]; rfl)
    exact h ▸ hp.mul hproj

private lemma evalSection_congr {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {p q : X.Analytification ℂ} (hpq : p = q) (U : X.Opens)
    (hp : ⊤ ≤ p.hom ⁻¹ᵁ U) (hq : ⊤ ≤ q.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    p.evalSection U hp s = q.evalSection U hq s := by
  subst hpq; rfl

/-- The standard affine open charts of `projectiveSpace ℂ n` form an affine cover on which
section evaluations along `cpnToAnalytification n` are `ℂ`-smooth. -/
theorem cpnToAnalytification_affine_cover (n : ℕ) :
    ∀ m : TauCeti.ComplexProjectiveSpace n,
      ∃ W : (projectiveSpace ℂ n).affineOpens, (cpnToAnalytification n m).toScheme ∈ W.1 ∧
        ∀ s : Γ(projectiveSpace ℂ n, W.1), ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
          (fun y : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
              (cpnToAnalytification n) (continuous_cpnToAnalytification n))).obj W.1 ↦
            (cpnToAnalytification n y.1).evalSection W.1
              (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s) := by
  intro m
  obtain ⟨i, hm⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen m
  let W : (projectiveSpace ℂ n).affineOpens :=
    ⟨projectiveSpaceBasicOpen ℂ n i,
      Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i) Nat.one_pos⟩
  refine ⟨W, (cpnToAnalytification_toScheme_mem_basicOpen_iff n m i).mpr hm, fun s ↦ ?_⟩
  have hleW : ⊤ ≤ (projectiveSpaceChartι ℂ n i) ⁻¹ᵁ W.1 :=
    le_of_eq (projectiveSpaceBasicOpen ℂ n i).ι_preimage_self.symm
  let P : MvPolynomial (Fin n) ℂ :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).hom
      ((kollarChartIso n i).inv.appTop
        ((projectiveSpaceChartι ℂ n i).appLE W.1 ⊤ hleW s))
  have hchart : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      (fun y : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
          (cpnToAnalytification n) (continuous_cpnToAnalytification n))).obj W.1 ↦
        TauCeti.ComplexProjectiveSpace.affineChart i y.1) := by
    intro y
    have hy : y.1 ∈ TauCeti.ComplexProjectiveSpace.affineOpen i :=
      (cpnToAnalytification_toScheme_mem_basicOpen_iff n y.1 i).mp y.2
    exact ((TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart i ∞).contMDiffAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i).mem_nhds hy)).comp y
      contMDiff_subtype_val.contMDiffAt
  have heq :
      (fun y : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
          (cpnToAnalytification n) (continuous_cpnToAnalytification n))).obj W.1 ↦
        (cpnToAnalytification n y.1).evalSection W.1
          (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s) =
      fun y ↦ MvPolynomial.eval (TauCeti.ComplexProjectiveSpace.affineChart i y.1) P := by
    ext y
    have hy : y.1 ∈ TauCeti.ComplexProjectiveSpace.affineOpen i :=
      (cpnToAnalytification_toScheme_mem_basicOpen_iff n y.1 i).mp y.2
    have hpt : cpnToAnalytification n y.1 =
        projChartEmbedding n i (TauCeti.ComplexProjectiveSpace.affineChart i y.1) :=
      cpnToAnalytification_eq_of_mem_affineOpen n hy
    let p0 := (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
      (TauCeti.ComplexProjectiveSpace.affineChart i y.1)
    let g := (kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i
    have hpre : g ⁻¹ᵁ W.1 = ⊤ := by
      change ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i) ⁻¹ᵁ W.1 = ⊤
      rw [Scheme.Hom.comp_preimage]
      have hι : projectiveSpaceChartι ℂ n i ⁻¹ᵁ W.1 = ⊤ :=
        (projectiveSpaceBasicOpen ℂ n i).ι_preimage_self
      rw [hι]
      rfl
    have hpt' : cpnToAnalytification n y.1 = g.analytificationMap p0 := hpt
    have hp0W : (g.analytificationMap p0).toScheme ∈ W.1 := by
      have hy' : (cpnToAnalytification n y.1).toScheme ∈ W.1 := y.2
      rwa [hpt'] at hy'
    have h1 := evalSection_congr hpt' W.1
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2)
      (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp0W) s
    rw [h1]
    have hp0W' : ⊤ ≤ p0.hom ⁻¹ᵁ (g ⁻¹ᵁ W.1) :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp0W
    have htop0 : ⊤ ≤ p0.hom ⁻¹ᵁ ⊤ :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (Set.mem_univ _)
    change p0.evalSection (g ⁻¹ᵁ W.1) hp0W' (g.app W.1 s) = _
    have hres := Scheme.Analytification.evalSection_res (le_of_eq hpre.symm) p0
      htop0 hp0W' (g.app W.1 s)
    rw [← hres, Scheme.Analytification.evalSection_top]
    have happ :
        (Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.map (homOfLE (le_of_eq hpre.symm)).op
          (g.app W.1 s) =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv P := by
      have hinv : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv P =
          (kollarChartIso n i).inv.appTop
            ((projectiveSpaceChartι ℂ n i).appLE W.1 ⊤ hleW s) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).hom_inv_id _
      rw [hinv]
      change g.appLE W.1 ⊤ (le_of_eq hpre.symm) s =
        (kollarChartIso n i).inv.appTop
          ((projectiveSpaceChartι ℂ n i).appLE W.1 ⊤ hleW s)
      rw [← Scheme.Hom.appLE_comp_appLE (kollarChartIso n i).inv (projectiveSpaceChartι ℂ n i)
        (U := W.1) (V := ⊤) (W := ⊤) hleW le_rfl]
      rfl
    rw [happ, ← Spec.analytificationEquivAlgHom_apply]
    dsimp only [p0]
    rw [Spec.mvPolynomialAnalytificationHomeomorph_symm_apply, Equiv.apply_symm_apply,
      MvPolynomial.aeval_eq_eval]
  rw [heq]
  exact (contMDiff_mvPoly_eval n P).comp hchart

/-- The canonical comparison morphism of locally ringed spaces from complex projective space
`TauCeti.ComplexProjectiveSpace n` to `(projectiveSpace ℂ n).toLocallyRingedSpace`. -/
@[expose]
noncomputable def projectiveSpaceComparison (n : ℕ) :
    holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) ⟶
      (projectiveSpace ℂ n).toLocallyRingedSpace :=
  holomorphicToSchemeOfAffineCover (E := Fin n → ℂ)
    (cpnToAnalytification n) (continuous_cpnToAnalytification n)
    (cpnToAnalytification_affine_cover n)

@[simp]
theorem projectiveSpaceComparison_base_apply (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    (projectiveSpaceComparison n).base p = (cpnToAnalytification n p).toScheme := rfl

/-- Each affine chart parameterization `affineParam i` is `ℂ`-smooth. -/
theorem contMDiff_affineParam {n : ℕ} (i : Fin (n + 1)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      (TauCeti.ComplexProjectiveSpace.affineParam i) :=
  (funext (TauCeti.ComplexProjectiveSpace.affineChart_symm_apply i)) ▸
    TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm i ∞

/-- The affine chart parameterizations `affineParam i` intertwine `complexAffineSpaceComparison n`
with `projectiveSpaceComparison n`. -/
theorem locallyRingedSpaceMap_affineParam_comp_projectiveSpaceComparison (n : ℕ)
    (i : Fin (n + 1)) :
    ChartedSpace.locallyRingedSpaceMap
        (TauCeti.ComplexProjectiveSpace.affineParam i)
        (contMDiff_affineParam i) ≫
      projectiveSpaceComparison n =
    complexAffineSpaceComparison n ≫
      ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).toLRSHom := by
  have hAffCov : ∀ z : Fin n → ℂ,
      ∃ W : (Spec (.of (MvPolynomial (Fin n) ℂ))).affineOpens,
        ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm z).toScheme ∈ W.1 ∧
        ∀ s : Γ(Spec (.of (MvPolynomial (Fin n) ℂ)), W.1), ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
          (fun y : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
              (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
              (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous)).obj W.1 ↦
            ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm y.1).evalSection W.1
              (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s) := by
    intro z
    refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, fun s ↦ ?_⟩
    let P := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).hom s
    have heq :
        (fun y : (Opens.map (analytificationBaseHom (E := Fin n → ℂ)
            (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
            (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous)).obj ⊤ ↦
          ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm y.1).evalSection ⊤
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s) =
        fun y ↦ MvPolynomial.eval y.1 P := by
      ext y
      rw [Scheme.Analytification.evalSection_top]
      have hs : s = (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv P := by
        dsimp only [P]
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
      rw [hs, ← Spec.analytificationEquivAlgHom_apply,
        Spec.mvPolynomialAnalytificationHomeomorph_symm_apply, Equiv.apply_symm_apply,
        MvPolynomial.aeval_eq_eval]
    rw [heq]
    exact (contMDiff_mvPoly_eval n P).comp contMDiff_subtype_val
  rw [complexAffineSpaceComparison_eq_holomorphicToScheme n
    (contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ) _ _ hAffCov)]
  exact holomorphicToScheme_naturality
    (TauCeti.ComplexProjectiveSpace.affineParam i)
    (contMDiff_affineParam i)
    ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i)
    (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
    (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.continuous
    (contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ) _ _ hAffCov)
    (cpnToAnalytification n) (continuous_cpnToAnalytification n)
    (contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ) _ _
      (cpnToAnalytification_affine_cover n))
    (fun w ↦ cpnToAnalytification_affineParam n i w)

private lemma isIso_stalkSpecializes_of_eq {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X)
    {x y : X} (h : x = y) :
    IsIso (F.stalkSpecializes (specializes_of_eq h)) :=
  ⟨F.stalkSpecializes (specializes_of_eq h.symm),
    by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl],
    by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]⟩

/-- The stalk map of `ChartedSpace.locallyRingedSpaceMap (affineParam i)` is an isomorphism at
every point `w : Fin n → ℂ`. -/
theorem isIso_stalkMap_affineParam (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    IsIso ((ChartedSpace.locallyRingedSpaceMap
      (TauCeti.ComplexProjectiveSpace.affineParam i)
      (contMDiff_affineParam i)).stalkMap w) := by
  let U : Opens (TauCeti.ComplexProjectiveSpace n) :=
    ⟨TauCeti.ComplexProjectiveSpace.affineOpen i,
      TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i⟩
  let g : (Fin n → ℂ) → U := fun z ↦ ⟨TauCeti.ComplexProjectiveSpace.affineParam i z, by simp [U]⟩
  have hg : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff U g).mp (contMDiff_affineParam i)
  let h : U → (Fin n → ℂ) := fun q ↦ TauCeti.ComplexProjectiveSpace.affineChart i q.1
  have hh : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ h := fun q ↦
    ((TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart i ∞).contMDiffAt
      (U.2.mem_nhds q.2)).comp q contMDiff_subtype_val.contMDiffAt
  have hhg : h ∘ g = id := funext fun z ↦ funext fun j ↦ by simp [h, g]
  have hgh : g ∘ h = id := funext fun q ↦ Subtype.ext <| by
    change TauCeti.ComplexProjectiveSpace.affineParam i
      (TauCeti.ComplexProjectiveSpace.affineChart i q.1) = q.1
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q.1)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i q.2
  let eIso : holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) ≅
      holomorphicLocallyRingedSpace (Fin n → ℂ) U :=
    { hom := ChartedSpace.locallyRingedSpaceMap g hg
      inv := ChartedSpace.locallyRingedSpaceMap h hh
      hom_inv_id := by
        rw [← ChartedSpace.locallyRingedSpace_comp (IP := 𝓘(ℂ, Fin n → ℂ)) hg hh]
        have : ChartedSpace.locallyRingedSpaceMap (h ∘ g) (hh.comp hg) =
            ChartedSpace.locallyRingedSpaceMap id contMDiff_id := by
          congr 1
        exact this.trans (ChartedSpace.locallyRingedSpace_id _ _)
      inv_hom_id := by
        rw [← ChartedSpace.locallyRingedSpace_comp (IP := 𝓘(ℂ, Fin n → ℂ)) hh hg]
        have : ChartedSpace.locallyRingedSpaceMap (g ∘ h) (hg.comp hh) =
            ChartedSpace.locallyRingedSpaceMap id contMDiff_id := by
          congr 1
        exact this.trans (ChartedSpace.locallyRingedSpace_id _ _) }
  have hcomp :
      ChartedSpace.locallyRingedSpaceMap (TauCeti.ComplexProjectiveSpace.affineParam i)
          (contMDiff_affineParam i) =
        eIso.hom ≫ ChartedSpace.locallyRingedSpaceMap Subtype.val
          (contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (U := U)) :=
    ChartedSpace.locallyRingedSpace_comp (IP := 𝓘(ℂ, Fin n → ℂ)) hg contMDiff_subtype_val
  rw [LocallyRingedSpace.stalkMap_congr_hom _ _ hcomp, LocallyRingedSpace.stalkMap_comp]
  have : IsIso eIso.hom.toHom :=
    ⟨⟨eIso.inv.toHom,
      by change (eIso.hom ≫ eIso.inv).toHom = _; rw [eIso.hom_inv_id]; rfl,
      by change (eIso.inv ≫ eIso.hom).toHom = _; rw [eIso.inv_hom_id]; rfl⟩⟩
  have : IsIso (eIso.hom.stalkMap w) :=
    PresheafedSpace.stalkMap.isIso eIso.hom.toHom w
  have : IsIso ((ChartedSpace.locallyRingedSpaceMap Subtype.val
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (U := U))).stalkMap (eIso.hom.base w)) :=
    LocallyRingedSpace.IsOpenImmersion.stalk_iso _ (eIso.hom.base w)
  have hxy : (eIso.hom ≫ ChartedSpace.locallyRingedSpaceMap Subtype.val
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (U := U))).base w =
      (ChartedSpace.locallyRingedSpaceMap (TauCeti.ComplexProjectiveSpace.affineParam i)
        (contMDiff_affineParam i)).base w :=
    congrArg (fun φ : holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) ⟶
      holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) ↦ φ.base w)
      hcomp.symm
  have hspec : IsIso ((ChartedSpace.locallyRingedSpace 𝓘(ℂ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace n)).presheaf.stalkSpecializes (specializes_of_eq hxy)) :=
    isIso_stalkSpecializes_of_eq _ hxy
  have hcompIso : IsIso ((ChartedSpace.locallyRingedSpaceMap Subtype.val
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (U := U))).stalkMap (eIso.hom.base w) ≫
      eIso.hom.stalkMap w) := IsIso.comp_isIso
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hspec hcompIso

end ProjectiveSpaceComparison

/-! ### 3. Stalk flatness of affine and projective comparison morphisms -/

section StalkFlatness

open TauCeti.holomorphicStructureSheaf

private lemma ker_mvPolynomial_eval_eq_ofList (n : ℕ) (z : Fin n → ℂ) :
    RingHom.ker (MvPolynomial.eval z) =
      Ideal.ofList (List.ofFn fun i : Fin n ↦ MvPolynomial.X i - MvPolynomial.C (z i)) := by
  let L : List (MvPolynomial (Fin n) ℂ) :=
    List.ofFn fun i : Fin n ↦ MvPolynomial.X i - MvPolynomial.C (z i)
  refine le_antisymm ?_ ?_
  · intro P hP
    rw [RingHom.mem_ker] at hP
    have hsub : ∀ Q : MvPolynomial (Fin n) ℂ,
        Q - MvPolynomial.C (MvPolynomial.eval z Q) ∈ Ideal.ofList L := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.eval_C, sub_self]
        exact zero_mem _
      | add p q hp hq =>
        rw [map_add, map_add]
        have hEq : p + q - (MvPolynomial.C (MvPolynomial.eval z p) +
            MvPolynomial.C (MvPolynomial.eval z q)) =
            (p - MvPolynomial.C (MvPolynomial.eval z p)) +
              (q - MvPolynomial.C (MvPolynomial.eval z q)) := by ring
        rw [hEq]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, map_mul]
        have hEq : p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval z p) *
            MvPolynomial.C (z i) =
            (p - MvPolynomial.C (MvPolynomial.eval z p)) * MvPolynomial.X i +
              MvPolynomial.C (MvPolynomial.eval z p) * (MvPolynomial.X i - MvPolynomial.C (z i)) :=
          by ring
        rw [hEq]
        refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        rw [Ideal.ofList]
        exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hPsub := hsub P
    rw [hP, map_zero, sub_zero] at hPsub
    exact hPsub
  · rw [Ideal.ofList, Ideal.span_le]
    rintro _ hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    simp [RingHom.mem_ker]

private noncomputable def coordGerm (n : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z :=
  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.germ ⊤ z
    (Set.mem_univ z)
    ((smoothSectionsEquiv 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) ⊤).symm
      (mvPolynomialEvalSectionHom n (MvPolynomial.X i - MvPolynomial.C (z i))))

private lemma toFilterGerm_coordGerm (n : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    toFilterGerm 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) z (𝓝 z) le_rfl (coordGerm n z i) =
      ((fun w : Fin n → ℂ ↦ w i - z i) : Filter.Germ (𝓝 z) ℂ) := by
  dsimp only [coordGerm]
  refine toFilterGerm_germ le_rfl (Set.mem_univ z) _ (fun w : Fin n → ℂ ↦ w i - z i) fun y ↦ ?_
  change ((smoothSectionsEquiv 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) ⊤).symm
    (mvPolynomialEvalSectionHom n (MvPolynomial.X i - MvPolynomial.C (z i)))) y = _
  rw [smoothSectionsEquiv_symm_apply, mvPolynomialEvalSectionHom_apply]
  simp

private noncomputable def finSuccEquivProd (n : ℕ) :
    (Fin (n + 1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) where
  toFun w := (fun i : Fin n ↦ w i.succ, w 0)
  invFun p := Fin.cons p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := Prod.ext (funext fun _ ↦ rfl) rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0)
  continuous_invFun := continuous_pi fun j ↦
    Fin.cases continuous_snd (fun i ↦ (continuous_apply i).comp continuous_fst) j

private lemma isWeaklyRegular_coordGerms (n : ℕ) (z : Fin n → ℂ) :
    RingTheory.Sequence.IsWeaklyRegular
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z)
      (List.ofFn (coordGerm n z)) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | succ n ih =>
    let e := finSuccEquivProd n
    generalize ha : (e z).1 = a
    generalize hb : (e z).2 = b
    have hz : z = e.symm (a, b) := by
      rw [← ha, ← hb, e.symm_apply_apply]
    clear ha hb
    subst hz
    let φ :
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin (n + 1) → ℂ)
            (Fin (n + 1) → ℂ)).presheaf.stalk (e.symm (a, b)) ≃+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin n → ℂ) × ℂ)
            ((Fin n → ℂ) × ℂ)).presheaf.stalk (a, b) :=
      RingEquiv.ofBijective
        (stalkPullback (I := 𝓘(ℂ, (Fin n → ℂ) × ℂ)) (J := 𝓘(ℂ, Fin (n + 1) → ℂ))
          (f := e.symm) (a := (a, b))
          (Filter.Eventually.of_forall fun _ ↦ e.symm.contDiff.contMDiff.contMDiffAt))
        (e.symm.holomorphicStalkPullback_bijective (a, b))
    have hφ_eq (i : Fin (n + 1)) :
        toFilterGerm 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ) (a, b) (𝓝 (a, b)) le_rfl
          (φ (coordGerm (n + 1) (e.symm (a, b)) i)) =
        ((fun p : (Fin n → ℂ) × ℂ ↦ e.symm p i - e.symm (a, b) i) :
          Filter.Germ (𝓝 (a, b)) ℂ) := by
      change toFilterGerm _ _ (a, b) (𝓝 (a, b)) le_rfl
        (stalkPullback _ (coordGerm (n + 1) (e.symm (a, b)) i)) = _
      rw [toFilterGerm_stalkPullback, toFilterGerm_coordGerm, Filter.Germ.coe_compTendsto]
      rfl
    have hφ0 : φ (coordGerm (n + 1) (e.symm (a, b)) 0) = hyperplaneCoordinateGerm a b := by
      apply toFilterGerm_nhds_injective (a, b)
      rw [hφ_eq 0, OpenPartialHomeomorph.toFilterGerm_holomorphicLinearCoordinateGerm]
      refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun p ↦ ?_)
      rfl
    have hφ_succ (i : Fin n) :
        φ (coordGerm (n + 1) (e.symm (a, b)) i.succ) =
          stalkPrecomp 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ) Prod.fst
            contDiff_fst.contMDiff (a, b) (coordGerm n a i) := by
      apply toFilterGerm_nhds_injective (a, b)
      rw [hφ_eq i.succ, toFilterGerm_stalkPrecomp, toFilterGerm_coordGerm,
        Filter.Germ.coe_compTendsto]
      refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun p ↦ ?_)
      rfl
    have hlist :
        (List.ofFn (coordGerm (n + 1) (e.symm (a, b)))).map φ =
          hyperplaneCoordinateGerm a b ::
            List.ofFn (fun i : Fin n ↦ stalkPrecomp 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ)
              Prod.fst contDiff_fst.contMDiff (a, b) (coordGerm n a i)) := by
      rw [List.ofFn_succ, List.map_cons, hφ0, List.map_ofFn]
      congr 1
      rw [List.ofFn_inj]
      funext i
      exact hφ_succ i
    refine (φ.toAddEquiv.isWeaklyRegular_congr
      (bs := (List.ofFn (coordGerm (n + 1) (e.symm (a, b)))).map φ)
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ by
        change φ (r * x) = φ r * φ x; exact map_mul φ r x))).mpr ?_
    rw [hlist, RingTheory.Sequence.isWeaklyRegular_cons_iff']
    refine ⟨mul_right_injective₀ (hyperplaneCoordinateGerm_ne_zero a b), ?_⟩
    let S := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin n → ℂ) × ℂ)
      ((Fin n → ℂ) × ℂ)).presheaf.stalk (a, b)
    let I0 : Ideal S := Ideal.span {hyperplaneCoordinateGerm a b}
    let eQuot : QuotSMulTop (hyperplaneCoordinateGerm a b) S ≃+
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk a :=
      (Submodule.quotEquivOfEq _ I0 (by
        ext x
        rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
          smul_eq_mul, eq_comm])).toAddEquiv.trans
        (hyperplaneQuotientEquiv a b).toAddEquiv
    refine (eQuot.isWeaklyRegular_congr (bs := List.ofFn (coordGerm n a)) ?_).mpr (ih a)
    rw [List.forall₂_map_left_iff]
    change List.Forall₂ _
      (List.ofFn ((stalkPrecomp 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ) Prod.fst
        contDiff_fst.contMDiff (a, b)) ∘ coordGerm n a)) _
    rw [← List.map_ofFn, List.forall₂_map_left_iff, List.forall₂_same]
    intro c _ x
    induction x using Submodule.Quotient.induction_on with | _ s => ?_
    change hyperplaneQuotientEquiv a b
      (Ideal.Quotient.mk I0
        (stalkPrecomp 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ) Prod.fst
          contDiff_fst.contMDiff (a, b) c * s)) =
      c * hyperplaneQuotientEquiv a b (Ideal.Quotient.mk I0 s)
    rw [map_mul, map_mul, hyperplaneQuotientEquiv_mk, hyperplaneQuotientEquiv_mk,
      restrictHyperplane_stalkPrecomp_fst]

/-- Every stalk map of `complexAffineSpaceComparison n` is a flat ring homomorphism. -/
theorem flat_stalkMap_complexAffineSpaceComparison (n : ℕ) (z : Fin n → ℂ) :
    ((complexAffineSpaceComparison n).stalkMap z).hom.Flat := by
  let p : PrimeSpectrum (MvPolynomial (Fin n) ℂ) := (complexAffineSpaceComparison n).base z
  let toS : MvPolynomial (Fin n) ℂ →+* (Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p :=
    (StructureSheaf.toStalk (MvPolynomial (Fin n) ℂ) p).hom
  let f : (Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p →+*
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z :=
    ((complexAffineSpaceComparison n).stalkMap z).hom
  let _ : Algebra (MvPolynomial (Fin n) ℂ)
      ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p) := toS.toAlgebra
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p)
      p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (MvPolynomial (Fin n) ℂ) p
  have : IsNoetherianRing ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p) :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl
      ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p) inferInstance
  have : IsNoetherianRing
      ((holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z) :=
    TauCeti.holomorphicStructureSheaf.smoothStalkIsNoetherianRing
      (I := 𝓘(ℂ, Fin n → ℂ)) (X := Fin n → ℂ) z
  let xs : List (MvPolynomial (Fin n) ℂ) :=
    List.ofFn fun i : Fin n ↦ MvPolynomial.X i - MvPolynomial.C (z i)
  let rs : List ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p) := xs.map toS
  have hrs : Ideal.ofList rs =
      IsLocalRing.maximalIdeal ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p) := by
    have hmap : Ideal.ofList rs = Ideal.map toS (Ideal.ofList xs) := by
      simp only [rs, Ideal.ofList, Ideal.map_span]
      congr 1
      ext y
      simp
    rw [hmap, ← ker_mvPolynomial_eval_eq_ofList n z,
      ← complexAffineSpaceComparison_base_asIdeal n z]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal
      ((Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.stalk p)
  have hf_toS (P : MvPolynomial (Fin n) ℂ) : f (toS P) =
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.germ ⊤ z (Set.mem_univ z)
        (mvPolynomialEvalSectionHom n P) := by
    let R := CommRingCat.of (MvPolynomial (Fin n) ℂ)
    have htop : (complexAffineSpaceComparison n).base z ∈ (⊤ : Opens (Spec R)) := trivial
    have h1 : toS P = (Spec R).presheaf.germ ⊤ ((complexAffineSpaceComparison n).base z) htop
        ((Scheme.ΓSpecIso R).inv P) := by
      change (StructureSheaf.toStalk (MvPolynomial (Fin n) ℂ) p) P = _
      rw [StructureSheaf.toStalk]
      rfl
    have hcancel : (complexAffineSpaceComparison n).c.app (op ⊤) ((Scheme.ΓSpecIso R).inv P) =
        mvPolynomialEvalSectionHom n P := by
      rw [complexAffineSpaceComparison_c_app_top]
      change mvPolynomialEvalSectionHom n ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv P)) = _
      exact congrArg (mvPolynomialEvalSectionHom n)
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id P)
    rw [h1]
    change ((complexAffineSpaceComparison n).stalkMap z)
      ((Spec R).presheaf.germ ⊤ ((complexAffineSpaceComparison n).base z) htop
        ((Scheme.ΓSpecIso R).inv P)) = _
    rw [LocallyRingedSpace.stalkMap_germ_apply, hcancel]
    rfl
  let eSm :
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z ≃+*
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z :=
    (smoothStalkIso 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) z).commRingCatIsoToRingEquiv
  have hmap_eq : rs.map f = (List.ofFn (coordGerm n z)).map eSm := by
    rw [List.map_map, List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    dsimp only [Function.comp_apply]
    rw [hf_toS]
    symm
    change (smoothStalkIso 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) z).hom (coordGerm n z i) = _
    dsimp only [coordGerm]
    rw [smoothStalkIso_hom_germ, RingEquiv.apply_symm_apply]
    rfl
  have hreg : RingTheory.Sequence.IsWeaklyRegular
      ((holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk z)
      (rs.map f) := by
    rw [hmap_eq]
    exact (eSm.toAddEquiv.isWeaklyRegular_congr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ by
        change eSm (r * x) = eSm r * eSm x; exact map_mul eSm r x))).mp
      (isWeaklyRegular_coordGerms n z)
  exact RingHom.Flat.of_isWeaklyRegular_map f hrs hreg

/-- Every stalk map of `projectiveSpaceComparison n` is a flat ring homomorphism. -/
theorem flat_stalkMap_projectiveSpaceComparison (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    ((projectiveSpaceComparison n).stalkMap p).hom.Flat := by
  obtain ⟨i, hp⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
  set w : Fin n → ℂ := TauCeti.ComplexProjectiveSpace.affineChart i p
  have hp_eq : TauCeti.ComplexProjectiveSpace.affineParam i w = p := by
    dsimp only [w]
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i p)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hp
  let a := ChartedSpace.locallyRingedSpaceMap (TauCeti.ComplexProjectiveSpace.affineParam i)
    (contMDiff_affineParam i)
  let g : Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ projectiveSpace ℂ n :=
    (kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i
  have hcomm : a ≫ projectiveSpaceComparison n = complexAffineSpaceComparison n ≫ g.toLRSHom :=
    locallyRingedSpaceMap_affineParam_comp_projectiveSpaceComparison n i
  have hstalk := LocallyRingedSpace.stalkMap_congr_hom _ _ hcomm w
  rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at hstalk
  have haIso : IsIso (a.stalkMap w) := isIso_stalkMap_affineParam n i w
  have : IsOpenImmersion g := inferInstance
  have hgIso : IsIso (g.toLRSHom.stalkMap ((complexAffineSpaceComparison n).base w)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion g›).2 _
  have hxy : (complexAffineSpaceComparison n ≫ g.toLRSHom).base w =
      (a ≫ projectiveSpaceComparison n).base w :=
    congrArg (fun φ : holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) ⟶
      (projectiveSpace ℂ n).toLocallyRingedSpace ↦ φ.base w) hcomm.symm
  have hspecIso :
      IsIso ((projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hxy)) :=
    isIso_stalkSpecializes_of_eq _ hxy
  have hflatLHS :
      ((projectiveSpaceComparison n).stalkMap (a.base w) ≫ a.stalkMap w).hom.Flat := by
    rw [hstalk]
    exact RingHom.Flat.comp
      (RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp hspecIso))
      (RingHom.Flat.comp
        (RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp hgIso))
        (flat_stalkMap_complexAffineSpaceComparison n w))
  have hcomp_inv :
      ((projectiveSpaceComparison n).stalkMap (a.base w)).hom =
        (inv (a.stalkMap w)).hom.comp
          ((projectiveSpaceComparison n).stalkMap (a.base w) ≫ a.stalkMap w).hom := by
    rw [← CommRingCat.hom_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hflat_a : ((projectiveSpaceComparison n).stalkMap (a.base w)).hom.Flat := by
    rw [hcomp_inv]
    exact RingHom.Flat.comp hflatLHS
      (RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstanceAs (IsIso (inv (a.stalkMap w))))))
  have ha_base : a.base w = p := hp_eq
  rwa [ha_base] at hflat_a

end StalkFlatness

end AlgebraicGeometry.Kollar
