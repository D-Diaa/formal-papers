/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DifferentialBundle
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DifferentialObject

/-!
# Connections on Differential Bundles in Tangent Categories

This module formalizes **vertical connections**, **flatness**, **horizontal connections**, and
**full connections** on differential bundles in a tangent category `C`, together with the induced
fiberwise addition and universal lift on any differential bundle, morphisms of vertical connections,
bridges from affine connections on `tangentDifferentialBundle`, canonical flat connections on
`trivialDifferentialBundle`, and universe-polymorphic non-degenerate witnesses in
`AddCommGrpCat.{u}`, following Cockett–Cruttwell (2017, 2018), Lucyshyn-Wright (2018), and
MacAdam (Ch. 2, §2.6).

## Main declarations

* `CategoryTheory.TangentCategory.DifferentialBundle.add`,
  `CategoryTheory.TangentCategory.DifferentialBundle.mu`: the induced fiberwise addition
  `E.two ⟶ E.total` and universal lift `E.two ⟶ T.obj E.total` on any `DifferentialBundle C`.
* `CategoryTheory.TangentCategory.BundleVerticalConnection`,
  `CategoryTheory.TangentCategory.BundleVerticalConnection.IsFlat`,
  `CategoryTheory.TangentCategory.BundleVerticalConnection.Hom`: vertical connections
  `κ : T.obj E.total ⟶ E.total` on a differential bundle, their flatness predicate, structural
  identities (`zero_κ`, `map_zero_κ`, `κ_proj`, `κ_map_proj`), and connection-preserving morphisms.
* `CategoryTheory.TangentCategory.BundleHorizontalConnection`,
  `CategoryTheory.TangentCategory.BundleFullConnection`: horizontal connections
  `nabla : P ⟶ T.obj E.total` on a pullback `(P, fst, snd)` of `E.proj` and `p.app E.base`, and
  full connections pairing `vert` and `horiz` with `horiz_vert` and `decomp`.
* `CategoryTheory.AffineVerticalConnection.toBundleVerticalConnection`,
  `CategoryTheory.AffineHorizontalConnection.toBundleHorizontalConnection`,
  `CategoryTheory.AffineConnection.toBundleFullConnection`,
  `CategoryTheory.TangentCategory.trivialVerticalConnection`,
  `CategoryTheory.TangentCategory.trivialFullConnection`: bridges from affine connections on
  `tangentDifferentialBundle` and canonical flat connections on `trivialDifferentialBundle`.
* `CategoryTheory.intTangentVerticalConnection`,
  `CategoryTheory.intTangentFullConnection`,
  `CategoryTheory.intTangentFullConnection_nontrivial`,
  `CategoryTheory.not_liftMap_κ_proj_intTangentDifferentialBundle`:
  universe-polymorphic non-degenerate positive and negative sharpness witnesses in
  `AddCommGrpCat.{u}`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Connections and vertical structures in tangent
  categories*, Appl. Categ. Structures 25 (2017), 859–891.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* R. B. B. Lucyshyn-Wright, *On the geometric notion of connection and its expression in tangent
  categories*, Theory Appl. Categ. 33 (2018), 832–866.
* B. MacAdam, *Vector Bundles in Tangent Categories* (Ch. 2, §2.6: connections on a differential
  bundle).
-/

public section

universe v u

namespace CategoryTheory

open Limits

namespace TangentCategory

section InducedBundleOperations

variable {C : Type u} [Category.{v} C] [TangentCategory C]

private lemma differentialBundleAddPre_proj (E : DifferentialBundle C) :
    ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      TangentCategory.add.app E.total) ≫ p.app E.total = E.fst ≫ E.proj ≫ E.zero := by
  rw [Category.assoc, add_proj, IsPullback.lift_fst_assoc, Category.assoc, E.liftMap_proj]

private lemma differentialBundleAddPre_map_proj (E : DifferentialBundle C) :
    ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      TangentCategory.add.app E.total) ≫ T.map E.proj = E.fst ≫ E.proj ≫ zero.app E.base := by
  have hnat : TangentCategory.add.app E.total ≫ T.map E.proj =
      T₂.map E.proj ≫ TangentCategory.add.app E.base := by
    simpa only [Functor.id_map, Functor.id_obj] using (TangentCategory.add.naturality E.proj).symm
  have hadd : TangentCategory.add.app E.total ≫ T.map E.proj =
      (isPullback_T₂ E.base).lift (π₀.app E.total ≫ T.map E.proj)
          (π₁.app E.total ≫ T.map E.proj)
          (by rw [Category.assoc, p.naturality, ← Category.assoc, (isPullback_T₂ E.total).w,
            Category.assoc, ← p.naturality, Category.assoc]) ≫
        TangentCategory.add.app E.base := by
    rw [hnat, T₂_map_eq E.proj]
  have hzero : (isPullback_T₂ E.base).lift (zero.app E.base) (zero.app E.base)
        (by simp [zero_proj]) ≫
      TangentCategory.add.app E.base = zero.app E.base := by
    have hfac : (isPullback_T₂ E.base).lift (zero.app E.base) (zero.app E.base)
          (by simp [zero_proj]) =
        zero.app E.base ≫ (isPullback_T₂ E.base).lift (𝟙 (T.obj E.base))
          (p.app E.base ≫ zero.app E.base) (by simp [zero_proj]) := by
      apply (isPullback_T₂ E.base).hom_ext
      · simp
      · rw [IsPullback.lift_snd, Category.assoc, IsPullback.lift_snd]
        exact (zero_proj_assoc E.base (zero.app E.base)).symm
    rw [hfac, Category.assoc, add_zero_id, Category.comp_id]
  have hlift : (isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      (isPullback_T₂ E.base).lift (π₀.app E.total ≫ T.map E.proj)
        (π₁.app E.total ≫ T.map E.proj)
        (by rw [Category.assoc, p.naturality, ← Category.assoc, (isPullback_T₂ E.total).w,
          Category.assoc, ← p.naturality, Category.assoc]) =
      (E.fst ≫ E.proj) ≫ (isPullback_T₂ E.base).lift (zero.app E.base) (zero.app E.base)
        (by simp [zero_proj]) := by
    apply (isPullback_T₂ E.base).hom_ext
    · simp [E.liftMap_map_proj]
    · simp [E.liftMap_map_proj, E.isPullback_two.w_assoc]
  rw [Category.assoc, hadd, ← Category.assoc, hlift, Category.assoc, hzero, Category.assoc]

/-- Pullback-equality fork condition used to construct `DifferentialBundle.add`. -/
theorem DifferentialBundle.addPre_fork_eq (E : DifferentialBundle C) :
    ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      TangentCategory.add.app E.total) ≫ Lift.liftIdemp E.toLift =
    ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      TangentCategory.add.app E.total) ≫ Lift.freeIdemp E.toLift := by
  have hidemp : Lift.liftIdemp E.toLift = T.map E.proj ≫ T.map E.zero := by
    rw [Lift.liftIdemp_def, Lift.naturalIdempotent_app_f, ← E.proj_zero, T.map_comp]
  have hz : zero.app E.base ≫ T.map E.zero = E.zero ≫ zero.app E.total := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.zero).symm
  rw [hidemp, Lift.freeIdemp_eq, ← Category.assoc, differentialBundleAddPre_map_proj,
    Category.assoc, Category.assoc, hz, ← Category.assoc]
  have hproj : ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) ≫
      TangentCategory.add.app E.total) ≫ p.app E.total ≫ zero.app E.total =
      (E.fst ≫ E.proj ≫ E.zero) ≫ zero.app E.total := by
    rw [← Category.assoc, differentialBundleAddPre_proj]
  simpa only [Category.assoc] using hproj.symm

/-- The canonical induced fiberwise addition `E.two ⟶ E.total` on a differential bundle `E`. -/
@[expose]
noncomputable def DifferentialBundle.add (E : DifferentialBundle C) : E.two ⟶ E.total :=
  (Lift.isLimitNonSingularFork E.toLift).lift
    (Fork.ofι
      ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
          (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
            E.isPullback_two.w_assoc]) ≫
        TangentCategory.add.app E.total)
      (DifferentialBundle.addPre_fork_eq E))

/-- Post-composing `E.add` with `E.liftMap` recovers `(E.liftMap × E.liftMap) ≫ add.app E.total`.
-/
@[reassoc]
theorem DifferentialBundle.add_liftMap (E : DifferentialBundle C) :
    E.add ≫ E.liftMap =
      (isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
          (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
            E.isPullback_two.w_assoc]) ≫
        TangentCategory.add.app E.total :=
  (Lift.isLimitNonSingularFork E.toLift).fac
    (Fork.ofι
      ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
          (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
            E.isPullback_two.w_assoc]) ≫
        TangentCategory.add.app E.total)
      (DifferentialBundle.addPre_fork_eq E))
    WalkingParallelPair.zero

/-- Unfolding formula for `E.add` as the unique lift into the non-singular fork of `E.toLift`. -/
theorem DifferentialBundle.add_def (E : DifferentialBundle C) :
    E.add =
      (Lift.isLimitNonSingularFork E.toLift).lift
        (Fork.ofι
          ((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
              (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
                E.isPullback_two.w_assoc]) ≫
            TangentCategory.add.app E.total)
          (DifferentialBundle.addPre_fork_eq E)) := rfl

/-- Fiberwise addition `E.add` commutes with the bundle projection `E.proj`. -/
@[reassoc (attr := simp)]
theorem DifferentialBundle.add_proj (E : DifferentialBundle C) :
    E.add ≫ E.proj = E.fst ≫ E.proj := by
  have hp : E.liftMap ≫ p.app E.total ≫ E.proj = E.proj := by
    rw [E.liftMap_proj_assoc, E.zero_proj, Category.comp_id]
  calc
    E.add ≫ E.proj = (E.add ≫ E.liftMap) ≫ p.app E.total ≫ E.proj := by
          rw [Category.assoc, hp]
    _ = (((isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
          (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
            E.isPullback_two.w_assoc]) ≫
          TangentCategory.add.app E.total) ≫ p.app E.total) ≫ E.proj := by
          rw [E.add_liftMap]
          simp only [Category.assoc]
    _ = (E.fst ≫ E.proj ≫ E.zero) ≫ E.proj := by
          rw [differentialBundleAddPre_proj]
    _ = E.fst ≫ E.proj := by rw [Category.assoc, Category.assoc, E.zero_proj, Category.comp_id]

/-- Right unit law for the induced fiberwise addition `E.add` on `E.two`. -/
theorem DifferentialBundle.add_zero_id (E : DifferentialBundle C) :
    E.isPullback_two.lift (𝟙 E.total) (E.proj ≫ E.zero) (by simp [E.zero_proj]) ≫ E.add =
      𝟙 E.total := by
  have hmono : Mono E.liftMap := Lift.isMono_lift_of_isNonSingular E.toLift
  rw [← cancel_mono E.liftMap, Category.id_comp, Category.assoc, E.add_liftMap]
  have hlift : E.isPullback_two.lift (𝟙 E.total) (E.proj ≫ E.zero) (by simp [E.zero_proj]) ≫
      (isPullback_T₂ E.total).lift (E.fst ≫ E.liftMap) (E.snd ≫ E.liftMap)
        (by rw [Category.assoc, E.liftMap_proj, Category.assoc, E.liftMap_proj,
          E.isPullback_two.w_assoc]) =
      E.liftMap ≫ (isPullback_T₂ E.total).lift (𝟙 (T.obj E.total))
        (p.app E.total ≫ zero.app E.total) (by simp [zero_proj]) := by
    apply (isPullback_T₂ E.total).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst_assoc, Category.id_comp,
        Category.assoc, IsPullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc, Category.assoc,
        E.zero_liftMap, ← Category.assoc E.proj, E.proj_zero, Category.assoc, Category.assoc,
        IsPullback.lift_snd]
  rw [← Category.assoc, hlift, Category.assoc,
    TangentCategory.add_zero_id (C := C) E.total, Category.comp_id]

/-- The canonical universal lift `E.mu : E.two ⟶ T.obj E.total` on a differential bundle `E`,
defined by `(E.fst ≫ zero.app E.total, E.snd ≫ E.liftMap) ≫ T.map E.add`. -/
@[expose]
noncomputable def DifferentialBundle.mu (E : DifferentialBundle C) : E.two ⟶ T.obj E.total :=
  E.preserves_two_one.lift (E.fst ≫ zero.app E.total) (E.snd ≫ E.liftMap)
      (by
        have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
          simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
        rw [Category.assoc, hz, Category.assoc, E.liftMap_map_proj, ← Category.assoc,
          E.isPullback_two.w, Category.assoc]) ≫
    T.map E.add

theorem DifferentialBundle.mu_def (E : DifferentialBundle C) :
    E.mu = E.preserves_two_one.lift (E.fst ≫ zero.app E.total) (E.snd ≫ E.liftMap)
        (by
          have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
            simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
          rw [Category.assoc, hz, Category.assoc, E.liftMap_map_proj, ← Category.assoc,
            E.isPullback_two.w, Category.assoc]) ≫
      T.map E.add := rfl

/-- Projecting `E.mu` along `p.app E.total` yields `E.fst`. -/
@[reassoc (attr := simp)]
theorem DifferentialBundle.mu_proj (E : DifferentialBundle C) :
    E.mu ≫ p.app E.total = E.fst := by
  have hpadd : T.map E.add ≫ p.app E.total = p.app E.two ≫ E.add := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality E.add
  have hlift : E.preserves_two_one.lift (E.fst ≫ zero.app E.total) (E.snd ≫ E.liftMap)
        (by
          have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
            simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
          rw [Category.assoc, hz, Category.assoc, E.liftMap_map_proj, ← Category.assoc,
            E.isPullback_two.w, Category.assoc]) ≫
      p.app E.two =
      E.fst ≫ E.isPullback_two.lift (𝟙 E.total) (E.proj ≫ E.zero) (by simp [E.zero_proj]) := by
    apply E.isPullback_two.hom_ext
    · have hp0 : p.app E.two ≫ E.fst = T.map E.fst ≫ p.app E.total := by
        simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.fst).symm
      rw [Category.assoc, hp0, E.preserves_two_one.lift_fst_assoc, Category.assoc]
      simp
    · have hp1 : p.app E.two ≫ E.snd = T.map E.snd ≫ p.app E.total := by
        simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.snd).symm
      rw [Category.assoc, hp1, E.preserves_two_one.lift_snd_assoc, Category.assoc, E.liftMap_proj,
        Category.assoc, IsPullback.lift_snd, E.isPullback_two.w_assoc]
  rw [DifferentialBundle.mu_def, Category.assoc, hpadd, ← Category.assoc, hlift, Category.assoc,
    E.add_zero_id, Category.comp_id]

/-- Projecting `E.mu` along `T.map E.proj` yields `E.fst ≫ E.proj ≫ zero.app E.base`. -/
@[reassoc]
theorem DifferentialBundle.mu_map_proj (E : DifferentialBundle C) :
    E.mu ≫ T.map E.proj = E.fst ≫ E.proj ≫ zero.app E.base := by
  have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
  rw [DifferentialBundle.mu_def, Category.assoc, ← T.map_comp, E.add_proj, T.map_comp,
    E.preserves_two_one.lift_fst_assoc, Category.assoc, hz]

end InducedBundleOperations

section BundleVerticalConnectionSection

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A *vertical connection* on a differential bundle `E : DifferentialBundle C` is a retraction
`κ : T.obj E.total ⟶ E.total` of `E.liftMap` that is a lift morphism both from
`(T.obj E.total, ℓ.app E.total)` to `(E.total, E.liftMap)` and from
`(T.obj E.total, T.map E.liftMap ≫ c.app E.total)` to `(E.total, E.liftMap)`. -/
structure BundleVerticalConnection (E : DifferentialBundle C) : Type v where
  /-- The vertical descent morphism `T.obj E.total ⟶ E.total`. -/
  κ : T.obj E.total ⟶ E.total
  /-- `κ` is a retraction of `E.liftMap`. -/
  liftMap_κ : E.liftMap ≫ κ = 𝟙 E.total
  /-- Compatibility of `κ` with `ℓ.app E.total` and `E.liftMap`. -/
  ℓ_T_κ : ℓ.app E.total ≫ T.map κ = κ ≫ E.liftMap
  /-- Compatibility of `κ` with `T.map E.liftMap ≫ c.app E.total` and `E.liftMap`. -/
  T_liftMap_c_T_κ : T.map E.liftMap ≫ c.app E.total ≫ T.map κ = κ ≫ E.liftMap

namespace BundleVerticalConnection

attribute [reassoc (attr := simp)] liftMap_κ
attribute [reassoc] ℓ_T_κ T_liftMap_c_T_κ

section API

variable {E : DifferentialBundle C} (conn : BundleVerticalConnection E)

private lemma proj_zero_κ_eq_κ_proj_zero :
    p.app E.total ≫ zero.app E.total ≫ conn.κ = conn.κ ≫ E.proj ≫ E.zero := by
  have hp : T.map conn.κ ≫ p.app E.total = p.app (T.obj E.total) ≫ conn.κ := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality conn.κ
  rw [← Category.assoc, ← ℓ_proj_fst, Category.assoc, ← hp, ← Category.assoc, conn.ℓ_T_κ,
    Category.assoc, E.liftMap_proj]

private lemma map_proj_map_zero_κ_eq_κ_proj_zero :
    T.map E.proj ≫ T.map E.zero ≫ conn.κ = conn.κ ≫ E.proj ≫ E.zero := by
  have hp : p.app (T.obj E.total) ≫ conn.κ = T.map conn.κ ≫ p.app E.total := by
    simpa only [Functor.id_map, Functor.id_obj] using (p.naturality conn.κ).symm
  calc
    T.map E.proj ≫ T.map E.zero ≫ conn.κ
      = T.map (E.proj ≫ E.zero) ≫ conn.κ := by rw [T.map_comp_assoc]
    _ = T.map (E.liftMap ≫ p.app E.total) ≫ conn.κ := by rw [E.proj_zero]
    _ = T.map E.liftMap ≫ T.map (p.app E.total) ≫ conn.κ := by rw [T.map_comp_assoc]
    _ = T.map E.liftMap ≫ c.app E.total ≫ p.app (T.obj E.total) ≫ conn.κ := by
          rw [c_proj_snd_assoc]
    _ = (T.map E.liftMap ≫ c.app E.total ≫ T.map conn.κ) ≫ p.app E.total := by
          rw [hp, Category.assoc, Category.assoc]
    _ = conn.κ ≫ E.liftMap ≫ p.app E.total := by rw [conn.T_liftMap_c_T_κ, Category.assoc]
    _ = conn.κ ≫ E.proj ≫ E.zero := by rw [E.liftMap_proj]

/-- Pre-composing `conn.κ` with `zero.app E.total` yields `E.proj ≫ E.zero`. -/
@[reassoc]
theorem zero_κ : zero.app E.total ≫ conn.κ = E.proj ≫ E.zero := by
  have h12 := congrArg (zero.app E.total ≫ ·)
    ((proj_zero_κ_eq_κ_proj_zero conn).trans (map_proj_map_zero_κ_eq_κ_proj_zero conn).symm)
  have hzproj : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
  have hzzero : zero.app E.base ≫ T.map E.zero = E.zero ≫ zero.app E.total := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.zero).symm
  have hpz : zero.app E.total ≫ p.app E.total = 𝟙 E.total := by
    simpa only [Functor.id_obj] using zero_proj E.total
  have hlhs : zero.app E.total ≫ p.app E.total ≫ zero.app E.total ≫ conn.κ =
      zero.app E.total ≫ conn.κ := by
    dsimp only [Functor.id_obj]
    rw [← Category.assoc, hpz, Category.id_comp]
  have hrhs : zero.app E.total ≫ T.map E.proj ≫ T.map E.zero ≫ conn.κ =
      E.proj ≫ E.zero := by
    dsimp only [Functor.id_obj]
    rw [← Category.assoc, hzproj, Category.assoc, ← Category.assoc (zero.app E.base), hzzero,
      Category.assoc, ← E.zero_liftMap_assoc, conn.liftMap_κ, Category.comp_id]
  exact hlhs.symm.trans (h12.trans hrhs)

/-- Pre-composing `conn.κ` with `T.map E.zero` yields `p.app E.base ≫ E.zero`. -/
@[reassoc]
theorem map_zero_κ : T.map E.zero ≫ conn.κ = p.app E.base ≫ E.zero := by
  have heq : T.map E.proj ≫ T.map E.zero ≫ conn.κ =
      p.app E.total ≫ E.proj ≫ E.zero := by
    have h1 := map_proj_map_zero_κ_eq_κ_proj_zero conn
    have h2 := proj_zero_κ_eq_κ_proj_zero conn
    have hp : (p.app E.total ≫ zero.app E.total ≫ conn.κ : T.obj E.total ⟶ E.total) =
        p.app E.total ≫ E.proj ≫ E.zero :=
      congrArg (p.app E.total ≫ ·) conn.zero_κ
    exact h1.trans (h2.symm.trans hp)
  have hleft := congrArg (T.map E.zero ≫ ·) heq
  have hid : T.map E.zero ≫ T.map E.proj = 𝟙 (T.obj E.base) := by
    rw [← T.map_comp, E.zero_proj, T.map_id]
  have hpz : T.map E.zero ≫ p.app E.total = p.app E.base ≫ E.zero := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality E.zero
  calc
    T.map E.zero ≫ conn.κ
      = (T.map E.zero ≫ T.map E.proj) ≫ T.map E.zero ≫ conn.κ := by rw [hid, Category.id_comp]
    _ = T.map E.zero ≫ p.app E.total ≫ E.proj ≫ E.zero := by
          simpa only [Category.assoc] using hleft
    _ = (p.app E.base ≫ E.zero) ≫ E.proj ≫ E.zero := by rw [← Category.assoc, hpz]
    _ = p.app E.base ≫ (E.zero ≫ E.proj) ≫ E.zero := by simp only [Category.assoc]
    _ = p.app E.base ≫ E.zero := by
      dsimp only [Functor.id_obj]
      rw [E.zero_proj, Category.id_comp]

/-- Post-composing `conn.κ` with `E.proj` yields `p.app E.total ≫ E.proj`. -/
@[reassoc]
theorem κ_proj : conn.κ ≫ E.proj = p.app E.total ≫ E.proj := by
  have h1 : conn.κ ≫ E.proj ≫ E.zero = p.app E.total ≫ E.proj ≫ E.zero := by
    rw [← proj_zero_κ_eq_κ_proj_zero, conn.zero_κ]
  simpa only [Category.assoc, E.zero_proj, Category.comp_id] using congrArg (· ≫ E.proj) h1

/-- Post-composing `conn.κ` with `E.proj` also equals `T.map E.proj ≫ p.app E.base`. -/
@[reassoc]
theorem κ_map_proj : conn.κ ≫ E.proj = T.map E.proj ≫ p.app E.base := by
  have hp : T.map E.proj ≫ p.app E.base = p.app E.total ≫ E.proj := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality E.proj
  exact conn.κ_proj.trans hp.symm

/-- Compatibility condition for the universal lift appearing in the decomposition law of a full
bundle connection. -/
theorem vert_lift_cond :
    (p.app E.total ≫ zero.app E.total) ≫ T.map E.proj =
      (conn.κ ≫ E.liftMap) ≫ T.map E.proj := by
  have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
  rw [Category.assoc, hz, Category.assoc, E.liftMap_map_proj, conn.κ_proj_assoc]

/-- A vertical connection `conn` on `E` is *flat* when
`c.app E.total ≫ T.map conn.κ ≫ conn.κ = T.map conn.κ ≫ conn.κ`. -/
@[expose]
def IsFlat : Prop :=
  c.app E.total ≫ T.map conn.κ ≫ conn.κ = T.map conn.κ ≫ conn.κ

theorem isFlat_def :
    conn.IsFlat = (c.app E.total ≫ T.map conn.κ ≫ conn.κ = T.map conn.κ ≫ conn.κ) := rfl

theorem isFlat_iff :
    conn.IsFlat ↔ c.app E.total ≫ T.map conn.κ ≫ conn.κ = T.map conn.κ ≫ conn.κ := Iff.rfl

end API

/-- A morphism of vertical connections `(E, κE) ⟶ (F, κF)` is a differential bundle morphism
`φ : E ⟶ F` commuting with the vertical connections: `T.map φ.f ≫ κF.κ = κE.κ ≫ φ.f`. -/
@[ext]
structure Hom {E F : DifferentialBundle C} (κE : BundleVerticalConnection E)
    (κF : BundleVerticalConnection F) extends DifferentialBundle.Hom E F where
  /-- Compatibility of the underlying total-space morphism with `κE` and `κF`. -/
  κ_comm : T.map f ≫ κF.κ = κE.κ ≫ f

namespace Hom

attribute [reassoc (attr := simp)] κ_comm

/-- Extensionality for `BundleVerticalConnection.Hom` via the underlying differential bundle
morphism. -/
theorem ext_toHom {E F : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {φ ψ : Hom κE κF} (h : φ.toHom = ψ.toHom) : φ = ψ :=
  Hom.ext (congrArg PreDifferentialBundle.Hom.f h)

/-- Identity morphism on a vertical connection. -/
@[expose]
def id {E : DifferentialBundle C} (κE : BundleVerticalConnection E) : Hom κE κE where
  toHom := (𝟙 E : E ⟶ E)
  κ_comm := by
    change T.map (𝟙 E.total) ≫ κE.κ = κE.κ ≫ 𝟙 E.total
    rw [T.map_id, Category.id_comp, Category.comp_id]

theorem id_def {E : DifferentialBundle C} (κE : BundleVerticalConnection E) :
    Hom.id κE = { toHom := (𝟙 E : E ⟶ E), κ_comm := (Hom.id κE).κ_comm } := rfl

@[simp]
theorem id_toHom {E : DifferentialBundle C} (κE : BundleVerticalConnection E) :
    (Hom.id κE).toHom = (𝟙 E : E ⟶ E) := rfl

@[simp]
theorem id_f {E : DifferentialBundle C} (κE : BundleVerticalConnection E) :
    (Hom.id κE).f = 𝟙 E.total := rfl

/-- Composition of vertical connection morphisms. -/
@[expose]
def comp {E F G : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {κG : BundleVerticalConnection G}
    (φ : Hom κE κF) (ψ : Hom κF κG) : Hom κE κG where
  toHom := (φ.toHom ≫ ψ.toHom : E ⟶ G)
  κ_comm := by
    change T.map (φ.f ≫ ψ.f) ≫ κG.κ = κE.κ ≫ φ.f ≫ ψ.f
    rw [T.map_comp, Category.assoc, ψ.κ_comm, φ.κ_comm_assoc]

theorem comp_def {E F G : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {κG : BundleVerticalConnection G}
    (φ : Hom κE κF) (ψ : Hom κF κG) :
    Hom.comp φ ψ =
      { toHom := (φ.toHom ≫ ψ.toHom : E ⟶ G), κ_comm := (Hom.comp φ ψ).κ_comm } := rfl

@[simp]
theorem comp_toHom {E F G : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {κG : BundleVerticalConnection G}
    (φ : Hom κE κF) (ψ : Hom κF κG) :
    (Hom.comp φ ψ).toHom = (φ.toHom ≫ ψ.toHom : E ⟶ G) := rfl

@[simp]
theorem comp_f {E F G : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {κG : BundleVerticalConnection G}
    (φ : Hom κE κF) (ψ : Hom κF κG) :
    (Hom.comp φ ψ).f = φ.f ≫ ψ.f := rfl

theorem id_comp {E F : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} (φ : Hom κE κF) :
    Hom.comp (Hom.id κE) φ = φ :=
  Hom.ext (Category.id_comp φ.f)

theorem comp_id {E F : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} (φ : Hom κE κF) :
    Hom.comp φ (Hom.id κF) = φ :=
  Hom.ext (Category.comp_id φ.f)

theorem assoc {E F G H : DifferentialBundle C} {κE : BundleVerticalConnection E}
    {κF : BundleVerticalConnection F} {κG : BundleVerticalConnection G}
    {κH : BundleVerticalConnection H} (φ : Hom κE κF) (ψ : Hom κF κG) (χ : Hom κG κH) :
    Hom.comp (Hom.comp φ ψ) χ = Hom.comp φ (Hom.comp ψ χ) :=
  Hom.ext (Category.assoc φ.f ψ.f χ.f)

end Hom

end BundleVerticalConnection

end BundleVerticalConnectionSection

section HorizontalAndFullConnections

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A *horizontal connection* on a differential bundle `E : DifferentialBundle C` consists of a
`T`-pullback `(P, fst, snd)` of `E.proj` and `p.app E.base` together with a section
`nabla : P ⟶ T.obj E.total` of `(p.app E.total, T.map E.proj)` compatible with the two product
lifts `(E.liftMap × zero_{T E.base})` and `(zero_{E.total} × ℓ_{E.base})`. -/
structure BundleHorizontalConnection (E : DifferentialBundle C) : Type max u v where
  /-- The pullback object `E.total ×_{E.base} T.obj E.base`. -/
  P : C
  /-- The first pullback projection `P ⟶ E.total`. -/
  fst : P ⟶ E.total
  /-- The second pullback projection `P ⟶ T.obj E.base`. -/
  snd : P ⟶ T.obj E.base
  /-- Witness that `(P, fst, snd)` is a pullback of `E.proj` and `p.app E.base`. -/
  hp : IsPullback fst snd E.proj (p.app E.base)
  /-- Witness that `T` preserves the pullback square `hp`. -/
  hpT : IsPullback (T.map fst) (T.map snd) (T.map E.proj) (T.map (p.app E.base))
  /-- The horizontal lift morphism `P ⟶ T.obj E.total`. -/
  nabla : P ⟶ T.obj E.total
  /-- `nabla` projects along `p.app E.total` to `fst`. -/
  nabla_fst : nabla ≫ p.app E.total = fst
  /-- `nabla` projects along `T.map E.proj` to `snd`. -/
  nabla_snd : nabla ≫ T.map E.proj = snd
  /-- Lift-morphism compatibility of `nabla` with `(E.liftMap × zero_{T E.base})` and
  `T.map E.liftMap ≫ c.app E.total`. -/
  nabla_lift_fst :
    hpT.lift (fst ≫ E.liftMap) (snd ≫ zero.app (T.obj E.base))
        (by
          have hz : zero.app (T.obj E.base) ≫ T.map (p.app E.base) =
              p.app E.base ≫ zero.app E.base := by
            simpa only [Functor.id_map, Functor.id_obj] using
              (zero.naturality (p.app E.base)).symm
          rw [Category.assoc, E.liftMap_map_proj, Category.assoc, hz, ← Category.assoc, hp.w,
            Category.assoc]) ≫
      T.map nabla =
      nabla ≫ T.map E.liftMap ≫ c.app E.total
  /-- Lift-morphism compatibility of `nabla` with `(zero_{E.total} × ℓ_{E.base})` and
  `ℓ.app E.total`. -/
  nabla_lift_snd :
    hpT.lift (fst ≫ zero.app E.total) (snd ≫ ℓ.app E.base)
        (by
          have hz : zero.app E.total ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
            simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality E.proj).symm
          rw [Category.assoc, hz, Category.assoc, ℓ_proj E.base, ← Category.assoc, hp.w,
            Category.assoc]) ≫
      T.map nabla =
      nabla ≫ ℓ.app E.total

namespace BundleHorizontalConnection

attribute [reassoc (attr := simp)] nabla_fst nabla_snd
attribute [reassoc] nabla_lift_fst nabla_lift_snd

end BundleHorizontalConnection

namespace BundleFullConnection

/-- Projection compatibility ensuring that the vertical and horizontal summands in the
decomposition of `T E.total` lie in the same fiber over `p.app E.total`. -/
theorem decomp_cond {E : DifferentialBundle C} (vert : BundleVerticalConnection E)
    (horiz : BundleHorizontalConnection E) :
    (E.isPullback_two.lift (p.app E.total) vert.κ (vert.κ_proj).symm ≫ E.mu) ≫ p.app E.total =
      (horiz.hp.lift (p.app E.total) (T.map E.proj)
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.proj).symm) ≫
        horiz.nabla) ≫ p.app E.total := by
  rw [Category.assoc, E.mu_proj, IsPullback.lift_fst, Category.assoc, horiz.nabla_fst,
    IsPullback.lift_fst]

end BundleFullConnection

/-- A *full connection* on a differential bundle `E : DifferentialBundle C` pairs a vertical
connection `vert` and a horizontal connection `horiz` satisfying `horiz_vert` and the tangent
decomposition identity `decomp`. -/
structure BundleFullConnection (E : DifferentialBundle C) : Type max u v where
  /-- The vertical connection component `κ`. -/
  vert : BundleVerticalConnection E
  /-- The horizontal connection component `horiz`. -/
  horiz : BundleHorizontalConnection E
  /-- `horiz.nabla ≫ vert.κ` factors through the zero section as
  `horiz.fst ≫ E.proj ≫ E.zero`. -/
  horiz_vert : horiz.nabla ≫ vert.κ = horiz.fst ≫ E.proj ≫ E.zero
  /-- Decomposition of `T E.total` as the fiberwise sum of `E.mu(p, κ)` and `nabla(p, T q)`
  over `p.app E.total`. -/
  decomp :
    (isPullback_T₂ E.total).lift
      (E.isPullback_two.lift (p.app E.total) vert.κ (vert.κ_proj).symm ≫ E.mu)
      (horiz.hp.lift (p.app E.total) (T.map E.proj)
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.proj).symm) ≫
        horiz.nabla)
      (BundleFullConnection.decomp_cond vert horiz) ≫ add.app E.total =
        𝟙 (T.obj E.total)

namespace BundleFullConnection

attribute [reassoc] horiz_vert

/-- `conn.horiz.nabla ≫ conn.vert.κ` also equals `conn.horiz.snd ≫ p.app E.base ≫ E.zero`. -/
@[reassoc]
theorem horiz_vert_snd {E : DifferentialBundle C} (conn : BundleFullConnection E) :
    conn.horiz.nabla ≫ conn.vert.κ = conn.horiz.snd ≫ p.app E.base ≫ E.zero := by
  rw [conn.horiz_vert, ← Category.assoc, conn.horiz.hp.w, Category.assoc]

/-- Commuted decomposition identity `nabla(p, T q) +_p E.mu(p, κ) = 𝟙 (T E.total)`. -/
theorem decomp_comm {E : DifferentialBundle C} (conn : BundleFullConnection E) :
    (isPullback_T₂ E.total).lift
      (conn.horiz.hp.lift (p.app E.total) (T.map E.proj)
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.proj).symm) ≫
        conn.horiz.nabla)
      (E.isPullback_two.lift (p.app E.total) conn.vert.κ (conn.vert.κ_proj).symm ≫ E.mu)
      (BundleFullConnection.decomp_cond conn.vert conn.horiz).symm ≫ add.app E.total =
        𝟙 (T.obj E.total) := by
  have hswap :
      (isPullback_T₂ E.total).lift
        (conn.horiz.hp.lift (p.app E.total) (T.map E.proj)
          (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.proj).symm) ≫
          conn.horiz.nabla)
        (E.isPullback_two.lift (p.app E.total) conn.vert.κ (conn.vert.κ_proj).symm ≫ E.mu)
        (BundleFullConnection.decomp_cond conn.vert conn.horiz).symm =
      (isPullback_T₂ E.total).lift
        (E.isPullback_two.lift (p.app E.total) conn.vert.κ (conn.vert.κ_proj).symm ≫ E.mu)
        (conn.horiz.hp.lift (p.app E.total) (T.map E.proj)
          (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality E.proj).symm) ≫
          conn.horiz.nabla)
        (BundleFullConnection.decomp_cond conn.vert conn.horiz) ≫
      (isPullback_T₂ E.total).lift (π₁.app E.total) (π₀.app E.total)
        (isPullback_T₂ E.total).w.symm := by
    apply (isPullback_T₂ E.total).hom_ext <;> simp
  rw [hswap, Category.assoc, add_comm, conn.decomp]

end BundleFullConnection

end HorizontalAndFullConnections

end TangentCategory

section CanonicalConnections

open Limits TangentCategory

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- Package an `AffineVerticalConnection M` as a `BundleVerticalConnection` on
`tangentDifferentialBundle M`. -/
@[expose]
def AffineVerticalConnection.toBundleVerticalConnection {M : C}
    (conn : AffineVerticalConnection M) :
    BundleVerticalConnection (tangentDifferentialBundle M) where
  κ := conn.κ
  liftMap_κ := conn.ℓ_κ
  ℓ_T_κ := conn.ℓ_T_κ
  T_liftMap_c_T_κ := conn.T_ℓ_c_T_κ

theorem AffineVerticalConnection.toBundleVerticalConnection_def {M : C}
    (conn : AffineVerticalConnection M) :
    conn.toBundleVerticalConnection =
      { κ := conn.κ, liftMap_κ := conn.ℓ_κ, ℓ_T_κ := conn.ℓ_T_κ,
        T_liftMap_c_T_κ := conn.T_ℓ_c_T_κ } := rfl

@[simp]
theorem AffineVerticalConnection.toBundleVerticalConnection_κ {M : C}
    (conn : AffineVerticalConnection M) :
    conn.toBundleVerticalConnection.κ = conn.κ := rfl

/-- Package an `AffineHorizontalConnection M` as a `BundleHorizontalConnection` on
`tangentDifferentialBundle M`. -/
@[expose]
def AffineHorizontalConnection.toBundleHorizontalConnection {M : C}
    (conn : AffineHorizontalConnection M) :
    BundleHorizontalConnection (tangentDifferentialBundle M) where
  P := T₂.obj M
  fst := π₀.app M
  snd := π₁.app M
  hp := isPullback_T₂ M
  hpT := preserves_T₂_one M
  nabla := conn.nabla
  nabla_fst := conn.nabla_fst
  nabla_snd := conn.nabla_snd
  nabla_lift_fst := conn.nabla_lift_fst
  nabla_lift_snd := conn.nabla_lift_snd

theorem AffineHorizontalConnection.toBundleHorizontalConnection_def {M : C}
    (conn : AffineHorizontalConnection M) :
    conn.toBundleHorizontalConnection =
      { P := T₂.obj M, fst := π₀.app M, snd := π₁.app M, hp := isPullback_T₂ M,
        hpT := preserves_T₂_one M, nabla := conn.nabla, nabla_fst := conn.nabla_fst,
        nabla_snd := conn.nabla_snd, nabla_lift_fst := conn.nabla_lift_fst,
        nabla_lift_snd := conn.nabla_lift_snd } := rfl

@[simp]
theorem AffineHorizontalConnection.toBundleHorizontalConnection_P {M : C}
    (conn : AffineHorizontalConnection M) :
    conn.toBundleHorizontalConnection.P = T₂.obj M := rfl

@[simp]
theorem AffineHorizontalConnection.toBundleHorizontalConnection_fst {M : C}
    (conn : AffineHorizontalConnection M) :
    conn.toBundleHorizontalConnection.fst = π₀.app M := rfl

@[simp]
theorem AffineHorizontalConnection.toBundleHorizontalConnection_snd {M : C}
    (conn : AffineHorizontalConnection M) :
    conn.toBundleHorizontalConnection.snd = π₁.app M := rfl

@[simp]
theorem AffineHorizontalConnection.toBundleHorizontalConnection_nabla {M : C}
    (conn : AffineHorizontalConnection M) :
    conn.toBundleHorizontalConnection.nabla = conn.nabla := rfl

private lemma tangentDifferentialBundle_add_eq (M : C) :
    (tangentDifferentialBundle M).add = add.app M := by
  have hmono : Mono (ℓ.app M) :=
    Lift.isMono_lift_of_isNonSingular (tangentDifferentialBundle M).toLift
  have hgoal : (tangentDifferentialBundle M).add ≫ (tangentDifferentialBundle M).liftMap =
      (add.app M : (tangentDifferentialBundle M).two ⟶ (tangentDifferentialBundle M).total) ≫
        (tangentDifferentialBundle M).liftMap := by
    rw [DifferentialBundle.add_liftMap]
    change (isPullback_T₂ (T.obj M)).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ ℓ.app M) _ ≫
        add.app (T.obj M) =
      add.app M ≫ ℓ.app M
    have hcomp :
        ((isPullback_T₂ (T.obj M)).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ ℓ.app M)
            (by rw [Category.assoc, ℓ_proj_fst, Category.assoc, ℓ_proj_fst,
              (isPullback_T₂ M).w_assoc]) ≫
          add.app (T.obj M)) =
          add.app M ≫ ℓ.app M := by
      have h1 := add_ℓ_eq M
      have h2 : (add.app M ≫ ℓ.app M) ≫ c.app M =
          ((preserves_T₂_one M).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ ℓ.app M)
              (by rw [Category.assoc, ℓ_proj, ← Category.assoc, (isPullback_T₂ M).w,
                Category.assoc, ← ℓ_proj, Category.assoc]) ≫
            T.map (add.app M)) ≫ c.app M := congrArg (· ≫ c.app M) h1
      rw [Category.assoc, ℓ_c, Category.assoc, add_c] at h2
      have hlift :
          (isPullback_T₂ (T.obj M)).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ ℓ.app M)
              (by rw [Category.assoc, ℓ_proj_fst, Category.assoc, ℓ_proj_fst,
                (isPullback_T₂ M).w_assoc]) =
            (preserves_T₂_one M).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ ℓ.app M)
              (by rw [Category.assoc, ℓ_proj, ← Category.assoc, (isPullback_T₂ M).w,
                Category.assoc, ← ℓ_proj, Category.assoc]) ≫
              (isPullback_T₂ (T.obj M)).lift (T.map (π₀.app M) ≫ c.app M)
                (T.map (π₁.app M) ≫ c.app M)
                (by rw [Category.assoc, c_proj_snd, ← T.map_comp, (isPullback_T₂ M).w,
                  T.map_comp, ← c_proj_snd, Category.assoc]) := by
        apply (isPullback_T₂ (T.obj M)).hom_ext
        · rw [IsPullback.lift_fst, Category.assoc, IsPullback.lift_fst,
            (preserves_T₂_one M).lift_fst_assoc, Category.assoc, ℓ_c]
        · rw [IsPullback.lift_snd, Category.assoc, IsPullback.lift_snd,
            (preserves_T₂_one M).lift_snd_assoc, Category.assoc, ℓ_c]
      rw [hlift, Category.assoc]
      exact h2.symm
    exact hcomp
  exact (cancel_mono (ℓ.app M)).mp hgoal

private lemma tangentDifferentialBundle_mu_eq (M : C) :
    (tangentDifferentialBundle M).mu = μ M := by
  rw [DifferentialBundle.mu_def, μ_def]
  simp only [tangentDifferentialBundle_two, tangentDifferentialBundle_fst,
    tangentDifferentialBundle_snd, tangentDifferentialBundle_liftMap,
    tangentDifferentialBundle_add_eq]
  rfl

/-- Package an `AffineConnection M` as a `BundleFullConnection` on
`tangentDifferentialBundle M`. -/
@[expose]
def AffineConnection.toBundleFullConnection {M : C} (conn : AffineConnection M) :
    BundleFullConnection (tangentDifferentialBundle M) where
  vert := conn.vert.toBundleVerticalConnection
  horiz := conn.horiz.toBundleHorizontalConnection
  horiz_vert := conn.horiz_vert
  decomp := by
    have h := conn.decomp
    have hpre :
        (tangentDifferentialBundle M).isPullback_two.lift
            (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
            (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫
          (tangentDifferentialBundle M).preserves_two_one.lift
            ((tangentDifferentialBundle M).fst ≫ zero.app (tangentDifferentialBundle M).total)
            ((tangentDifferentialBundle M).snd ≫ (tangentDifferentialBundle M).liftMap)
            (by
              have hz : zero.app (tangentDifferentialBundle M).total ≫
                    T.map (tangentDifferentialBundle M).proj =
                  (tangentDifferentialBundle M).proj ≫
                    zero.app (tangentDifferentialBundle M).base := by
                simpa only [Functor.id_map, Functor.id_obj] using
                  (zero.naturality (tangentDifferentialBundle M).proj).symm
              rw [Category.assoc, hz, Category.assoc, DifferentialBundle.liftMap_map_proj,
                ← Category.assoc, (tangentDifferentialBundle M).isPullback_two.w,
                Category.assoc]) =
        (preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M))
            (conn.vert.κ ≫ ℓ.app M) conn.vert.vert_lift_cond := by
      apply (preserves_T₂_one M).hom_ext
      · refine (Category.assoc _ _ _).trans ?_
        have hlift1 :
            (tangentDifferentialBundle M).preserves_two_one.lift
                ((tangentDifferentialBundle M).fst ≫ zero.app (tangentDifferentialBundle M).total)
                ((tangentDifferentialBundle M).snd ≫ (tangentDifferentialBundle M).liftMap)
                (by
                  have hz : zero.app (tangentDifferentialBundle M).total ≫
                        T.map (tangentDifferentialBundle M).proj =
                      (tangentDifferentialBundle M).proj ≫
                        zero.app (tangentDifferentialBundle M).base := by
                    simpa only [Functor.id_map, Functor.id_obj] using
                      (zero.naturality (tangentDifferentialBundle M).proj).symm
                  rw [Category.assoc, hz, Category.assoc, DifferentialBundle.liftMap_map_proj,
                    ← Category.assoc, (tangentDifferentialBundle M).isPullback_two.w,
                    Category.assoc]) ≫
              T.map (π₀.app M) =
            π₀.app M ≫ zero.app (T.obj M) :=
          (tangentDifferentialBundle M).preserves_two_one.lift_fst _ _ _
        have hcomp1 :
            ((tangentDifferentialBundle M).isPullback_two.lift
                (p.app (tangentDifferentialBundle M).total)
                conn.vert.toBundleVerticalConnection.κ
                (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫
              (π₀.app M ≫ zero.app (T.obj M))) =
            (p.app (T.obj M) ≫ zero.app (T.obj M)) := by
          refine (Category.assoc _ _ _).symm.trans ?_
          have hf := (tangentDifferentialBundle M).isPullback_two.lift_fst
            (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
            (conn.vert.toBundleVerticalConnection.κ_proj).symm
          exact congrArg (· ≫ zero.app (T.obj M)) hf
        refine Eq.trans (congrArg ((tangentDifferentialBundle M).isPullback_two.lift
          (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
          (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫ ·) hlift1) ?_
        refine hcomp1.trans ?_
        exact ((preserves_T₂_one M).lift_fst _ _ _).symm
      · refine (Category.assoc _ _ _).trans ?_
        have hlift2 :
            (tangentDifferentialBundle M).preserves_two_one.lift
                ((tangentDifferentialBundle M).fst ≫ zero.app (tangentDifferentialBundle M).total)
                ((tangentDifferentialBundle M).snd ≫ (tangentDifferentialBundle M).liftMap)
                (by
                  have hz : zero.app (tangentDifferentialBundle M).total ≫
                        T.map (tangentDifferentialBundle M).proj =
                      (tangentDifferentialBundle M).proj ≫
                        zero.app (tangentDifferentialBundle M).base := by
                    simpa only [Functor.id_map, Functor.id_obj] using
                      (zero.naturality (tangentDifferentialBundle M).proj).symm
                  rw [Category.assoc, hz, Category.assoc, DifferentialBundle.liftMap_map_proj,
                    ← Category.assoc, (tangentDifferentialBundle M).isPullback_two.w,
                    Category.assoc]) ≫
              T.map (π₁.app M) =
            π₁.app M ≫ ℓ.app M :=
          (tangentDifferentialBundle M).preserves_two_one.lift_snd _ _ _
        have hcomp2 :
            ((tangentDifferentialBundle M).isPullback_two.lift
                (p.app (tangentDifferentialBundle M).total)
                conn.vert.toBundleVerticalConnection.κ
                (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫
              (π₁.app M ≫ ℓ.app M)) =
            (conn.vert.κ ≫ ℓ.app M) := by
          refine (Category.assoc _ _ _).symm.trans ?_
          have hs := (tangentDifferentialBundle M).isPullback_two.lift_snd
            (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
            (conn.vert.toBundleVerticalConnection.κ_proj).symm
          exact congrArg (· ≫ ℓ.app M) hs
        refine Eq.trans (congrArg ((tangentDifferentialBundle M).isPullback_two.lift
          (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
          (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫ ·) hlift2) ?_
        refine hcomp2.trans ?_
        exact ((preserves_T₂_one M).lift_snd _ _ _).symm
    have hmu :
        (tangentDifferentialBundle M).isPullback_two.lift
            (p.app (tangentDifferentialBundle M).total) conn.vert.toBundleVerticalConnection.κ
            (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫
          (tangentDifferentialBundle M).mu =
        (preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M))
            (conn.vert.κ ≫ ℓ.app M) conn.vert.vert_lift_cond ≫
          T.map (add.app M) := by
      rw [DifferentialBundle.mu_def, ← Category.assoc, hpre]
      congr 1
      exact congrArg T.map (tangentDifferentialBundle_add_eq M)
    have hhoriz :
        conn.horiz.toBundleHorizontalConnection.hp.lift
            (p.app (tangentDifferentialBundle M).total)
            (T.map (tangentDifferentialBundle M).proj)
            (by simpa only [Functor.id_map, Functor.id_obj] using
              (p.naturality (tangentDifferentialBundle M).proj).symm) ≫
          conn.horiz.toBundleHorizontalConnection.nabla =
        (isPullback_T₂ M).lift (p.app (T.obj M)) (T.map (p.app M))
            (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (p.app M)).symm) ≫
          conn.horiz.nabla := rfl
    have hlift_eq :
        (isPullback_T₂ (tangentDifferentialBundle M).total).lift
            ((tangentDifferentialBundle M).isPullback_two.lift
                (p.app (tangentDifferentialBundle M).total)
                conn.vert.toBundleVerticalConnection.κ
                (conn.vert.toBundleVerticalConnection.κ_proj).symm ≫
              (tangentDifferentialBundle M).mu)
            (conn.horiz.toBundleHorizontalConnection.hp.lift
                (p.app (tangentDifferentialBundle M).total)
                (T.map (tangentDifferentialBundle M).proj)
                (by simpa only [Functor.id_map, Functor.id_obj] using
                  (p.naturality (tangentDifferentialBundle M).proj).symm) ≫
              conn.horiz.toBundleHorizontalConnection.nabla)
            (BundleFullConnection.decomp_cond conn.vert.toBundleVerticalConnection
              conn.horiz.toBundleHorizontalConnection) =
        (isPullback_T₂ (T.obj M)).lift
            ((preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M))
                (conn.vert.κ ≫ ℓ.app M) conn.vert.vert_lift_cond ≫
              T.map (add.app M))
            ((isPullback_T₂ M).lift (p.app (T.obj M)) (T.map (p.app M))
                (by simpa only [Functor.id_map, Functor.id_obj] using
                  (p.naturality (p.app M)).symm) ≫
              conn.horiz.nabla)
            (AffineConnection.decomp_cond conn.vert conn.horiz) := by
      apply (isPullback_T₂ (T.obj M)).hom_ext
      · refine ((isPullback_T₂ (tangentDifferentialBundle M).total).lift_fst _ _ _).trans ?_
        refine hmu.trans ?_
        exact ((isPullback_T₂ (T.obj M)).lift_fst _ _ _).symm
      · refine ((isPullback_T₂ (tangentDifferentialBundle M).total).lift_snd _ _ _).trans ?_
        refine hhoriz.trans ?_
        exact ((isPullback_T₂ (T.obj M)).lift_snd _ _ _).symm
    exact Eq.trans (congrArg (· ≫ add.app (T.obj M)) hlift_eq) h

theorem AffineConnection.toBundleFullConnection_def {M : C} (conn : AffineConnection M) :
    conn.toBundleFullConnection =
      { vert := conn.vert.toBundleVerticalConnection,
        horiz := conn.horiz.toBundleHorizontalConnection,
        horiz_vert := conn.horiz_vert,
        decomp := conn.toBundleFullConnection.decomp } := rfl

@[simp]
theorem AffineConnection.toBundleFullConnection_vert {M : C} (conn : AffineConnection M) :
    conn.toBundleFullConnection.vert = conn.vert.toBundleVerticalConnection := rfl

@[simp]
theorem AffineConnection.toBundleFullConnection_horiz {M : C} (conn : AffineConnection M) :
    conn.toBundleFullConnection.horiz = conn.horiz.toBundleHorizontalConnection := rfl

namespace TangentCategory

/-- The canonical flat vertical connection `p.app X` on `trivialDifferentialBundle X`. -/
@[expose]
def trivialVerticalConnection (X : C) :
    BundleVerticalConnection (trivialDifferentialBundle X) where
  κ := p.app X
  liftMap_κ := zero_proj X
  ℓ_T_κ := ℓ_proj X
  T_liftMap_c_T_κ := by
    change T.map (zero.app X) ≫ c.app X ≫ T.map (p.app X) = p.app X ≫ zero.app X
    rw [← Category.assoc, map_zero_c X]
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality (p.app X)).symm

theorem trivialVerticalConnection_def (X : C) :
    trivialVerticalConnection X =
      { κ := p.app X, liftMap_κ := zero_proj X, ℓ_T_κ := ℓ_proj X,
        T_liftMap_c_T_κ := (trivialVerticalConnection X).T_liftMap_c_T_κ } := rfl

@[simp]
theorem trivialVerticalConnection_κ (X : C) :
    (trivialVerticalConnection X).κ = p.app X := rfl

/-- The canonical vertical connection on `trivialDifferentialBundle X` is flat. -/
theorem trivialVerticalConnection_isFlat (X : C) :
    (trivialVerticalConnection X).IsFlat := by
  rw [BundleVerticalConnection.isFlat_iff]
  change c.app X ≫ T.map (p.app X) ≫ p.app X = T.map (p.app X) ≫ p.app X
  rw [← Category.assoc, c_proj X]
  simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (p.app X)).symm

/-- Pullback witness for `T` applied to the pullback square of `trivialHorizontalConnection X`. -/
theorem trivialHorizontalConnection_hpT (X : C) :
    IsPullback (T.map (p.app X)) (T.map (𝟙 (T.obj X)))
      (T.map (trivialDifferentialBundle X).proj)
      (T.map (p.app (trivialDifferentialBundle X).base)) := by
  refine (IsPullback.of_id_snd (f := T.map (p.app X))).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- The canonical horizontal connection `𝟙 (T.obj X)` on `trivialDifferentialBundle X`. -/
@[expose]
def trivialHorizontalConnection (X : C) :
    BundleHorizontalConnection (trivialDifferentialBundle X) where
  P := T.obj X
  fst := p.app X
  snd := 𝟙 (T.obj X)
  hp := IsPullback.of_id_snd
  hpT := trivialHorizontalConnection_hpT X
  nabla := 𝟙 (T.obj X)
  nabla_fst := Category.id_comp (p.app X)
  nabla_snd := by simp
  nabla_lift_fst := by
    let u0 : T.obj X ⟶ T.obj (trivialDifferentialBundle X).total :=
      p.app X ≫ (trivialDifferentialBundle X).liftMap
    let v0 : T.obj X ⟶ T.obj (T.obj (trivialDifferentialBundle X).base) :=
      𝟙 (T.obj X) ≫ zero.app (T.obj (trivialDifferentialBundle X).base)
    have hw : u0 ≫ T.map (trivialDifferentialBundle X).proj =
        v0 ≫ T.map (p.app (trivialDifferentialBundle X).base) := by
      dsimp only [u0, v0, trivialDifferentialBundle_base, trivialDifferentialBundle_total,
        trivialDifferentialBundle_proj, trivialDifferentialBundle_liftMap]
      rw [Category.assoc, T.map_id, Category.comp_id, Category.id_comp]
      simpa only [Functor.id_map, Functor.id_obj] using zero.naturality (p.app X)
    have h1 := (trivialHorizontalConnection_hpT X).lift_snd u0 v0 hw
    have h2 : (trivialHorizontalConnection_hpT X).lift u0 v0 hw ≫ T.map (𝟙 (T.obj X)) =
        zero.app (T.obj X) :=
      h1.trans (Category.id_comp _)
    have h3 : (𝟙 (T.obj X) : T.obj X ⟶ T.obj X) ≫
          T.map (trivialDifferentialBundle X).liftMap ≫
            c.app (trivialDifferentialBundle X).total =
        zero.app (T.obj X) :=
      (Category.id_comp _).trans (map_zero_c X)
    exact h2.trans h3.symm
  nabla_lift_snd := by
    let u0 : T.obj X ⟶ T.obj (trivialDifferentialBundle X).total :=
      p.app X ≫ zero.app (trivialDifferentialBundle X).total
    let v0 : T.obj X ⟶ T.obj (T.obj (trivialDifferentialBundle X).base) :=
      𝟙 (T.obj X) ≫ ℓ.app (trivialDifferentialBundle X).base
    have hw : u0 ≫ T.map (trivialDifferentialBundle X).proj =
        v0 ≫ T.map (p.app (trivialDifferentialBundle X).base) := by
      dsimp only [u0, v0, trivialDifferentialBundle_base, trivialDifferentialBundle_total,
        trivialDifferentialBundle_proj]
      rw [Category.assoc, T.map_id, Category.comp_id, Category.id_comp, ℓ_proj]
    apply (trivialHorizontalConnection_hpT X).hom_ext
    · have hf := (trivialHorizontalConnection_hpT X).lift_fst u0 v0 hw
      have hid1 : T.map (𝟙 (T.obj X)) = 𝟙 (T.obj (T.obj X)) := T.map_id (T.obj X)
      have hcomm :
          (T.map (𝟙 (T.obj X)) ≫ T.map (p.app X) :
            T.obj (T.obj X) ⟶ T.obj (trivialDifferentialBundle X).total) =
          T.map (p.app X) := by
        exact (congrArg (· ≫ T.map (p.app X)) hid1).trans (Category.id_comp _)
      have hl :
          ((trivialHorizontalConnection_hpT X).lift u0 v0 hw ≫ T.map (𝟙 (T.obj X))) ≫
            T.map (p.app X) =
          p.app X ≫ zero.app X := by
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) hcomm).trans hf
      have hr :
          ((𝟙 (T.obj X) ≫ ℓ.app (trivialDifferentialBundle X).total) ≫ T.map (p.app X) :
            T.obj X ⟶ T.obj (trivialDifferentialBundle X).total) =
          p.app X ≫ zero.app X := by
        change (𝟙 (T.obj X) ≫ ℓ.app X) ≫ T.map (p.app X) = p.app X ≫ zero.app X
        rw [Category.id_comp, ℓ_proj]
      exact hl.trans hr.symm
    · have hs := (trivialHorizontalConnection_hpT X).lift_snd u0 v0 hw
      have hid1 : T.map (𝟙 (T.obj X)) = 𝟙 (T.obj (T.obj X)) := T.map_id (T.obj X)
      have hl :
          ((trivialHorizontalConnection_hpT X).lift u0 v0 hw ≫ T.map (𝟙 (T.obj X))) ≫
            T.map (𝟙 (T.obj X)) =
          ℓ.app X := by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((congrArg (· ≫ T.map (𝟙 (T.obj X))) hid1).trans
          (Category.id_comp _))).trans ?_
        exact hs.trans (Category.id_comp _)
      have hr :
          (𝟙 (T.obj X) ≫ ℓ.app (trivialDifferentialBundle X).total) ≫ T.map (𝟙 (T.obj X)) =
          ℓ.app X := by
        dsimp only [trivialDifferentialBundle_total]
        rw [Category.id_comp, T.map_id]
        exact Category.comp_id _
      exact hl.trans hr.symm

theorem trivialHorizontalConnection_def (X : C) :
    trivialHorizontalConnection X =
      { P := T.obj X, fst := p.app X, snd := 𝟙 (T.obj X), hp := IsPullback.of_id_snd,
        hpT := (trivialHorizontalConnection X).hpT, nabla := 𝟙 (T.obj X),
        nabla_fst := Category.id_comp (p.app X),
        nabla_snd := (trivialHorizontalConnection X).nabla_snd,
        nabla_lift_fst := (trivialHorizontalConnection X).nabla_lift_fst,
        nabla_lift_snd := (trivialHorizontalConnection X).nabla_lift_snd } := rfl

@[simp]
theorem trivialHorizontalConnection_P (X : C) :
    (trivialHorizontalConnection X).P = T.obj X := rfl

@[simp]
theorem trivialHorizontalConnection_fst (X : C) :
    (trivialHorizontalConnection X).fst = p.app X := rfl

@[simp]
theorem trivialHorizontalConnection_snd (X : C) :
    (trivialHorizontalConnection X).snd = 𝟙 (T.obj X) := rfl

@[simp]
theorem trivialHorizontalConnection_nabla (X : C) :
    (trivialHorizontalConnection X).nabla = 𝟙 (T.obj X) := rfl

private lemma trivialDifferentialBundle_add_eq (X : C) :
    (trivialDifferentialBundle X).add = 𝟙 X := by
  have hmono : Mono (zero.app X) :=
    Lift.isMono_lift_of_isNonSingular (trivialDifferentialBundle X).toLift
  have hgoal : (trivialDifferentialBundle X).add ≫ (trivialDifferentialBundle X).liftMap =
      (𝟙 X : (trivialDifferentialBundle X).two ⟶ (trivialDifferentialBundle X).total) ≫
        (trivialDifferentialBundle X).liftMap := by
    rw [DifferentialBundle.add_liftMap]
    simp only [trivialDifferentialBundle_total, trivialDifferentialBundle_two,
      trivialDifferentialBundle_fst, trivialDifferentialBundle_snd,
      trivialDifferentialBundle_liftMap]
    have hpre :
        (isPullback_T₂ X).lift (𝟙 X ≫ zero.app X) (𝟙 X ≫ zero.app X)
            (by simp [zero_proj]) =
          zero.app X ≫ (isPullback_T₂ X).lift (𝟙 (T.obj X)) (p.app X ≫ zero.app X)
            (by simp [zero_proj]) := by
      apply (isPullback_T₂ X).hom_ext
      · simp
      · simp [zero_proj_assoc]
    rw [hpre, Category.assoc, TangentCategory.add_zero_id (C := C) X,
      Category.comp_id, Category.id_comp]
  exact (cancel_mono (zero.app X)).mp hgoal

private lemma trivialDifferentialBundle_mu_eq (X : C) :
    (trivialDifferentialBundle X).mu = zero.app X := by
  have hlift :
      (trivialDifferentialBundle X).preserves_two_one.lift
          ((trivialDifferentialBundle X).fst ≫ zero.app (trivialDifferentialBundle X).total)
          ((trivialDifferentialBundle X).snd ≫ (trivialDifferentialBundle X).liftMap)
          (by
            have hz : zero.app (trivialDifferentialBundle X).total ≫
                  T.map (trivialDifferentialBundle X).proj =
                (trivialDifferentialBundle X).proj ≫
                  zero.app (trivialDifferentialBundle X).base := by
              simpa only [Functor.id_map, Functor.id_obj] using
                (zero.naturality (trivialDifferentialBundle X).proj).symm
            rw [Category.assoc, hz, Category.assoc, DifferentialBundle.liftMap_map_proj,
              ← Category.assoc, (trivialDifferentialBundle X).isPullback_two.w, Category.assoc]) =
        (zero.app X : (trivialDifferentialBundle X).two ⟶ T.obj X) := by
    apply (trivialDifferentialBundle X).preserves_two_one.hom_ext
    · rw [IsPullback.lift_fst]
      simp
    · rw [IsPullback.lift_snd]
      simp
  rw [DifferentialBundle.mu_def, hlift, congrArg T.map (trivialDifferentialBundle_add_eq X)]
  change zero.app X ≫ T.map (𝟙 X) = zero.app X
  simp

/-- The canonical full connection on `trivialDifferentialBundle X`. -/
@[expose]
def trivialFullConnection (X : C) :
    BundleFullConnection (trivialDifferentialBundle X) where
  vert := trivialVerticalConnection X
  horiz := trivialHorizontalConnection X
  horiz_vert := by
    change (𝟙 (T.obj X) : T.obj X ⟶ T.obj X) ≫ (p.app X : T.obj X ⟶ X) =
      (p.app X : T.obj X ⟶ X) ≫ (𝟙 X : X ⟶ X) ≫ (𝟙 X : X ⟶ X)
    exact (Category.id_comp (p.app X)).trans
      ((Category.comp_id (p.app X)).symm.trans
        (congrArg (p.app X ≫ ·) (Category.comp_id (𝟙 X)).symm))
  decomp := by
    have h1 : (trivialDifferentialBundle X).isPullback_two.lift
          (p.app (trivialDifferentialBundle X).total) (trivialVerticalConnection X).κ
          ((trivialVerticalConnection X).κ_proj).symm =
        (p.app X : T.obj X ⟶ (trivialDifferentialBundle X).two) := by
      apply (trivialDifferentialBundle X).isPullback_two.hom_ext
      · refine ((trivialDifferentialBundle X).isPullback_two.lift_fst _ _ _).trans ?_
        exact (Category.comp_id (p.app X)).symm
      · refine ((trivialDifferentialBundle X).isPullback_two.lift_snd _ _ _).trans ?_
        exact (Category.comp_id (p.app X)).symm
    have h2 : (trivialHorizontalConnection X).hp.lift
          (p.app (trivialDifferentialBundle X).total) (T.map (trivialDifferentialBundle X).proj)
          (by simpa only [Functor.id_map, Functor.id_obj] using
            (p.naturality (trivialDifferentialBundle X).proj).symm) =
        (𝟙 (T.obj X) : T.obj (trivialDifferentialBundle X).total ⟶
          (trivialHorizontalConnection X).P) := by
      apply (trivialHorizontalConnection X).hp.hom_ext
      · refine ((trivialHorizontalConnection X).hp.lift_fst _ _ _).trans ?_
        exact (Category.id_comp (p.app X)).symm
      · refine ((trivialHorizontalConnection X).hp.lift_snd _ _ _).trans ?_
        exact (T.map_id X).trans (Category.id_comp (𝟙 (T.obj X))).symm
    have hlift : (isPullback_T₂ (trivialDifferentialBundle X).total).lift
          ((trivialDifferentialBundle X).isPullback_two.lift
              (p.app (trivialDifferentialBundle X).total) (trivialVerticalConnection X).κ
              ((trivialVerticalConnection X).κ_proj).symm ≫
            (trivialDifferentialBundle X).mu)
          ((trivialHorizontalConnection X).hp.lift
              (p.app (trivialDifferentialBundle X).total)
              (T.map (trivialDifferentialBundle X).proj)
              (by simpa only [Functor.id_map, Functor.id_obj] using
                (p.naturality (trivialDifferentialBundle X).proj).symm) ≫
            (trivialHorizontalConnection X).nabla)
          (BundleFullConnection.decomp_cond (trivialVerticalConnection X)
            (trivialHorizontalConnection X)) =
        (isPullback_T₂ (trivialDifferentialBundle X).total).lift
            (𝟙 (T.obj (trivialDifferentialBundle X).total))
            (p.app (trivialDifferentialBundle X).total ≫
              zero.app (trivialDifferentialBundle X).total)
            (by simp [zero_proj]) ≫
          (isPullback_T₂ (trivialDifferentialBundle X).total).lift
            (π₁.app (trivialDifferentialBundle X).total)
            (π₀.app (trivialDifferentialBundle X).total)
            (isPullback_T₂ (trivialDifferentialBundle X).total).w.symm := by
      apply (isPullback_T₂ (trivialDifferentialBundle X).total).hom_ext
      · rw [IsPullback.lift_fst, h1, Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd]
        simp [trivialDifferentialBundle_total, trivialDifferentialBundle_mu_eq]
      · rw [IsPullback.lift_snd, h2, trivialHorizontalConnection_nabla, Category.assoc,
          IsPullback.lift_snd, IsPullback.lift_fst]
        simp [trivialDifferentialBundle_total]
    rw [hlift, Category.assoc, add_comm, TangentCategory.add_zero_id (C := C)]

theorem trivialFullConnection_def (X : C) :
    trivialFullConnection X =
      { vert := trivialVerticalConnection X, horiz := trivialHorizontalConnection X,
        horiz_vert := (trivialFullConnection X).horiz_vert,
        decomp := (trivialFullConnection X).decomp } := rfl

@[simp]
theorem trivialFullConnection_vert (X : C) :
    (trivialFullConnection X).vert = trivialVerticalConnection X := rfl

@[simp]
theorem trivialFullConnection_horiz (X : C) :
    (trivialFullConnection X).horiz = trivialHorizontalConnection X := rfl

end TangentCategory

end CanonicalConnections

section Witnesses

open MonoidalCategory CartesianMonoidalCategory TangentCategory

/-- Local tangent category instance on `AddCommGrpCat.{u}` for connection witnesses. -/
noncomputable local instance instTangentCategoryAddCommGrpConnWitness :
    TangentCategory AddCommGrpCat.{u} :=
  addCommGrpCatTangent.{u}

/-- Non-degenerate positive vertical connection witness on `intTangentDifferentialBundle.{u}`. -/
@[expose]
noncomputable def intTangentVerticalConnection :
    @BundleVerticalConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      intTangentDifferentialBundle.{u} :=
  @AffineVerticalConnection.toBundleVerticalConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))
    (@AffineVerticalConnection.ofPreadditive AddCommGrpCat.{u} _ _
      AddCommGrpCat.cartesianMonoidalCategory (AddCommGrpCat.of (ULift.{u} ℤ)))

theorem intTangentVerticalConnection_def :
    intTangentVerticalConnection.{u} =
      @AffineVerticalConnection.toBundleVerticalConnection AddCommGrpCat.{u} _
        addCommGrpCatTangent.{u} (AddCommGrpCat.of (ULift.{u} ℤ))
        (@AffineVerticalConnection.ofPreadditive AddCommGrpCat.{u} _ _
          AddCommGrpCat.cartesianMonoidalCategory (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

/-- Non-degenerate positive full connection witness on `intTangentDifferentialBundle.{u}`. -/
@[expose]
noncomputable def intTangentFullConnection :
    @BundleFullConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      intTangentDifferentialBundle.{u} :=
  @AffineConnection.toBundleFullConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))
    (addCommGrpCatAffineConnection.{u} (AddCommGrpCat.of (ULift.{u} ℤ)))

theorem intTangentFullConnection_def :
    intTangentFullConnection.{u} =
      @AffineConnection.toBundleFullConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ))
        (addCommGrpCatAffineConnection.{u} (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

@[simp]
theorem intTangentFullConnection_vert :
    intTangentFullConnection.{u}.vert = intTangentVerticalConnection.{u} := rfl

/-- `intTangentVerticalConnection.{u}` is flat. -/
theorem intTangentVerticalConnection_isFlat :
    intTangentVerticalConnection.{u}.IsFlat := by
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  rw [@BundleVerticalConnection.isFlat_iff AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    intTangentDifferentialBundle.{u}]
  let κ0 : (G ⊗ G) ⊗ (G ⊗ G) ⟶ (G ⊗ G) :=
    lift (fst (G ⊗ G) (G ⊗ G) ≫ fst G G) (snd (G ⊗ G) (G ⊗ G) ≫ snd G G)
  have hκ : intTangentVerticalConnection.{u}.κ = κ0 := rfl
  have hc : (@c AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app (G ⊗ G) =
      lift (lift (fst ((G ⊗ G) ⊗ (G ⊗ G)) ((G ⊗ G) ⊗ (G ⊗ G)) ≫ fst (G ⊗ G) (G ⊗ G))
          (snd ((G ⊗ G) ⊗ (G ⊗ G)) ((G ⊗ G) ⊗ (G ⊗ G)) ≫ fst (G ⊗ G) (G ⊗ G)))
        (lift (fst ((G ⊗ G) ⊗ (G ⊗ G)) ((G ⊗ G) ⊗ (G ⊗ G)) ≫ snd (G ⊗ G) (G ⊗ G))
          (snd ((G ⊗ G) ⊗ (G ⊗ G)) ((G ⊗ G) ⊗ (G ⊗ G)) ≫ snd (G ⊗ G) (G ⊗ G))) := rfl
  have hmap : (@T AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).map
      intTangentVerticalConnection.{u}.κ = κ0 ⊗ₘ κ0 := rfl
  have hcomp :
      (@c AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app (G ⊗ G) ≫ (κ0 ⊗ₘ κ0) ≫ κ0 =
        (κ0 ⊗ₘ κ0) ≫ κ0 := by
    apply hom_ext
    · rw [hc]
      simp [κ0, Category.assoc]
    · rw [hc]
      simp [κ0, Category.assoc]
  exact hcomp

/-- Combined non-degeneracy witness for `intTangentFullConnection`: the bundle projection is not an
isomorphism, `κ` differs from `p`, `nabla` differs from `μ`, and `κ` is flat. -/
theorem intTangentFullConnection_nontrivial :
    ¬ IsIso intTangentDifferentialBundle.{u}.proj ∧
      intTangentFullConnection.{u}.vert.κ ≠
        (@p AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
          intTangentDifferentialBundle.{u}.total ∧
      (intTangentFullConnection.{u}.horiz.nabla :
          (@T₂ AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (@T AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).obj
            ((@T AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).obj
              (AddCommGrpCat.of (ULift.{u} ℤ)))) ≠
        (@μ AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} (AddCommGrpCat.of (ULift.{u} ℤ))) ∧
      intTangentFullConnection.{u}.vert.IsFlat := by
  refine ⟨intTangentDifferentialBundle_not_isIso_proj.{u}, ?_, ?_,
    intTangentVerticalConnection_isFlat.{u}⟩
  · exact (addCommGrpCatDifferentialObject_nontrivial.{u}).2.2.1
  · exact (addCommGrpCatDifferentialObject_nontrivial.{u}).2.2.2

/-- Negative sharpness witness: on `intTangentDifferentialBundle.{u}`, the tangent projection
`p.app total` fails the retraction axiom `liftMap_κ`. -/
theorem not_liftMap_κ_proj_intTangentDifferentialBundle :
    intTangentDifferentialBundle.{u}.liftMap ≫
        (@p AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
          intTangentDifferentialBundle.{u}.total ≠
      𝟙 intTangentDifferentialBundle.{u}.total := by
  intro hret
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  have h1 : (ℓ.app G ≫ p.app (T.obj G) : G ⊗ G ⟶ G ⊗ G) = 𝟙 (G ⊗ G) := hret
  have h2 := congrArg (fun f : G ⊗ G ⟶ G ⊗ G ↦
    CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ f ≫ CartesianMonoidalCategory.snd G G) h1
  rw [Category.id_comp, CartesianMonoidalCategory.lift_snd] at h2
  have hℓ : (ℓ.app G ≫ p.app (T.obj G) : G ⊗ G ⟶ G ⊗ G) = p.app G ≫ zero.app G := ℓ_proj_fst G
  have h3 := congrArg (fun f : G ⊗ G ⟶ G ⊗ G ↦
    CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ f ≫ CartesianMonoidalCategory.snd G G) hℓ
  have h4 := h2.symm.trans h3
  have hp : (p.app G : G ⊗ G ⟶ G) = fst G G := rfl
  have hz : (zero.app G : G ⟶ G ⊗ G) = lift (𝟙 G) (0 : G ⟶ G) := rfl
  have hrhs : (lift (0 : G ⟶ G) (𝟙 G) ≫ ((p.app G : G ⊗ G ⟶ G) ≫
      (zero.app G : G ⟶ G ⊗ G)) ≫ snd G G) = (0 : G ⟶ G) := by
    rw [hp, hz]
    simp
  have h0 : (𝟙 G : G ⟶ G) = 0 := h4.trans hrhs
  exact one_ne_zero (congrArg (fun f : G ⟶ G ↦ ULift.down (f (ULift.up (1 : ℤ)))) h0)

end Witnesses

end CategoryTheory
