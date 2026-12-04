module

public import PaperLib.CategoryTheory.Groupoid.PartialCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Nerve

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Naturality of Action Category Maps, Simplicial Nerves, and Partial Categories

This module develops the coordinate bridge between `CategoryTheory.ActionCategory.map`,
`TauCeti.ActionGroupoid.nerveEquiv`, Mathlib's simplicial nerve `CategoryTheory.nerve`, and
single-sorted partial categories `CategoryTheory.PartialCategory.ofSmallCategory`.

All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.ActionNervePartialInterop.nerveCoordsMap`: action of an equivariant map on
  nerve coordinates `X × (Fin n → M) → Y × (Fin n → N)`.
* `CategoryTheory.ActionNervePartialInterop.actionCategory_map_nerveEquiv_natural`: naturality of
  `TauCeti.ActionGroupoid.nerveEquiv` with respect to `ActionCategory.map` and `nerveMap`.
* `CategoryTheory.ActionNervePartialInterop.nerveEquiv_δ_zero`,
  `CategoryTheory.ActionNervePartialInterop.nerveEquiv_δ_last`,
  `CategoryTheory.ActionNervePartialInterop.nerveEquiv_δ_inner`,
  `CategoryTheory.ActionNervePartialInterop.nerveEquiv_σ`: explicit simplicial face and
  degeneracy formulas in `nerveEquiv` coordinates for arbitrary monoid actions.
* `CategoryTheory.ActionNervePartialInterop.nerveEquiv_lowDegree_oneTwoSimplex_simp`: low-degree
  vertex, label, and face summary for `1`- and `2`-simplices.
* `CategoryTheory.ActionNervePartialInterop.faithful_actionCategory_map_of_injective`,
  `CategoryTheory.ActionNervePartialInterop.injective_mapComposableArrows_iff`,
  `CategoryTheory.ActionNervePartialInterop.injective_mapComposableArrows_zero_iff`,
  `CategoryTheory.ActionNervePartialInterop.injective_mapComposableArrows_succ_iff`,
  `CategoryTheory.ActionNervePartialInterop.full_map_nerve_oneSimplex_lift_iff`,
  `CategoryTheory.ActionNervePartialInterop.range_mapComposableArrows_inclusion_of_slice`,
  `CategoryTheory.ActionNervePartialInterop.singleObjFunctor_nerveEquiv`,
  `CategoryTheory.ActionNervePartialInterop.nerve_two_faces_partialCategory_comp`:
  faithfulness, injectivity on composable arrows, slice characterizations, fixed-point classifying
  nerves, and partial-category composition matching `(δ 2, δ 0, δ 1)`.
* `CategoryTheory.ActionNervePartialInterop.finiteCyclicAction_partialNerve_witness`: concrete
  `[Nontrivial]` cyclic action witness on orders `2` and `4` comparing slice fullness with a
  faithful non-full quotient action map.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.ActionNervePartialInterop

universe u v

section CoordsMap

section

variable {M N : Type*} [Monoid M] [Monoid N] {X Y : Type*} [MulAction M X] [MulAction N Y]

/-- Coordinate map `X × (Fin n → M) → Y × (Fin n → N)` induced by a monoid homomorphism
`φ : M →* N` and a `φ`-equivariant map `f : X →ₑ[φ] Y`. -/
@[expose] def nerveCoordsMap (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ) :
    X × (Fin n → M) → Y × (Fin n → N) :=
  fun p ↦ (f p.1, φ ∘ p.2)

theorem nerveCoordsMap_def (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ) :
    nerveCoordsMap φ f n = fun p ↦ (f p.1, φ ∘ p.2) :=
  rfl

@[simp, grind =]
theorem nerveCoordsMap_apply (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ) (p : X × (Fin n → M)) :
    nerveCoordsMap φ f n p = (f p.1, φ ∘ p.2) :=
  rfl

end

@[simp]
theorem nerveCoordsMap_id (M X : Type*) [Monoid M] [MulAction M X] (n : ℕ) :
    nerveCoordsMap (MonoidHom.id M) (MulActionHom.id M : X →[M] X) n = id :=
  rfl

theorem nerveCoordsMap_id_apply (M X : Type*) [Monoid M] [MulAction M X] (n : ℕ)
    (p : X × (Fin n → M)) :
    nerveCoordsMap (MonoidHom.id M) (MulActionHom.id M : X →[M] X) n p = p :=
  rfl

section

variable {M N : Type*} [Monoid M] [Monoid N] {X Y : Type*} [MulAction M X] [MulAction N Y]

theorem nerveCoordsMap_comp {P Z : Type*} [Monoid P] [MulAction P Z] (φ : M →* N)
    (f : X →ₑ[φ] Y) {ψ : N →* P} (g : Y →ₑ[ψ] Z) {χ : M →* P}
    [MonoidHom.CompTriple φ ψ χ] (n : ℕ) :
    nerveCoordsMap ψ g n ∘ nerveCoordsMap φ f n = nerveCoordsMap χ (g.comp f) n := by
  funext p
  exact _root_.Prod.ext rfl (funext fun k ↦ MonoidHom.CompTriple.comp_apply ‹_› (p.2 k))

theorem nerveCoordsMap_comp_apply {P Z : Type*} [Monoid P] [MulAction P Z] (φ : M →* N)
    (f : X →ₑ[φ] Y) {ψ : N →* P} (g : Y →ₑ[ψ] Z) {χ : M →* P}
    [MonoidHom.CompTriple φ ψ χ] (n : ℕ) (p : X × (Fin n → M)) :
    nerveCoordsMap ψ g n (nerveCoordsMap φ f n p) = nerveCoordsMap χ (g.comp f) n p :=
  congrFun (nerveCoordsMap_comp φ f g n) p

end

end CoordsMap

section Naturality

section

variable {M N : Type*} [Monoid M] [Monoid N] {X Y : Type*} [MulAction M X] [MulAction N Y]

/-- `TauCeti.ActionGroupoid.nerveEquiv` is natural with respect to `ActionCategory.map`: pushing a
string of composable arrows along `ActionCategory.map φ f` acts on coordinates by
`nerveCoordsMap φ f n`. -/
theorem actionCategory_map_nerveEquiv_natural (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ)
    (F : ComposableArrows (ActionCategory M X) n) :
    TauCeti.ActionGroupoid.nerveEquiv N Y n
        (((ActionCategory.map φ f).mapComposableArrows n).obj F) =
      nerveCoordsMap φ f n (TauCeti.ActionGroupoid.nerveEquiv M X n F) := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply,
    nerveCoordsMap_apply]
  refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
  · exact ActionCategory.back_map_obj φ f (F.obj 0)
  · exact ActionCategory.map_map_hom φ f (F.map (homOfLE k.castSucc_le_succ))

/-- Inverse-equivalence form of `actionCategory_map_nerveEquiv_natural`. -/
theorem actionCategory_map_nerveEquiv_symm_natural (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ)
    (p : X × (Fin n → M)) :
    ((ActionCategory.map φ f).mapComposableArrows n).obj
        ((TauCeti.ActionGroupoid.nerveEquiv M X n).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv N Y n).symm (nerveCoordsMap φ f n p) := by
  apply (TauCeti.ActionGroupoid.nerveEquiv N Y n).injective
  rw [actionCategory_map_nerveEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Compatibility of `mapComposableArrows` of `ActionCategory.map` with composition. -/
theorem mapComposableArrows_actionCategory_map_comp {P Z : Type*} [Monoid P] [MulAction P Z]
    (φ : M →* N) (f : X →ₑ[φ] Y) {ψ : N →* P} (g : Y →ₑ[ψ] Z) {χ : M →* P}
    [MonoidHom.CompTriple φ ψ χ] (n : ℕ) :
    (ActionCategory.map φ f).mapComposableArrows n ⋙
        (ActionCategory.map ψ g).mapComposableArrows n =
      (ActionCategory.map χ (g.comp f)).mapComposableArrows n := by
  rw [← ActionCategory.map_comp φ f g]
  rfl

end

/-- Compatibility of `mapComposableArrows` of `ActionCategory.map` with the identity map. -/
theorem mapComposableArrows_actionCategory_map_id (M X : Type*) [Monoid M] [MulAction M X]
    (n : ℕ) :
    ((ActionCategory.map (MonoidHom.id M) (MulActionHom.id M : X →[M] X)).mapComposableArrows n) =
      𝟭 _ := by
  rw [ActionCategory.map_id]
  rfl

section SimplicialSameUniverse

section

variable {M' N' : Type u} [Monoid M'] [Monoid N'] {X' Y' : Type v}
  [MulAction M' X'] [MulAction N' Y']

/-- Simplicial-set `nerveMap` naturality with `TauCeti.ActionGroupoid.nerveEquiv` at every
simplex degree `Δ`. -/
theorem nerveMap_actionCategory_map_nerveEquiv_natural (φ : M' →* N') (f : X' →ₑ[φ] Y')
    (Δ : SimplexCategoryᵒᵖ) (F : (nerve (ActionCategory M' X')).obj Δ) :
    TauCeti.ActionGroupoid.nerveEquiv N' Y' Δ.unop.len
        ((nerveMap (ActionCategory.map φ f)).app Δ F) =
      nerveCoordsMap φ f Δ.unop.len (TauCeti.ActionGroupoid.nerveEquiv M' X' Δ.unop.len F) :=
  actionCategory_map_nerveEquiv_natural φ f Δ.unop.len F

/-- Simplicial-set `nerveMap` naturality on `(TauCeti.ActionGroupoid.nerveEquiv _ _ _).symm`. -/
theorem nerveMap_actionCategory_map_nerveEquiv_symm_natural (φ : M' →* N') (f : X' →ₑ[φ] Y')
    (n : ℕ) (p : X' × (Fin n → M')) :
    (nerveMap (ActionCategory.map φ f)).app (op ⦋n⦌)
        ((TauCeti.ActionGroupoid.nerveEquiv M' X' n).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv N' Y' n).symm (nerveCoordsMap φ f n p) :=
  actionCategory_map_nerveEquiv_symm_natural φ f n p

/-- `nerveMap` preserves composition of `ActionCategory.map`. -/
theorem nerveMap_actionCategory_map_comp {P' : Type u} {Z' : Type v} [Monoid P'] [MulAction P' Z']
    (φ : M' →* N') (f : X' →ₑ[φ] Y') {ψ : N' →* P'} (g : Y' →ₑ[ψ] Z') {χ : M' →* P'}
    [MonoidHom.CompTriple φ ψ χ] :
    nerveMap (ActionCategory.map φ f) ≫ nerveMap (ActionCategory.map ψ g) =
      nerveMap (ActionCategory.map χ (g.comp f)) := by
  ext Δ F
  let F' : ComposableArrows (ActionCategory M' X') Δ.unop.len := F
  exact congrArg (fun T ↦ T.obj F')
    (mapComposableArrows_actionCategory_map_comp φ f g Δ.unop.len)

end

/-- `nerveMap` sends the identity action category map to the identity morphism of nerves. -/
@[scoped simp]
theorem nerveMap_actionCategory_map_id (M' X' : Type*) [Monoid M'] [MulAction M' X'] :
    nerveMap (ActionCategory.map (MonoidHom.id M') (MulActionHom.id M' : X' →[M'] X')) =
      𝟙 (nerve (ActionCategory M' X')) := by
  ext Δ F
  change ((ActionCategory.map (MonoidHom.id M')
    (MulActionHom.id M' : X' →[M'] X')).mapComposableArrows Δ.unop.len).obj F = F
  rw [ActionCategory.map_id]
  rfl

end SimplicialSameUniverse

end Naturality

section FacesAndDegeneracies

variable {M X : Type*} [Monoid M] [MulAction M X]

private lemma hom_map_homOfLE_eq {m : ℕ} (F : ComposableArrows (ActionCategory M X) m)
    {a a' b b' : Fin (m + 1)} {hab : a ≤ b} {ha'b' : a' ≤ b'} (ha : a = a') (hb : b = b') :
    (F.map (homOfLE hab)).hom = (F.map (homOfLE ha'b')).hom := by
  subst ha hb
  rfl

/-- The `0`-th face map `δ 0` on `nerve (ActionCategory M X)` acts in `nerveEquiv` coordinates by
`(x₀, g) ↦ (g 0 • x₀, fun k ↦ g k.succ)`. -/
theorem nerveEquiv_δ_zero {n : ℕ} (F : ComposableArrows (ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n ((nerve (ActionCategory M X)).δ 0 F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 0 •
          (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        fun k : Fin n ↦ (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 k.succ) := by
  let G : ComposableArrows (ActionCategory M X) n := (nerve (ActionCategory M X)).δ 0 F
  change TauCeti.ActionGroupoid.nerveEquiv M X n G = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
  · change (F.obj 1).back = _
    rw [F.back_obj_eq_smul 1]
    rfl
  · rfl

/-- Coordinate form of `nerveEquiv_δ_zero` on `nerveEquiv.symm`. -/
@[scoped simp, scoped grind =]
theorem nerve_δ_zero_nerveEquiv_symm {n : ℕ} (p : X × (Fin (n + 1) → M)) :
    (nerve (ActionCategory M X)).δ 0 ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X n).symm (p.2 0 • p.1, fun k ↦ p.2 k.succ) := by
  apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
  rw [nerveEquiv_δ_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The last face map `δ (Fin.last (n + 1))` on `nerve (ActionCategory M X)` acts in `nerveEquiv`
coordinates by `(x₀, g) ↦ (x₀, fun k ↦ g k.castSucc)`. -/
theorem nerveEquiv_δ_last {n : ℕ} (F : ComposableArrows (ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        ((nerve (ActionCategory M X)).δ (Fin.last (n + 1)) F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        fun k : Fin n ↦ (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 k.castSucc) := by
  let G : ComposableArrows (ActionCategory M X) n :=
    (nerve (ActionCategory M X)).δ (Fin.last (n + 1)) F
  change TauCeti.ActionGroupoid.nerveEquiv M X n G = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
  · change (F.obj ((Fin.last (n + 1)).succAbove 0)).back = _
    rw [Fin.succAbove_last_apply, Fin.castSucc_zero]
  · change (F.map (homOfLE ((Fin.succAboveOrderEmb (Fin.last (n + 1))).monotone
      k.castSucc_le_succ))).hom = _
    exact hom_map_homOfLE_eq F (Fin.succAbove_last_apply k.castSucc)
      ((Fin.succAbove_last_apply k.succ).trans (Fin.castSucc_succ k))

/-- Coordinate form of `nerveEquiv_δ_last` on `nerveEquiv.symm`. -/
@[scoped simp, scoped grind =]
theorem nerve_δ_last_nerveEquiv_symm {n : ℕ} (p : X × (Fin (n + 1) → M)) :
    (nerve (ActionCategory M X)).δ (Fin.last (n + 1))
        ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X n).symm (p.1, fun k ↦ p.2 k.castSucc) := by
  apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
  rw [nerveEquiv_δ_last, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Inner face maps `δ i.succ.castSucc` (`i : Fin n`) on `nerve (ActionCategory M X)` preserve the
base vertex `x₀` and compose the adjacent labels `g i.succ * g i.castSucc` at position `i`. -/
theorem nerveEquiv_δ_inner {n : ℕ} (i : Fin n)
    (F : ComposableArrows (ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        ((nerve (ActionCategory M X)).δ i.succ.castSucc F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        fun k : Fin n ↦
          if k < i then (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 k.castSucc
          else if k = i then
            (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 i.succ *
              (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 i.castSucc
          else (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 k.succ) := by
  let G : ComposableArrows (ActionCategory M X) n :=
    (nerve (ActionCategory M X)).δ i.succ.castSucc F
  change TauCeti.ActionGroupoid.nerveEquiv M X n G = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
  · change (F.obj (i.succ.castSucc.succAbove 0)).back = _
    rw [Fin.succAbove_ne_zero_zero (Fin.castSucc_ne_zero_of_lt (Fin.succ_pos i))]
  · change (F.map (homOfLE ((Fin.succAboveOrderEmb i.succ.castSucc).monotone
      k.castSucc_le_succ))).hom = _
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte]
      have h0 : i.succ.castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_castSucc_of_lt i.succ k.castSucc (Fin.castSucc_lt_succ_iff.mpr hlt.le)
      have h1 : i.succ.castSucc.succAbove k.succ = k.castSucc.succ := by
        rw [Fin.succAbove_castSucc_of_lt i.succ k.succ (Fin.succ_lt_succ_iff.mpr hlt),
          Fin.castSucc_succ]
      exact hom_map_homOfLE_eq F h0 h1
    · simp only [lt_irrefl, ↓reduceIte]
      have h0 : k.succ.castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_castSucc_of_lt _ _ Fin.castSucc_lt_succ
      have h1 : k.succ.castSucc.succAbove k.succ = k.succ.succ :=
        Fin.succAbove_castSucc_of_le _ _ le_rfl
      have hcomp := ComposableArrows.hom_map_homOfLE_succ F (i := k.castSucc.castSucc) (k := k.succ)
        (Fin.castSucc_le_castSucc_iff.mpr k.castSucc_le_succ)
      refine (hom_map_homOfLE_eq F h0 h1
        (ha'b' := k.castSucc.castSucc_le_succ.trans k.succ.castSucc_le_succ)).trans ?_
      rw [hcomp]
    · simp only [Fin.not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
      have h0 : i.succ.castSucc.succAbove k.castSucc = k.succ.castSucc := by
        rw [Fin.succAbove_castSucc_of_le i.succ k.castSucc (Fin.succ_le_castSucc_iff.mpr hgt),
          Fin.castSucc_succ]
      have h1 : i.succ.castSucc.succAbove k.succ = k.succ.succ :=
        Fin.succAbove_castSucc_of_le i.succ k.succ (Fin.succ_le_succ_iff.mpr hgt.le)
      exact hom_map_homOfLE_eq F h0 h1

/-- Coordinate form of `nerveEquiv_δ_inner` on `nerveEquiv.symm`. -/
@[scoped simp, scoped grind =]
theorem nerve_δ_inner_nerveEquiv_symm {n : ℕ} (i : Fin n) (p : X × (Fin (n + 1) → M)) :
    (nerve (ActionCategory M X)).δ i.castSucc.succ
        ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X n).symm
        (p.1, fun k : Fin n ↦
          if k < i then p.2 k.castSucc
          else if k = i then p.2 i.succ * p.2 i.castSucc
          else p.2 k.succ) := by
  apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
  change TauCeti.ActionGroupoid.nerveEquiv M X n
      ((nerve (ActionCategory M X)).δ i.succ.castSucc
        ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).symm p)) = _
  rw [nerveEquiv_δ_inner, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The `j`-th degeneracy map `σ j` on `nerve (ActionCategory M X)` acts in `nerveEquiv`
coordinates by inserting `1 : M` at index `j`. -/
theorem nerveEquiv_σ {n : ℕ} (j : Fin (n + 1)) (F : ComposableArrows (ActionCategory M X) n) :
    TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) ((nerve (ActionCategory M X)).σ j F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X n F).1,
        Fin.insertNth j (1 : M) (TauCeti.ActionGroupoid.nerveEquiv M X n F).2) := by
  let G : ComposableArrows (ActionCategory M X) (n + 1) := (nerve (ActionCategory M X)).σ j F
  change TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) G = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
  · change (F.obj (j.predAbove 0)).back = _
    rw [Fin.predAbove_right_zero]
  · change (F.map (homOfLE ((Fin.predAboveOrderHom j).monotone' k.castSucc_le_succ))).hom = _
    dsimp only
    rcases Fin.eq_self_or_eq_succAbove j k with hkj | ⟨r, rfl⟩
    · rw [hkj, Fin.insertNth_apply_same]
      have heq := hom_map_homOfLE_eq F (Fin.predAbove_castSucc_self j) (Fin.predAbove_succ_self j)
        (hab := (Fin.predAboveOrderHom j).monotone' j.castSucc_le_succ) (ha'b' := le_refl j)
      exact heq.trans (ComposableArrows.hom_map_homOfLE_refl F j)
    · rw [Fin.insertNth_apply_succAbove]
      by_cases hr : r.castSucc < j
      · have h0 : j.predAbove (j.succAbove r).castSucc = r.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.predAbove_castSucc_of_le _ _ hr.le]
        have h1 : j.predAbove (j.succAbove r).succ = r.succ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hr]
          have hr' : r.castSucc.succ ≤ j.castSucc := by
            simpa [Fin.le_def, Fin.lt_def] using hr
          rw [Fin.predAbove_of_le_castSucc _ _ hr']
          rfl
        exact hom_map_homOfLE_eq F h0 h1
      · have hjr : j ≤ r.castSucc := Fin.not_lt.mp hr
        have h0 : j.predAbove (j.succAbove r).castSucc = r.castSucc := by
          rw [Fin.succAbove_of_le_castSucc _ _ hjr, Fin.castSucc_succ,
            Fin.predAbove_succ_of_le _ _ hjr]
        have h1 : j.predAbove (j.succAbove r).succ = r.succ := by
          rw [Fin.succAbove_of_le_castSucc _ _ hjr,
            Fin.predAbove_succ_of_le _ _ (hjr.trans r.castSucc_le_succ)]
        exact hom_map_homOfLE_eq F h0 h1

/-- Coordinate form of `nerveEquiv_σ` on `nerveEquiv.symm`. -/
@[scoped simp, scoped grind =]
theorem nerve_σ_nerveEquiv_symm {n : ℕ} (j : Fin (n + 1)) (p : X × (Fin n → M)) :
    (nerve (ActionCategory M X)).σ j ((TauCeti.ActionGroupoid.nerveEquiv M X n).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).symm
        (p.1, Fin.insertNth j (1 : M) p.2) := by
  apply (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)).injective
  rw [nerveEquiv_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end FacesAndDegeneracies

section CoordsCommutation

variable {M N : Type*} [Monoid M] [Monoid N] {X Y : Type*} [MulAction M X] [MulAction N Y]

/-- `nerveCoordsMap` commutes with the `0`-th face coordinate operation. -/
theorem nerveCoordsMap_δ_zero {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y) (x₀ : X)
    (g : Fin (n + 1) → M) :
    nerveCoordsMap φ f n (g 0 • x₀, fun k ↦ g k.succ) =
      ((φ ∘ g) 0 • f x₀, fun k ↦ (φ ∘ g) k.succ) :=
  _root_.Prod.ext (map_smulₛₗ f (g 0) x₀) rfl

/-- `nerveCoordsMap` commutes with the last face coordinate operation. -/
theorem nerveCoordsMap_δ_last {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y) (x₀ : X)
    (g : Fin (n + 1) → M) :
    nerveCoordsMap φ f n (x₀, fun k ↦ g k.castSucc) = (f x₀, fun k ↦ (φ ∘ g) k.castSucc) :=
  rfl

/-- `nerveCoordsMap` commutes with the inner face coordinate operation. -/
theorem nerveCoordsMap_δ_inner {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y) (i : Fin n) (x₀ : X)
    (g : Fin (n + 1) → M) :
    nerveCoordsMap φ f n
        (x₀, fun k : Fin n ↦
          if k < i then g k.castSucc
          else if k = i then g i.succ * g i.castSucc
          else g k.succ) =
      (f x₀, fun k : Fin n ↦
        if k < i then (φ ∘ g) k.castSucc
        else if k = i then (φ ∘ g) i.succ * (φ ∘ g) i.castSucc
        else (φ ∘ g) k.succ) := by
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  dsimp [Function.comp_apply]
  split_ifs with h1 h2
  · rfl
  · exact map_mul φ _ _
  · rfl

/-- `nerveCoordsMap` commutes with the degeneracy coordinate operation `Fin.insertNth j 1`. -/
theorem nerveCoordsMap_σ {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y) (j : Fin (n + 1)) (x₀ : X)
    (g : Fin n → M) :
    nerveCoordsMap φ f (n + 1) (x₀, Fin.insertNth j (1 : M) g) =
      (f x₀, Fin.insertNth j (1 : N) (φ ∘ g)) := by
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove j k with hkj | ⟨r, rfl⟩
  · simp [hkj, map_one]
  · simp

/-- `ActionCategory.map` commutes with face maps in `nerveEquiv` coordinates. -/
theorem actionCategory_map_nerveEquiv_δ_natural {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y)
    (i : Fin (n + 2)) (F : ComposableArrows (ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv N Y n
        (((ActionCategory.map φ f).mapComposableArrows n).obj
          ((nerve (ActionCategory M X)).δ i F)) =
      nerveCoordsMap φ f n
        (TauCeti.ActionGroupoid.nerveEquiv M X n ((nerve (ActionCategory M X)).δ i F)) :=
  actionCategory_map_nerveEquiv_natural φ f n _

/-- `ActionCategory.map` commutes with degeneracy maps in `nerveEquiv` coordinates. -/
theorem actionCategory_map_nerveEquiv_σ_natural {n : ℕ} (φ : M →* N) (f : X →ₑ[φ] Y)
    (j : Fin (n + 1)) (F : ComposableArrows (ActionCategory M X) n) :
    TauCeti.ActionGroupoid.nerveEquiv N Y (n + 1)
        (((ActionCategory.map φ f).mapComposableArrows (n + 1)).obj
          ((nerve (ActionCategory M X)).σ j F)) =
      nerveCoordsMap φ f (n + 1)
        (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) ((nerve (ActionCategory M X)).σ j F)) :=
  actionCategory_map_nerveEquiv_natural φ f (n + 1) _

end CoordsCommutation

section LowDegree

variable {M X : Type*} [Monoid M] [MulAction M X]

@[scoped grind =]
theorem nerveEquiv_zero_fst (F : ComposableArrows (ActionCategory M X) 0) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 0 F).1 = (F.obj 0).back := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem back_obj_zero_nerveEquiv_symm (p : X × (Fin 0 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 0).symm p).obj 0).back = p.1 := by
  simp

@[scoped simp, scoped grind =]
theorem nerveEquiv_symm_zero_eq_mk₀ (p : X × (Fin 0 → M)) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 0).symm p =
      ComposableArrows.mk₀ (ActionCategory.objEquiv M X p.1) := by
  apply ComposableArrows.ext_of_back_obj_zero_of_hom_map
  · simp; rfl
  · intro k; exact k.elim0

@[scoped grind =]
theorem nerveEquiv_one_fst (F : ComposableArrows (ActionCategory M X) 1) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 1 F).1 = (F.obj 0).back := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem nerveEquiv_one_snd (F : ComposableArrows (ActionCategory M X) 1) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 1 F).2 0 =
      (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).hom := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem back_obj_one_nerveEquiv_symm_zero (p : X × (Fin 1 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p).obj 0).back = p.1 := by
  simp

@[scoped grind =]
theorem back_obj_one_nerveEquiv_symm_one (p : X × (Fin 1 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p).obj 1).back = p.2 0 • p.1 := by
  rw [TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
  rfl

@[scoped simp, scoped grind =]
theorem hom_map_one_nerveEquiv_symm (p : X × (Fin 1 → M)) :
    ((((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))).hom : M) = p.2 0 :=
  TauCeti.ActionGroupoid.label_nerveEquiv_symm p 0

@[scoped grind =]
theorem nerveEquiv_symm_one_eq_mk₁ (p : X × (Fin 1 → M)) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p =
      ComposableArrows.mk₁
        (Functor.Elements.homMk (p.2 0) rfl :
          ActionCategory.objEquiv M X p.1 ⟶ ActionCategory.objEquiv M X (p.2 0 • p.1)) := by
  apply ComposableArrows.ext_of_back_obj_zero_of_hom_map
  · simp; rfl
  · intro k
    fin_cases k
    rw [TauCeti.ActionGroupoid.label_nerveEquiv_symm]
    rfl

@[scoped grind =]
theorem nerveEquiv_two_fst (F : ComposableArrows (ActionCategory M X) 2) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).1 = (F.obj 0).back := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem nerveEquiv_two_snd_zero (F : ComposableArrows (ActionCategory M X) 2) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 0 =
      (F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).hom := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem nerveEquiv_two_snd_one (F : ComposableArrows (ActionCategory M X) 2) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 1 =
      (F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))).hom := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]

@[scoped grind =]
theorem back_obj_two_nerveEquiv_symm_zero (p : X × (Fin 2 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).obj 0).back = p.1 := by
  simp

@[scoped grind =]
theorem back_obj_two_nerveEquiv_symm_one (p : X × (Fin 2 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).obj 1).back = p.2 0 • p.1 := by
  rw [TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
  rfl

@[scoped grind =]
theorem back_obj_two_nerveEquiv_symm_two (p : X × (Fin 2 → M)) :
    (((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).obj 2).back = (p.2 1 * p.2 0) • p.1 := by
  rw [TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    Fin.partialProd_succ,
    show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
    Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
  rfl

@[scoped simp, scoped grind =]
theorem hom_map_two_zero_one (p : X × (Fin 2 → M)) :
    ((((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).map
      (homOfLE (by decide : (0 : Fin 3) ≤ 1))).hom : M) = p.2 0 :=
  TauCeti.ActionGroupoid.label_nerveEquiv_symm p 0

@[scoped simp, scoped grind =]
theorem hom_map_two_one_two (p : X × (Fin 2 → M)) :
    ((((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).map
      (homOfLE (by decide : (1 : Fin 3) ≤ 2))).hom : M) = p.2 1 :=
  TauCeti.ActionGroupoid.label_nerveEquiv_symm p 1

@[scoped simp, scoped grind =]
theorem hom_map_two_zero_two (p : X × (Fin 2 → M)) :
    ((((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p).map
      (homOfLE (by decide : (0 : Fin 3) ≤ 2))).hom : M) = p.2 1 * p.2 0 := by
  let F := (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p
  have h := ComposableArrows.hom_map_homOfLE_succ F (i := (0 : Fin 3)) (k := (1 : Fin 2))
    (by decide)
  simpa [F, hom_map_two_zero_one, hom_map_two_one_two] using h

@[scoped grind =]
theorem nerveEquiv_symm_two_eq_mk₂ (p : X × (Fin 2 → M)) :
    (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p =
      ComposableArrows.mk₂
        (Functor.Elements.homMk (p.2 0) rfl :
          ActionCategory.objEquiv M X p.1 ⟶ ActionCategory.objEquiv M X (p.2 0 • p.1))
        (Functor.Elements.homMk (p.2 1) (smul_smul (p.2 1) (p.2 0) p.1) :
          ActionCategory.objEquiv M X (p.2 0 • p.1) ⟶
            ActionCategory.objEquiv M X ((p.2 1 * p.2 0) • p.1)) := by
  apply ComposableArrows.ext_of_back_obj_zero_of_hom_map
  · simp; rfl
  · intro k
    fin_cases k <;> rw [TauCeti.ActionGroupoid.label_nerveEquiv_symm] <;> rfl

@[scoped grind =]
theorem nerve_δ_zero_two_nerveEquiv_symm (p : X × (Fin 2 → M)) :
    (nerve (ActionCategory M X)).δ 0 ((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (p.2 0 • p.1, fun _ ↦ p.2 1) := by
  rw [nerve_δ_zero_nerveEquiv_symm]
  congr 1
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; rfl

@[scoped simp, scoped grind =]
theorem nerve_δ_one_two_nerveEquiv_symm (p : X × (Fin 2 → M)) :
    (nerve (ActionCategory M X)).δ 1 ((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (p.1, fun _ ↦ p.2 1 * p.2 0) := by
  rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl, nerve_δ_inner_nerveEquiv_symm]
  congr 1
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; simp

@[scoped simp, scoped grind =]
theorem nerve_δ_two_two_nerveEquiv_symm (p : X × (Fin 2 → M)) :
    (nerve (ActionCategory M X)).δ 2 ((TauCeti.ActionGroupoid.nerveEquiv M X 2).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (p.1, fun _ ↦ p.2 0) := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, nerve_δ_last_nerveEquiv_symm]
  congr 1
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; rfl

@[scoped grind =]
theorem nerveEquiv_δ_zero_two (F : ComposableArrows (ActionCategory M X) 2) :
    TauCeti.ActionGroupoid.nerveEquiv M X 1 ((nerve (ActionCategory M X)).δ 0 F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 0 •
          (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).1,
        fun _ ↦ (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 1) := by
  rw [nerveEquiv_δ_zero]
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; rfl

@[scoped grind =]
theorem nerveEquiv_δ_one_two (F : ComposableArrows (ActionCategory M X) 2) :
    TauCeti.ActionGroupoid.nerveEquiv M X 1 ((nerve (ActionCategory M X)).δ 1 F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X 2 F).1,
        fun _ ↦ (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 1 *
          (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 0) := by
  have h := nerveEquiv_δ_inner (i := (0 : Fin 1)) F
  change TauCeti.ActionGroupoid.nerveEquiv M X 1 ((nerve (ActionCategory M X)).δ 1 F) = _
  rw [show (1 : Fin 3) = (0 : Fin 1).succ.castSucc from rfl, h]
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; simp

@[scoped grind =]
theorem nerveEquiv_δ_two_two (F : ComposableArrows (ActionCategory M X) 2) :
    TauCeti.ActionGroupoid.nerveEquiv M X 1 ((nerve (ActionCategory M X)).δ 2 F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X 2 F).1,
        fun _ ↦ (TauCeti.ActionGroupoid.nerveEquiv M X 2 F).2 0) := by
  have h := nerveEquiv_δ_last (n := 1) F
  change TauCeti.ActionGroupoid.nerveEquiv M X 1 ((nerve (ActionCategory M X)).δ 2 F) = _
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, h]
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; rfl

@[scoped grind =]
theorem nerve_σ_zero_zero_nerveEquiv_symm (p : X × (Fin 0 → M)) :
    (nerve (ActionCategory M X)).σ 0 ((TauCeti.ActionGroupoid.nerveEquiv M X 0).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (p.1, fun _ ↦ 1) := by
  rw [nerve_σ_nerveEquiv_symm]
  congr 1
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k; simp

@[scoped grind =]
theorem nerve_σ_zero_one_nerveEquiv_symm (p : X × (Fin 1 → M)) :
    (nerve (ActionCategory M X)).σ 0 ((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
        (p.1, fun k : Fin 2 ↦ match k with | 0 => 1 | 1 => p.2 0) := by
  rw [nerve_σ_nerveEquiv_symm]
  apply congrArg (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k
  · simp
  · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ M) 0 1 p.2 0

@[scoped grind =]
theorem nerve_σ_one_one_nerveEquiv_symm (p : X × (Fin 1 → M)) :
    (nerve (ActionCategory M X)).σ 1 ((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm p) =
      (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
        (p.1, fun k : Fin 2 ↦ match k with | 0 => p.2 0 | 1 => 1) := by
  rw [nerve_σ_nerveEquiv_symm]
  apply congrArg (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  fin_cases k
  · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ M) 1 1 p.2 0
  · simp

/-- Low-degree coordinate summary for `1`-simplices `(x₀, m₀)` and `2`-simplices `(x₀, m₀, m₁)`
in `nerve (ActionCategory M X)`, recording vertices, arrow labels, and the composite face `δ 1`
labelled by `m₁ * m₀`. -/
theorem nerveEquiv_lowDegree_oneTwoSimplex_simp (x₀ : X) (m₀ m₁ : M) :
    let s₁ := (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (x₀, fun _ ↦ m₀)
    let s₂ := (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
      (x₀, fun k : Fin 2 ↦ match k with | 0 => m₀ | 1 => m₁)
    (s₁.obj 0).back = x₀ ∧ (s₁.obj 1).back = m₀ • x₀ ∧
      ((s₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).hom : M) = m₀ ∧
      (s₂.obj 0).back = x₀ ∧ (s₂.obj 1).back = m₀ • x₀ ∧
      (s₂.obj 2).back = (m₁ * m₀) • x₀ ∧
      ((s₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).hom : M) = m₀ ∧
      ((s₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))).hom : M) = m₁ ∧
      ((s₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))).hom : M) = m₁ * m₀ ∧
      (nerve (ActionCategory M X)).δ 2 s₂ = s₁ ∧
      (nerve (ActionCategory M X)).δ 0 s₂ =
        (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (m₀ • x₀, fun _ ↦ m₁) ∧
      (nerve (ActionCategory M X)).δ 1 s₂ =
        (TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (x₀, fun _ ↦ m₁ * m₀) := by
  refine ⟨by simp, by rw [back_obj_one_nerveEquiv_symm_one], by simp,
    by simp, by rw [back_obj_two_nerveEquiv_symm_one],
    by rw [back_obj_two_nerveEquiv_symm_two],
    by simp, by simp, by simp,
    by rw [nerve_δ_two_two_nerveEquiv_symm],
    by rw [nerve_δ_zero_two_nerveEquiv_symm],
    by rw [nerve_δ_one_two_nerveEquiv_symm]⟩

end LowDegree

section FaithfulnessSlicesAndPartialCategory

section InjectivityAndSlices

variable {M N : Type*} [Monoid M] [Monoid N] {X Y : Type*} [MulAction M X] [MulAction N Y]

/-- Injectivity of `nerveCoordsMap φ f n`. -/
theorem injective_nerveCoordsMap_iff (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ) :
    Function.Injective (nerveCoordsMap φ f n) ↔
      Function.Injective f ∧ (n = 0 ∨ (Nonempty X → Function.Injective φ)) := by
  refine ⟨fun hinj ↦ ⟨fun x₁ x₂ hx ↦ ?_, ?_⟩, fun ⟨hf, hφ⟩ ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ hp ↦ ?_⟩
  · have h : nerveCoordsMap φ f n (x₁, fun _ ↦ 1) = nerveCoordsMap φ f n (x₂, fun _ ↦ 1) := by
      simp [nerveCoordsMap_apply, hx]
    exact congrArg _root_.Prod.fst (hinj h)
  · rcases n with - | n
    · exact Or.inl rfl
    · refine Or.inr fun ⟨x₀⟩ m₁ m₂ hm ↦ ?_
      have h : nerveCoordsMap φ f (n + 1) (x₀, fun _ ↦ m₁) =
          nerveCoordsMap φ f (n + 1) (x₀, fun _ ↦ m₂) :=
        _root_.Prod.ext rfl (funext fun _ ↦ hm)
      exact congrFun (congrArg _root_.Prod.snd (hinj h)) 0
  · simp only [nerveCoordsMap_apply, _root_.Prod.mk.injEq] at hp
    refine _root_.Prod.ext (hf hp.1) ?_
    rcases hφ with rfl | hφ
    · exact Subsingleton.elim _ _
    · ext k
      exact hφ ⟨x₁⟩ (congrFun hp.2 k)

/-- Injectivity of `((ActionCategory.map φ f).mapComposableArrows n).obj` in arbitrary universes. -/
theorem injective_mapComposableArrows_of_injective (φ : M →* N) (f : X →ₑ[φ] Y)
    (hφ : Function.Injective φ) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((ActionCategory.map φ f).mapComposableArrows n).obj := by
  intro F₁ F₂ hF
  apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
  have hinj : Function.Injective (nerveCoordsMap φ f n) :=
    (injective_nerveCoordsMap_iff φ f n).mpr ⟨hf, Or.inr fun _ ↦ hφ⟩
  apply hinj
  rw [← actionCategory_map_nerveEquiv_natural, ← actionCategory_map_nerveEquiv_natural, hF]

/-- Exact characterization of injectivity of `((ActionCategory.map φ f).mapComposableArrows n).obj`.
-/
theorem injective_mapComposableArrows_iff (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ) :
    Function.Injective ((ActionCategory.map φ f).mapComposableArrows n).obj ↔
      Function.Injective f ∧ (n = 0 ∨ (Nonempty X → Function.Injective φ)) := by
  rw [← injective_nerveCoordsMap_iff φ f n]
  refine ⟨fun hinj p₁ p₂ hp ↦ ?_, fun hinj F₁ F₂ hF ↦ ?_⟩
  · apply (TauCeti.ActionGroupoid.nerveEquiv M X n).symm.injective
    apply hinj
    apply (TauCeti.ActionGroupoid.nerveEquiv N Y n).injective
    rw [actionCategory_map_nerveEquiv_natural, actionCategory_map_nerveEquiv_natural,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp]
  · apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
    apply hinj
    rw [← actionCategory_map_nerveEquiv_natural, ← actionCategory_map_nerveEquiv_natural, hF]

/-- In degree `0`, `mapComposableArrows 0` is injective iff `f` is injective. -/
theorem injective_mapComposableArrows_zero_iff (φ : M →* N) (f : X →ₑ[φ] Y) :
    Function.Injective ((ActionCategory.map φ f).mapComposableArrows 0).obj ↔
      Function.Injective f := by
  simp [injective_mapComposableArrows_iff]

/-- On nonempty `X` and degree `n + 1`, `mapComposableArrows (n + 1)` is injective iff both
`f` and `φ` are injective. -/
theorem injective_mapComposableArrows_succ_iff [Nonempty X] (φ : M →* N) (f : X →ₑ[φ] Y)
    (n : ℕ) :
    Function.Injective ((ActionCategory.map φ f).mapComposableArrows (n + 1)).obj ↔
      Function.Injective f ∧ Function.Injective φ := by
  rw [injective_mapComposableArrows_iff]
  simp

/-- Fullness of `ActionCategory.map φ f` characterized by lifting `1`-simplices of `nerve` whose
endpoints lie in the image of `f`. -/
theorem full_map_nerve_oneSimplex_lift_iff (φ : M →* N) (f : X →ₑ[φ] Y) :
    (ActionCategory.map φ f).Full ↔
      ∀ (F : (nerve (ActionCategory N Y)).obj (op ⦋1⦌)) (x x' : X),
        (F.obj 0).back = f x → (F.obj 1).back = f x' →
          ∃ G : (nerve (ActionCategory M X)).obj (op ⦋1⦌),
            (G.obj 0).back = x ∧ (G.obj 1).back = x' ∧
              ((ActionCategory.map φ f).mapComposableArrows 1).obj G = F := by
  rw [ActionCategory.full_map_iff]
  refine ⟨fun h F x x' h₀ h₁ ↦ ?_, fun h x x' n hn ↦ ?_⟩
  · let F' : ComposableArrows (ActionCategory N Y) 1 := F
    let n : N := (TauCeti.ActionGroupoid.nerveEquiv N Y 1 F').2 0
    have hn : n • f x = f x' := by
      rw [← h₀, ← h₁, F'.back_obj_eq_smul 1]
      dsimp [n]
      rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
    obtain ⟨m, hm, hmx⟩ := h x x' n hn
    refine ⟨(TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (x, fun _ ↦ m), by simp,
      by rw [back_obj_one_nerveEquiv_symm_one]; exact hmx, ?_⟩
    apply (TauCeti.ActionGroupoid.nerveEquiv N Y 1).injective
    change TauCeti.ActionGroupoid.nerveEquiv N Y 1
        (((ActionCategory.map φ f).mapComposableArrows 1).obj
          ((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (x, fun _ ↦ m))) =
      TauCeti.ActionGroupoid.nerveEquiv N Y 1 F'
    rw [actionCategory_map_nerveEquiv_natural, Equiv.apply_symm_apply,
      TauCeti.ActionGroupoid.nerveEquiv_apply]
    refine _root_.Prod.ext h₀.symm (funext fun k ↦ ?_)
    fin_cases k
    refine hm.trans ?_
    dsimp [n]
    rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
  · let F := (TauCeti.ActionGroupoid.nerveEquiv N Y 1).symm (f x, fun _ ↦ n)
    have hF1 : (F.obj 1).back = f x' := by
      dsimp [F]
      rw [back_obj_one_nerveEquiv_symm_one]
      exact hn
    obtain ⟨G, hG₀, hG₁, hGF⟩ := h F x x' (by simp [F]) hF1
    let G' : ComposableArrows (ActionCategory M X) 1 := G
    refine ⟨(TauCeti.ActionGroupoid.nerveEquiv M X 1 G').2 0, ?_, ?_⟩
    · have hnat := congrArg (fun q ↦ q.2 0) (actionCategory_map_nerveEquiv_natural φ f 1 G')
      change (TauCeti.ActionGroupoid.nerveEquiv N Y 1
          (((ActionCategory.map φ f).mapComposableArrows 1).obj G')).2 0 =
        φ ((TauCeti.ActionGroupoid.nerveEquiv M X 1 G').2 0) at hnat
      rw [hGF] at hnat
      have hFn : (TauCeti.ActionGroupoid.nerveEquiv N Y 1 F).2 0 = n := by
        dsimp [F]
        rw [Equiv.apply_symm_apply]
      exact hnat.symm.trans hFn
    · rw [← hG₀, ← hG₁, G'.back_obj_eq_smul 1, TauCeti.ActionGroupoid.nerveEquiv_apply]

/-- Faithfulness and composable-arrow / `nerveMap` injectivity for `ActionCategory.map` when
`φ` (and `f`) are injective. -/
theorem faithful_actionCategory_map_of_injective {M₀ N₀ : Type u} [Monoid M₀] [Monoid N₀]
    {X₀ Y₀ : Type v} [MulAction M₀ X₀] [MulAction N₀ Y₀] (φ : M₀ →* N₀) (f : X₀ →ₑ[φ] Y₀)
    (hφ : Function.Injective φ) :
    (ActionCategory.map φ f).Faithful ∧
      (Function.Injective f →
        (∀ n : ℕ, Function.Injective ((ActionCategory.map φ f).mapComposableArrows n).obj) ∧
          ∀ Δ : SimplexCategoryᵒᵖ,
            Function.Injective ((nerveMap (ActionCategory.map φ f)).app Δ)) :=
  ⟨ActionCategory.faithful_map φ f hφ, fun hf ↦
    ⟨injective_mapComposableArrows_of_injective φ f hφ hf,
      fun Δ ↦ injective_mapComposableArrows_of_injective φ f hφ hf Δ.unop.len⟩⟩

/-- Image of `(ActionCategory.singleObjFunctor φ x hx).mapComposableArrows n` in `nerveEquiv`
coordinates. -/
@[scoped grind =]
theorem singleObjFunctor_nerveEquiv {K : Type*} [Monoid K] (φ : K →* M) (x : X)
    (hx : ∀ k, φ k • x = x) (n : ℕ) (F : ComposableArrows (SingleObj K) n) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        (((ActionCategory.singleObjFunctor φ x hx).mapComposableArrows n).obj F) =
      (x, fun k : Fin n ↦ φ (F.map (homOfLE k.castSucc_le_succ))) := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine _root_.Prod.ext rfl (funext fun k ↦ ?_)
  rfl

/-- Exact range of `((ActionCategory.singleObjFunctor φ x hx).mapComposableArrows n).obj`. -/
theorem range_mapComposableArrows_singleObjFunctor {K : Type*} [Monoid K] (φ : K →* M) (x : X)
    (hx : ∀ k, φ k • x = x) (n : ℕ) :
    Set.range ((ActionCategory.singleObjFunctor φ x hx).mapComposableArrows n).obj =
      {F | (F.obj 0).back = x ∧
        ∀ j : Fin n, (F.map (homOfLE j.castSucc_le_succ)).hom ∈ Set.range φ} := by
  ext F
  refine ⟨?_, fun ⟨hx₀, hφ⟩ ↦ ?_⟩
  · rintro ⟨G, rfl⟩
    refine ⟨rfl, fun j ↦ ⟨G.map (homOfLE j.castSucc_le_succ), rfl⟩⟩
  · choose k hk using hφ
    let G : ComposableArrows (SingleObj K) n :=
      ComposableArrows.mkOfObjOfMapSucc (fun _ ↦ SingleObj.star K) fun j ↦
        (k j : SingleObj.star K ⟶ SingleObj.star K)
    refine ⟨G, ?_⟩
    apply (TauCeti.ActionGroupoid.nerveEquiv M X n).injective
    rw [singleObjFunctor_nerveEquiv, TauCeti.ActionGroupoid.nerveEquiv_apply]
    refine _root_.Prod.ext hx₀.symm (funext fun j ↦ ?_)
    have hmap : G.map (homOfLE j.castSucc_le_succ) = k j :=
      ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ j.1 j.2
    exact (congrArg φ hmap).trans (hk j)

/-- Coordinate range of `ActionCategory.singleObjFunctor` under `nerveEquiv`. -/
theorem range_nerveEquiv_singleObjFunctor {K : Type*} [Monoid K] (φ : K →* M) (x : X)
    (hx : ∀ k, φ k • x = x) (n : ℕ) :
    TauCeti.ActionGroupoid.nerveEquiv M X n ''
        Set.range ((ActionCategory.singleObjFunctor φ x hx).mapComposableArrows n).obj =
      {p : X × (Fin n → M) | p.1 = x ∧ ∀ j : Fin n, p.2 j ∈ Set.range φ} := by
  ext p
  rw [Set.mem_image, range_mapComposableArrows_singleObjFunctor]
  refine ⟨?_, fun ⟨hp₁, hp₂⟩ ↦ ⟨(TauCeti.ActionGroupoid.nerveEquiv M X n).symm p, ?_, by simp⟩⟩
  · rintro ⟨F, ⟨hx₀, hφ⟩, rfl⟩
    rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
    exact ⟨hx₀, hφ⟩
  · refine ⟨by simp [hp₁], fun j ↦ ?_⟩
    simpa using hp₂ j

end InjectivityAndSlices

section SubgroupSlice

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {H : Subgroup G}
  (S : SubMulAction H X)

/-- General range of `(ActionCategory.inclusion S).mapComposableArrows n` on composable
`n`-simplices. -/
theorem range_mapComposableArrows_inclusion (n : ℕ) :
    Set.range ((ActionCategory.inclusion S).mapComposableArrows n).obj =
      {F | (F.obj 0).back ∈ S ∧
        ∀ k : Fin n, (F.map (homOfLE k.castSucc_le_succ)).hom ∈ H} := by
  ext F
  refine ⟨?_, fun ⟨h₀, hH⟩ ↦ ?_⟩
  · rintro ⟨F', rfl⟩
    refine ⟨?_, ?_⟩
    · simp
    · intro k
      simp
  · let p : S × (Fin n → H) :=
      (⟨(F.obj 0).back, h₀⟩, fun k ↦ ⟨(F.map (homOfLE k.castSucc_le_succ)).hom, hH k⟩)
    refine ⟨(TauCeti.ActionGroupoid.nerveEquiv H S n).symm p, ?_⟩
    apply (TauCeti.ActionGroupoid.nerveEquiv G X n).injective
    rw [ActionCategory.inclusion_eq_map, actionCategory_map_nerveEquiv_natural,
      Equiv.apply_symm_apply, nerveCoordsMap_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
    rfl

/-- For a slice `S` for `H` (`∀ g y, y ∈ S → g • y ∈ S → g ∈ H`), the `n`-simplices in the range
of `ActionCategory.inclusion S` are precisely those whose vertices all lie in `S`. -/
theorem range_mapComposableArrows_inclusion_of_slice
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) (n : ℕ) :
    Set.range ((ActionCategory.inclusion S).mapComposableArrows n).obj =
      {F | ∀ i : Fin (n + 1), (F.obj i).back ∈ S} := by
  rw [range_mapComposableArrows_inclusion S n]
  ext F
  refine ⟨fun ⟨h₀, hH⟩ i ↦ ?_, fun hF ↦ ⟨hF 0, fun k ↦ ?_⟩⟩
  · induction i using Fin.induction with
    | zero => exact h₀
    | succ k ih =>
      have hval : (F.map (homOfLE k.castSucc_le_succ)).hom • (F.obj k.castSucc).back =
          (F.obj k.succ).back :=
        (F.map (homOfLE k.castSucc_le_succ)).map_val
      rw [← hval]
      exact S.smul_mem ⟨_, hH k⟩ ih
  · have hval : (F.map (homOfLE k.castSucc_le_succ)).hom • (F.obj k.castSucc).back =
        (F.obj k.succ).back :=
      (F.map (homOfLE k.castSucc_le_succ)).map_val
    exact hS _ _ (hF k.castSucc) (hval ▸ hF k.succ)

/-- Coordinate version of `range_mapComposableArrows_inclusion_of_slice`. -/
theorem nerveEquiv_image_range_inclusion_of_slice
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) (n : ℕ) :
    TauCeti.ActionGroupoid.nerveEquiv G X n ''
        Set.range ((ActionCategory.inclusion S).mapComposableArrows n).obj =
      {p : X × (Fin n → G) | ∀ i : Fin (n + 1),
        (Fin.partialProd (fun k ↦ MulOpposite.op (p.2 k)) i).unop • p.1 ∈ S} := by
  ext p
  rw [Set.mem_image, range_mapComposableArrows_inclusion_of_slice S hS n]
  refine ⟨?_, fun hp ↦ ⟨(TauCeti.ActionGroupoid.nerveEquiv G X n).symm p, ?_, by simp⟩⟩
  · rintro ⟨F, hF, rfl⟩ i
    have hback : (((TauCeti.ActionGroupoid.nerveEquiv G X n).symm
        (TauCeti.ActionGroupoid.nerveEquiv G X n F)).obj i).back ∈ S := by
      rw [Equiv.symm_apply_apply]
      exact hF i
    rw [TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm] at hback
    exact hback
  · intro i
    rw [TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm]
    exact hp i

end SubgroupSlice

section PartialCategoryBridge

variable {M X : Type u} [Monoid M] [MulAction M X]

/-- Extract the underlying total arrow `⟨s.obj 0, s.obj 1, s.map _⟩` in
`Σ a b : ActionCategory M X, a ⟶ b` from a `1`-simplex of `nerve (ActionCategory M X)`. -/
@[expose] def actionPartialArrow (s : ComposableArrows (ActionCategory M X) 1) :
    Σ a b : ActionCategory M X, a ⟶ b :=
  ⟨s.obj 0, s.obj 1, s.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩

theorem actionPartialArrow_def (s : ComposableArrows (ActionCategory M X) 1) :
    actionPartialArrow s = ⟨s.obj 0, s.obj 1, s.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩ :=
  rfl

@[simp, grind =]
theorem actionPartialArrow_fst (s : ComposableArrows (ActionCategory M X) 1) :
    (actionPartialArrow s).1 = s.obj 0 :=
  rfl

@[simp, grind =]
theorem actionPartialArrow_snd_fst (s : ComposableArrows (ActionCategory M X) 1) :
    (actionPartialArrow s).2.1 = s.obj 1 :=
  rfl

@[simp, grind =]
theorem actionPartialArrow_snd_snd (s : ComposableArrows (ActionCategory M X) 1) :
    (actionPartialArrow s).2.2 = s.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
  rfl

/-- Two `1`-simplices `s₀₁` and `s₁₂` have composable partial arrows (`s₁₂ * s₀₁`) in
`PartialCategory.ofSmallCategory (ActionCategory M X)` iff `(s₀₁.obj 1).back = (s₁₂.obj 0).back`. -/
theorem partialCategory_comp_iff_nerve_one (s₀₁ s₁₂ : ComposableArrows (ActionCategory M X) 1) :
    (PartialCategory.ofSmallCategory (ActionCategory M X)).Comp
        (actionPartialArrow s₁₂) (actionPartialArrow s₀₁) ↔
      (s₀₁.obj 1).back = (s₁₂.obj 0).back := by
  rw [PartialCategory.ofSmallCategory_comp_iff]
  exact ⟨fun h ↦ congrArg ActionCategory.back h, fun h ↦ ActionCategory.back_injective h⟩

private lemma actionPartialArrow_δ_zero (s₂ : (nerve (ActionCategory M X)).obj (op ⦋2⦌)) :
    actionPartialArrow ((nerve (ActionCategory M X)).δ 0 s₂) =
      ⟨s₂.obj 1, s₂.obj 2, s₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))⟩ :=
  rfl

private lemma actionPartialArrow_δ_two (s₂ : (nerve (ActionCategory M X)).obj (op ⦋2⦌)) :
    actionPartialArrow ((nerve (ActionCategory M X)).δ 2 s₂) =
      ⟨s₂.obj 0, s₂.obj 1, s₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))⟩ :=
  rfl

private lemma actionPartialArrow_δ_one (s₂ : (nerve (ActionCategory M X)).obj (op ⦋2⦌)) :
    actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂) =
      ⟨s₂.obj 0, s₂.obj 2, s₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))⟩ :=
  rfl

/-- The `2`-simplex faces `(δ 2, δ 0, δ 1)` correspond directly to partial composition in
`PartialCategory.ofSmallCategory (ActionCategory M X)`: `δ 0 s₂` and `δ 2 s₂` are composable and
their partial composite equals `δ 1 s₂`. -/
theorem nerve_two_faces_partialCategory_comp (s₂ : ComposableArrows (ActionCategory M X) 2) :
    ∃ hcomp : (PartialCategory.ofSmallCategory (ActionCategory M X)).Comp
        (actionPartialArrow ((nerve (ActionCategory M X)).δ 0 s₂))
        (actionPartialArrow ((nerve (ActionCategory M X)).δ 2 s₂)),
      (PartialCategory.ofSmallCategory (ActionCategory M X)).comp
          (actionPartialArrow ((nerve (ActionCategory M X)).δ 0 s₂))
          (actionPartialArrow ((nerve (ActionCategory M X)).δ 2 s₂)) hcomp =
        actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂) ∧
      (PartialCategory.ofSmallCategory (ActionCategory M X)).comp?
          (actionPartialArrow ((nerve (ActionCategory M X)).δ 0 s₂))
          (actionPartialArrow ((nerve (ActionCategory M X)).δ 2 s₂)) =
        some (actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂)) := by
  let s₂' : (nerve (ActionCategory M X)).obj (op ⦋2⦌) := s₂
  let d₀ : ComposableArrows (ActionCategory M X) 1 := (nerve (ActionCategory M X)).δ 0 s₂'
  let d₂ : ComposableArrows (ActionCategory M X) 1 := (nerve (ActionCategory M X)).δ 2 s₂'
  have hcomp : (PartialCategory.ofSmallCategory (ActionCategory M X)).Comp
      (actionPartialArrow d₀) (actionPartialArrow d₂) := by
    rw [partialCategory_comp_iff_nerve_one]
    rfl
  have hq : (PartialCategory.ofSmallCategory (ActionCategory M X)).comp?
      (actionPartialArrow d₀) (actionPartialArrow d₂) =
      some (actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂')) := by
    change (PartialCategory.ofSmallCategory (ActionCategory M X)).comp?
        (actionPartialArrow ((nerve (ActionCategory M X)).δ 0 s₂'))
        (actionPartialArrow ((nerve (ActionCategory M X)).δ 2 s₂')) =
      some (actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂'))
    rw [actionPartialArrow_δ_zero s₂', actionPartialArrow_δ_two s₂',
      actionPartialArrow_δ_one s₂', PartialCategory.ofSmallCategory_comp?_eq]
    congr 2
    rw [← s₂'.map_comp]
    rfl
  exact ⟨hcomp,
    (PartialCategory.ofSmallCategory (ActionCategory M X)).comp_eq_of_comp?_eq_some hq hcomp, hq⟩

/-- An `SSet.Edge.CompStruct` witness in `nerve (ActionCategory M X)` exists iff the partial
category composition `comp?` of the edge arrows equals the target edge arrow. -/
theorem edge_compStruct_iff_partialCategory_comp?
    {v₀ v₁ v₂ : (nerve (ActionCategory M X)) _⦋0⦌}
    (e₀₁ : (nerve (ActionCategory M X)).Edge v₀ v₁)
    (e₁₂ : (nerve (ActionCategory M X)).Edge v₁ v₂)
    (e₀₂ : (nerve (ActionCategory M X)).Edge v₀ v₂) :
    Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      (PartialCategory.ofSmallCategory (ActionCategory M X)).comp?
        (actionPartialArrow e₁₂.edge) (actionPartialArrow e₀₁.edge) =
          some (actionPartialArrow e₀₂.edge) := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨_, _, hq⟩ := nerve_two_faces_partialCategory_comp c.simplex
    simpa [c.d₀, c.d₁, c.d₂] using hq
  · let e₀₁' : ComposableArrows (ActionCategory M X) 1 := e₀₁.edge
    let e₁₂' : ComposableArrows (ActionCategory M X) 1 := e₁₂.edge
    let e₀₂' : ComposableArrows (ActionCategory M X) 1 := e₀₂.edge
    have hcomp : (PartialCategory.ofSmallCategory (ActionCategory M X)).Comp
        (actionPartialArrow e₁₂') (actionPartialArrow e₀₁') := by
      rw [PartialCategory.comp_iff_isSome]
      change ((PartialCategory.ofSmallCategory (ActionCategory M X)).comp?
        (actionPartialArrow e₁₂.edge) (actionPartialArrow e₀₁.edge)).isSome = true
      rw [hc]
      rfl
    have hback : (e₀₁'.obj 1).back = (e₁₂'.obj 0).back :=
      (partialCategory_comp_iff_nerve_one e₀₁' e₁₂').mp hcomp
    let p₀₁ := TauCeti.ActionGroupoid.nerveEquiv M X 1 e₀₁'
    let p₁₂ := TauCeti.ActionGroupoid.nerveEquiv M X 1 e₁₂'
    let s₂ := (TauCeti.ActionGroupoid.nerveEquiv M X 2).symm
      (p₀₁.1, fun k : Fin 2 ↦ match k with | 0 => p₀₁.2 0 | 1 => p₁₂.2 0)
    have hd₂ : (nerve (ActionCategory M X)).δ 2 s₂ = e₀₁.edge := by
      rw [nerve_δ_two_two_nerveEquiv_symm]
      apply (TauCeti.ActionGroupoid.nerveEquiv M X 1).injective
      change TauCeti.ActionGroupoid.nerveEquiv M X 1
          ((TauCeti.ActionGroupoid.nerveEquiv M X 1).symm (p₀₁.1, fun _ ↦ p₀₁.2 0)) =
        TauCeti.ActionGroupoid.nerveEquiv M X 1 e₀₁'
      rw [Equiv.apply_symm_apply, TauCeti.ActionGroupoid.nerveEquiv_apply (F := e₀₁')]
      refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
      · dsimp [p₀₁]
        rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
      · fin_cases k
        dsimp [p₀₁]
        rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
    have hd₀ : (nerve (ActionCategory M X)).δ 0 s₂ = e₁₂.edge := by
      rw [nerve_δ_zero_nerveEquiv_symm]
      apply (TauCeti.ActionGroupoid.nerveEquiv M X 1).injective
      rw [Equiv.apply_symm_apply, TauCeti.ActionGroupoid.nerveEquiv_apply (F := e₁₂')]
      refine _root_.Prod.ext ?_ (funext fun k ↦ ?_)
      · change p₀₁.2 0 • p₀₁.1 = (e₁₂'.obj 0).back
        have h1 : p₀₁.2 0 • p₀₁.1 = (e₀₁'.obj 1).back := by
          rw [e₀₁'.back_obj_eq_smul 1]
          dsimp [p₀₁]
          rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
        exact h1.trans hback
      · fin_cases k
        dsimp [p₁₂]
        rw [TauCeti.ActionGroupoid.nerveEquiv_apply]
    have hd₁ : (nerve (ActionCategory M X)).δ 1 s₂ = e₀₂.edge := by
      obtain ⟨_, _, hq⟩ := nerve_two_faces_partialCategory_comp s₂
      rw [hd₀, hd₂] at hq
      have hpa : actionPartialArrow ((nerve (ActionCategory M X)).δ 1 s₂) =
          actionPartialArrow e₀₂.edge :=
        Option.some.inj (hq.symm.trans hc)
      let d₁ : ComposableArrows (ActionCategory M X) 1 := (nerve (ActionCategory M X)).δ 1 s₂
      apply (TauCeti.ActionGroupoid.nerveEquiv M X 1).injective
      change TauCeti.ActionGroupoid.nerveEquiv M X 1 d₁ =
        TauCeti.ActionGroupoid.nerveEquiv M X 1 e₀₂'
      rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
      refine _root_.Prod.ext (congrArg (fun a ↦ a.1.back) hpa) (funext fun k ↦ ?_)
      fin_cases k
      exact congrArg (fun a : Σ x y : ActionCategory M X, x ⟶ y ↦ (a.2.2.hom : M)) hpa
    exact ⟨SSet.Edge.CompStruct.mk s₂ hd₂ hd₀ hd₁⟩

end PartialCategoryBridge

end FaithfulnessSlicesAndPartialCategory

section FiniteWitness

private structure CyclicCompZMod2 where
  val : ZMod 2
  deriving DecidableEq

private instance instFintypeCyclicCompZMod2 : Fintype CyclicCompZMod2 :=
  Fintype.ofEquiv (ZMod 2)
    ⟨CyclicCompZMod2.mk, CyclicCompZMod2.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private instance instNontrivialCyclicCompZMod2 : Nontrivial CyclicCompZMod2 :=
  ⟨⟨CyclicCompZMod2.mk 0, CyclicCompZMod2.mk 1, fun h ↦ by
    injection h with h0
    exact absurd h0 (by decide)⟩⟩

private instance instMulActionCyclicComp2 :
    MulAction (Multiplicative (ZMod 2)) CyclicCompZMod2 where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance instMulActionCyclicComp4 :
    MulAction (Multiplicative (ZMod 4)) CyclicCompZMod2 where
  smul m x := ⟨ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m.toAdd + x.val⟩
  one_smul x := by
    change CyclicCompZMod2.mk
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (0 : ZMod 4) + x.val) = x
    simp
  mul_smul m₁ m₂ x := by
    change CyclicCompZMod2.mk
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (m₁.toAdd + m₂.toAdd) + x.val) =
      CyclicCompZMod2.mk
        (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m₁.toAdd +
          (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m₂.toAdd + x.val))
    apply congrArg CyclicCompZMod2.mk
    simp [add_assoc]

/-- Concrete `[Nontrivial]` cyclic action witness on orders `2` and `4` demonstrating:
1. naturality of `nerveEquiv` with `ActionCategory.map`,
2. exact `Fintype.card` of `n`-simplices (`2 ^ (n + 1)` and `4 ^ (n + 1)`),
3. explicit `δ 0 / δ 1 / δ 2` composition and `PartialCategory.ofSmallCategory` matching `d₁`,
4. faithfulness and fullness on the slice `2 * ZMod 4` vs faithfulness and non-fullness on
   `ZMod 2`. -/
theorem finiteCyclicAction_partialNerve_witness :
    ∃ (M₁ M₂ : Type) (_ : Group M₁) (_ : Group M₂) (_ : Nontrivial M₁) (_ : Nontrivial M₂)
      (_ : Fintype M₁) (_ : Fintype M₂)
      (X₁ X₂ X₃ : Type) (_ : Nontrivial X₁) (_ : Nontrivial X₂) (_ : Nontrivial X₃)
      (_ : Fintype X₁) (_ : Fintype X₂) (_ : Fintype X₃)
      (_ : MulAction M₁ X₁) (_ : MulAction M₂ X₂) (_ : MulAction M₁ X₃) (_ : MulAction M₂ X₃)
      (φ : M₁ →* M₂) (f : X₁ →ₑ[φ] X₂) (S : SubMulAction φ.range X₂)
      (φ' : M₁ →* M₂) (f' : X₃ →ₑ[φ'] X₃)
      (s₂ : (nerve (ActionCategory M₁ X₁)).obj (op ⦋2⦌)),
      Fintype.card M₁ = 2 ∧ Fintype.card M₂ = 4 ∧
        Fintype.card X₁ = 2 ∧ Fintype.card X₂ = 4 ∧ Fintype.card X₃ = 2 ∧
        (∃ g₁ : M₁, g₁ ≠ 1 ∧ g₁ ^ 2 = 1) ∧
        (∃ g₂ : M₂, g₂ ≠ 1 ∧ g₂ ^ 2 ≠ 1 ∧ g₂ ^ 4 = 1) ∧
        Function.Injective φ ∧ Function.Injective f ∧
        Function.Injective φ' ∧ Function.Injective f' ∧
        Set.range f = (S : Set X₂) ∧
        (ActionCategory.map φ f).Faithful ∧ (ActionCategory.map φ f).Full ∧
        (ActionCategory.inclusion S).Faithful ∧ (ActionCategory.inclusion S).Full ∧
        (ActionCategory.map φ' f').Faithful ∧ ¬ (ActionCategory.map φ' f').Full ∧
        (∀ n : ℕ,
          (∃ _ : Fintype ((nerve (ActionCategory M₁ X₁)).obj (op ⦋n⦌)),
            Fintype.card ((nerve (ActionCategory M₁ X₁)).obj (op ⦋n⦌)) = 2 ^ (n + 1)) ∧
          (∃ _ : Fintype ((nerve (ActionCategory M₂ X₂)).obj (op ⦋n⦌)),
            Fintype.card ((nerve (ActionCategory M₂ X₂)).obj (op ⦋n⦌)) = 4 ^ (n + 1))) ∧
        (TauCeti.ActionGroupoid.nerveEquiv M₁ X₁ 2 s₂).2 0 ≠ 1 ∧
        (TauCeti.ActionGroupoid.nerveEquiv M₁ X₁ 2 s₂).2 1 ≠ 1 ∧
        TauCeti.ActionGroupoid.nerveEquiv M₂ X₂ 2
            ((nerveMap (ActionCategory.map φ f)).app (op ⦋2⦌) s₂) =
          nerveCoordsMap φ f 2 (TauCeti.ActionGroupoid.nerveEquiv M₁ X₁ 2 s₂) ∧
        ((PartialCategory.ofSmallCategory (ActionCategory M₁ X₁)).comp?
            (actionPartialArrow ((nerve (ActionCategory M₁ X₁)).δ 0 s₂))
            (actionPartialArrow ((nerve (ActionCategory M₁ X₁)).δ 2 s₂)) =
          some (actionPartialArrow ((nerve (ActionCategory M₁ X₁)).δ 1 s₂))) ∧
        ((PartialCategory.ofSmallCategory (ActionCategory M₂ X₂)).comp?
            (actionPartialArrow
              ((nerve (ActionCategory M₂ X₂)).δ 0
                ((nerveMap (ActionCategory.map φ f)).app (op ⦋2⦌) s₂)))
            (actionPartialArrow
              ((nerve (ActionCategory M₂ X₂)).δ 2
                ((nerveMap (ActionCategory.map φ f)).app (op ⦋2⦌) s₂))) =
          some (actionPartialArrow
            ((nerve (ActionCategory M₂ X₂)).δ 1
              ((nerveMap (ActionCategory.map φ f)).app (op ⦋2⦌) s₂)))) := by
  have _instN2 : Nontrivial (ZMod 2) := ZMod.nontrivial_iff.mpr (by decide)
  have _instN4 : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  let dblAdd : ZMod 2 →+ ZMod 4 :=
    { toFun := fun x ↦ ((x.val : ℕ) : ZMod 4) * 2
      map_zero' := by decide
      map_add' := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }
  let φ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) := dblAdd.toMultiplicative
  let f : ZMod 2 →ₑ[φ] ZMod 4 :=
    { toFun := dblAdd
      map_smul' := fun m x ↦ dblAdd.map_add m.toAdd x }
  let S : SubMulAction φ.range (ZMod 4) :=
    { carrier := {y : ZMod 4 | y = 0 ∨ y = 2}
      smul_mem' := by
        rintro ⟨_, ⟨m, rfl⟩⟩ y hy
        rcases hy with rfl | rfl <;> fin_cases m <;> decide }
  let f' : CyclicCompZMod2 →ₑ[φ] CyclicCompZMod2 :=
    { toFun := id
      map_smul' := fun m ⟨x⟩ ↦ by
        change CyclicCompZMod2.mk x =
          ⟨ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (dblAdd m.toAdd) + x⟩
        have hzero : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (dblAdd m.toAdd) = 0 := by
          fin_cases m <;> decide
        rw [hzero, zero_add] }
  let s₂ : ComposableArrows (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) 2 :=
    (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 2)) (ZMod 2) 2).symm
      (0, fun _ ↦ Multiplicative.ofAdd 1)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hrange : Set.range f = (S : Set (ZMod 4)) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      change f x = 0 ∨ f x = 2
      fin_cases x <;> decide
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  have hfull1 : (ActionCategory.map φ f).Full := by
    rw [ActionCategory.full_map_iff]
    intro x x' n hn
    obtain ⟨n₀, rfl⟩ := Multiplicative.ofAdd.surjective n
    fin_cases x <;> fin_cases x' <;> fin_cases n₀ <;>
      first
        | exact ⟨Multiplicative.ofAdd 0, rfl, rfl⟩
        | exact ⟨Multiplicative.ofAdd 1, rfl, rfl⟩
        | exact absurd hn (by decide)
  have hfullS : (ActionCategory.inclusion S).Full := by
    rw [ActionCategory.full_inclusion_iff]
    intro g y hy hgy
    obtain ⟨g₀, rfl⟩ := Multiplicative.ofAdd.surjective g
    rcases hy with rfl | rfl <;> fin_cases g₀ <;>
      first
        | exact ⟨Multiplicative.ofAdd 0, rfl⟩
        | exact ⟨Multiplicative.ofAdd 1, rfl⟩
        | exact absurd hgy (by change ¬ (_ = 0 ∨ _ = 2); decide)
  have hnfull : ¬ (ActionCategory.map φ f').Full := by
    rw [ActionCategory.full_map_iff]
    intro hfull
    obtain ⟨m, hm, -⟩ :=
      hfull ⟨0⟩ ⟨1⟩ (Multiplicative.ofAdd 1) (by apply congrArg CyclicCompZMod2.mk; decide)
    fin_cases m <;> exact absurd hm (by decide)
  have hcards : ∀ n : ℕ,
      (∃ _ : Fintype ((nerve (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2))).obj (op ⦋n⦌)),
        Fintype.card ((nerve (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2))).obj (op ⦋n⦌)) =
          2 ^ (n + 1)) ∧
      (∃ _ : Fintype ((nerve (ActionCategory (Multiplicative (ZMod 4)) (ZMod 4))).obj (op ⦋n⦌)),
        Fintype.card ((nerve (ActionCategory (Multiplicative (ZMod 4)) (ZMod 4))).obj (op ⦋n⦌)) =
          4 ^ (n + 1)) := by
    intro n
    let _f1 : Fintype
        ((nerve (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2))).obj (op ⦋n⦌)) :=
      Fintype.ofEquiv (ZMod 2 × (Fin n → Multiplicative (ZMod 2)))
        (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 2)) (ZMod 2) n).symm
    let _f2 : Fintype
        ((nerve (ActionCategory (Multiplicative (ZMod 4)) (ZMod 4))).obj (op ⦋n⦌)) :=
      Fintype.ofEquiv (ZMod 4 × (Fin n → Multiplicative (ZMod 4)))
        (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 4)) (ZMod 4) n).symm
    refine ⟨⟨_f1, ?_⟩, ⟨_f2, ?_⟩⟩
    · rw [@Fintype.card_congr _ _ _f1 _
        (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 2)) (ZMod 2) n),
        Fintype.card_prod, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card 2,
        Fintype.card_fin, pow_succ']
    · rw [@Fintype.card_congr _ _ _f2 _
        (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 4)) (ZMod 4) n),
        Fintype.card_prod, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card 4,
        Fintype.card_fin, pow_succ']
  have hs₂₀ : (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 2)) (ZMod 2) 2 s₂).2 0 ≠
      1 := by
    dsimp [s₂]
    rw [Equiv.apply_symm_apply]
    decide
  have hs₂₁ : (TauCeti.ActionGroupoid.nerveEquiv (Multiplicative (ZMod 2)) (ZMod 2) 2 s₂).2 1 ≠
      1 := by
    dsimp [s₂]
    rw [Equiv.apply_symm_apply]
    decide
  have hX3 : Fintype.card CyclicCompZMod2 = 2 := by
    rw [Fintype.card_congr ⟨CyclicCompZMod2.val, CyclicCompZMod2.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
      ZMod.card 2]
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 4), inferInstance, inferInstance,
    Multiplicative.instNontrivial, Multiplicative.instNontrivial,
    inferInstance, inferInstance,
    ZMod 2, ZMod 4, CyclicCompZMod2, _instN2, _instN4, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    φ, f, S, φ, f', s₂, ?_⟩
  refine ⟨by rw [Fintype.card_multiplicative, ZMod.card 2],
    by rw [Fintype.card_multiplicative, ZMod.card 4],
    ZMod.card 2, ZMod.card 4, hX3,
    ⟨Multiplicative.ofAdd 1, by decide, by decide⟩,
    ⟨Multiplicative.ofAdd 1, by decide, by decide, by decide⟩,
    hφ_inj, hf_inj, hφ_inj, Function.injective_id, hrange,
    ActionCategory.faithful_map φ f hφ_inj, hfull1,
    ActionCategory.faithful_inclusion S, hfullS,
    ActionCategory.faithful_map φ f' hφ_inj, hnfull,
    hcards, hs₂₀, hs₂₁,
    nerveMap_actionCategory_map_nerveEquiv_natural φ f (op ⦋2⦌) s₂,
    (nerve_two_faces_partialCategory_comp s₂).choose_spec.2,
    (nerve_two_faces_partialCategory_comp
      ((nerveMap (ActionCategory.map φ f)).app (op ⦋2⦌) s₂)).choose_spec.2⟩

end FiniteWitness

end CategoryTheory.ActionNervePartialInterop
