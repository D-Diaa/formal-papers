module

public import PaperLib.Order.Frame.Nucleus
public import PaperLib.SetTheory.Forcing.HeytingValued.Basic
public import PaperLib.SetTheory.Forcing.CohenModel
public import PaperLib.SetTheory.Forcing.ForcingRelation
public import PaperLib.SetTheory.Forcing.GenericUltrafilter
public import PaperLib.SetTheory.IteratedProperForcing.ProperPoset

import PaperLib.SetTheory.Forcing.InfiniteSunflower

/-!
# Heyting-Valued Boolean Quotients and Internal Cohen Forcing Bridges

This module builds mathematical bridges across three forcing-semantics formalizations under
standard Lean axioms:

1. **Glivenko double-negation factorization for Heyting-valued sets**:
   Any complete Heyting homomorphism `f : Order.CompleteHeytingHom A B` from a frame `A` into a
   complete Boolean algebra `B` factors through the Glivenko Booleanization `Heyting.Regular A` via
   `glivenkoFactor f` (and equivalently through `Sublocale.booleanization` via
   `Sublocale.booleanizationOrderIsoRegular`). Lifting `Heyting.Regular.toRegular` recursively to
   `doubleNegMap` on `Forcing.BVSet` yields exact Boolean retraction identities for `hvMap` and
   `hvEq`, exemplified on the non-Boolean 3-element frame `Fin 3`.
2. **Internal Cohen forcing poset bridge (`CohenForcingCond`)**:
   Equips `{p : ZFSet.{u} // p ∈ M.cohenForcingPoset I}` with reverse-inclusion `PartialOrder`,
   `cohenTop`, `OrderTop` (under `[Fact M.IsZFModel]`), `mem_le_iff`, the `Set.univ` order
   isomorphism to `Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool`, and (via Shanin's
   finite-support Δ-system theorem `Forcing.exists_uncountable_sunflower_agree_on_core_of_ext`)
   `Forcing.IsKnaster`, `Forcing.HasCCC`, `Forcing.IsProper`, and `Order.HasKnasterCondition` for
   every `ZF`-model class `M` and set `I`.
3. **New and pairwise distinct Cohen generic subsets (`cohenGeneric_addsNewSubset_distinct`)**:
   Constructs internal bit-decision and avoidance dense sets inside `M`, proves strict extension
   `M ⊂ M.genericExtension G` via `cohenGenericSubset G`, constructs pairwise distinct generic
   slices `cohenGenericSlice G i ≠ cohenGenericSlice G j` outside `M`, and identifies slices over
   `J × ω` with `Forcing.evalPName G (Forcing.cohenRealName i)`.
4. **Trivial-poset unification and sharpness witnesses**:
   Establishes the zero-axiom trivial-poset equivalence (`atomicPoset_trivialGeneric_silo_witness`)
   together with negative witnesses (`Fin 3` non-Boolean,
   `¬ Subsingleton (RegularOpenAlgebra PUnit)`, empty filter failure, non-`ω`-closure of Cohen
   forcing, and countable Cohen extension existence).

## Main declarations

- `SetTheory.ForcingSemanticsSiloInterop.glivenkoFactor`,
  `SetTheory.ForcingSemanticsSiloInterop.doubleNegMap`,
  `SetTheory.ForcingSemanticsSiloInterop.completeHeytingHom_boolDoubleNeg_retract`.
- `SetTheory.ForcingSemanticsSiloInterop.CohenForcingCond`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenForcingCondUnivOrderIso`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenForcingPoset_countableCCC_knaster`.
- `SetTheory.ForcingSemanticsSiloInterop.cohenBitDenseSet`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenGenericSubset`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenGenericSlice`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenAvoidSubsetSet`,
  `SetTheory.ForcingSemanticsSiloInterop.cohenGeneric_addsNewSubset_distinct`.
- `SetTheory.ForcingSemanticsSiloInterop.atomicPoset_trivialGeneric_silo_witness`,
  `SetTheory.ForcingSemanticsSiloInterop.silo_sharpness_witnesses`.
-/

public section

universe u v w

open scoped Cardinal Ordinal

namespace SetTheory.ForcingSemanticsSiloInterop

open FirstOrder FirstOrder.Language

/-! ### 1. Glivenko Double-Negation Factorization and Heyting-Valued Retraction -/

section GlivenkoFactorization

variable {A : Type v} {B : Type w} [Order.Frame A] [CompleteBooleanAlgebra B]

/-- Factorization of a complete Heyting homomorphism `f : Order.CompleteHeytingHom A B` into a
complete Boolean algebra `B` through the Glivenko Booleanization `Heyting.Regular A`. -/
def glivenkoFactor (f : Order.CompleteHeytingHom A B) :
    Order.CompleteHeytingHom (Heyting.Regular A) B where
  toFun r := f (r : A)
  map_sInf' S := by
    change f ((sInf S : Heyting.Regular A) : A) =
      sInf ((fun r : Heyting.Regular A ↦ f (r : A)) '' S)
    rw [Heyting.Regular.coe_sInf, map_sInf, Set.image_image]
  map_sSup' S := by
    change f ((sSup S : Heyting.Regular A) : A) =
      sSup ((fun r : Heyting.Regular A ↦ f (r : A)) '' S)
    rw [Heyting.Regular.coe_sSup, map_compl, map_compl, compl_compl, map_sSup, Set.image_image]
  map_himp' r₁ r₂ := by
    change f ((r₁ ⇨ r₂ : Heyting.Regular A) : A) = f (r₁ : A) ⇨ f (r₂ : A)
    rw [Heyting.Regular.coe_himp, map_himp]

theorem glivenkoFactor_def (f : Order.CompleteHeytingHom A B) :
    ⇑(glivenkoFactor f) = fun r : Heyting.Regular A ↦ f (r : A) := by rfl

@[simp, grind =]
theorem glivenkoFactor_apply (f : Order.CompleteHeytingHom A B) (r : Heyting.Regular A) :
    glivenkoFactor f r = f (r : A) := by rfl

theorem glivenkoFactor_toRegular (f : Order.CompleteHeytingHom A B) (a : A) :
    glivenkoFactor f (Heyting.Regular.toRegular a) = f a := by
  rw [glivenkoFactor_apply, Heyting.Regular.coe_toRegular, map_compl, map_compl, compl_compl]

/-- Lift of a complete Heyting homomorphism `g : Order.CompleteHeytingHom B A` out of a complete
Boolean algebra `B` into `Heyting.Regular A`. -/
def regularOfBooleanHom (g : Order.CompleteHeytingHom B A) :
    Order.CompleteHeytingHom B (Heyting.Regular A) where
  toFun b := Heyting.Regular.toRegular (g b)
  map_sInf' S := by
    apply Heyting.Regular.coe_injective
    have hreg : ∀ b : B, (g b)ᶜᶜ = g b := fun b ↦ by
      rw [← map_compl, ← map_compl, compl_compl]
    change (g (sInf S))ᶜᶜ = ((sInf ((fun b ↦ Heyting.Regular.toRegular (g b)) '' S) :
      Heyting.Regular A) : A)
    rw [hreg (sInf S), Heyting.Regular.coe_sInf, map_sInf, Set.image_image]
    congr 1; ext x; simp [Heyting.Regular.coe_toRegular, hreg]
  map_sSup' S := by
    change Heyting.Regular.toRegular (g (sSup S)) =
      sSup ((fun b ↦ Heyting.Regular.toRegular (g b)) '' S)
    rw [map_sSup, Heyting.Regular.toRegular_sSup, sSup_image, iSup_image]
  map_himp' b₁ b₂ := by
    apply Heyting.Regular.coe_injective
    have hreg : ∀ b : B, (g b)ᶜᶜ = g b := fun b ↦ by
      rw [← map_compl, ← map_compl, compl_compl]
    change (g (b₁ ⇨ b₂))ᶜᶜ = (g b₁)ᶜᶜ ⇨ (g b₂)ᶜᶜ
    rw [hreg (b₁ ⇨ b₂), hreg b₁, hreg b₂, map_himp]

theorem regularOfBooleanHom_def (g : Order.CompleteHeytingHom B A) :
    ⇑(regularOfBooleanHom g) = fun b ↦ Heyting.Regular.toRegular (g b) := by rfl

@[simp, grind =]
theorem regularOfBooleanHom_apply (g : Order.CompleteHeytingHom B A) (b : B) :
    regularOfBooleanHom g b = Heyting.Regular.toRegular (g b) := by rfl

theorem coe_regularOfBooleanHom (g : Order.CompleteHeytingHom B A) (b : B) :
    ((regularOfBooleanHom g b : Heyting.Regular A) : A) = g b := by
  rw [regularOfBooleanHom_apply, Heyting.Regular.coe_toRegular, ← map_compl, ← map_compl,
    compl_compl]

end GlivenkoFactorization

theorem regularOfBooleanHom_bool (A : Type v) [Order.Frame A] :
    regularOfBooleanHom (Order.CompleteHeytingHom.bool A) =
      Order.CompleteHeytingHom.bool (Heyting.Regular A) := by
  ext b; cases b <;> simp

section SublocaleBridge

/-- Complete Heyting isomorphism from `Sublocale.booleanization` to `Heyting.Regular A` induced by
`Sublocale.booleanizationOrderIsoRegular`. -/
def booleanizationToRegularHom (A : Type v) [Order.Frame A] :
    Order.CompleteHeytingHom (Sublocale.booleanization (L := A)) (Heyting.Regular A) where
  toFun := Sublocale.booleanizationOrderIsoRegular (L := A)
  map_sInf' S := by rw [OrderIso.map_sInf, sInf_image]
  map_sSup' S := by rw [OrderIso.map_sSup, sSup_image]
  map_himp' s t := Heyting.Regular.coe_injective (by
    simp only [Sublocale.booleanizationOrderIsoRegular_apply]; exact Sublocale.coe_himp s t)

theorem booleanizationToRegularHom_def (A : Type v) [Order.Frame A] :
    ⇑(booleanizationToRegularHom A) = Sublocale.booleanizationOrderIsoRegular := by rfl

@[simp, grind =]
theorem booleanizationToRegularHom_apply {A : Type v} [Order.Frame A]
    (s : Sublocale.booleanization (L := A)) :
    booleanizationToRegularHom A s = Sublocale.booleanizationOrderIsoRegular s := by rfl

/-- Inverse complete Heyting isomorphism from `Heyting.Regular A` to `Sublocale.booleanization`. -/
def regularToBooleanizationHom (A : Type v) [Order.Frame A] :
    Order.CompleteHeytingHom (Heyting.Regular A) (Sublocale.booleanization (L := A)) where
  toFun := (Sublocale.booleanizationOrderIsoRegular).symm
  map_sInf' S := by rw [OrderIso.map_sInf, sInf_image]
  map_sSup' S := by rw [OrderIso.map_sSup, sSup_image]
  map_himp' r₁ r₂ := Subtype.ext (by
    rw [Sublocale.booleanizationOrderIsoRegular_symm_apply]
    change (r₁ : A) ⇨ (r₂ : A) = ((Sublocale.booleanizationOrderIsoRegular).symm r₁ ⇨
      (Sublocale.booleanizationOrderIsoRegular).symm r₂).val
    rw [Sublocale.coe_himp, Sublocale.booleanizationOrderIsoRegular_symm_apply,
      Sublocale.booleanizationOrderIsoRegular_symm_apply])

theorem regularToBooleanizationHom_def (A : Type v) [Order.Frame A] :
    ⇑(regularToBooleanizationHom A) = (Sublocale.booleanizationOrderIsoRegular).symm := by rfl

@[simp, grind =]
theorem regularToBooleanizationHom_apply {A : Type v} [Order.Frame A] (r : Heyting.Regular A) :
    regularToBooleanizationHom A r = (Sublocale.booleanizationOrderIsoRegular).symm r := by rfl

@[simp]
theorem booleanizationToRegularHom_comp_regularToBooleanizationHom (A : Type v) [Order.Frame A] :
    (booleanizationToRegularHom A).comp (regularToBooleanizationHom A) =
      Order.CompleteHeytingHom.id (Heyting.Regular A) := by
  ext r; exact Heyting.Regular.coe_injective (by simp)

@[simp]
theorem regularToBooleanizationHom_comp_booleanizationToRegularHom (A : Type v) [Order.Frame A] :
    (regularToBooleanizationHom A).comp (booleanizationToRegularHom A) =
      Order.CompleteHeytingHom.id (Sublocale.booleanization (L := A)) := by
  ext s; simp

variable {A : Type v} [Order.Frame A]

/-- Factorization of `f : Order.CompleteHeytingHom A B` through `Sublocale.booleanization`. -/
def booleanizationFactor {B : Type w} [CompleteBooleanAlgebra B]
    (f : Order.CompleteHeytingHom A B) :
    Order.CompleteHeytingHom (Sublocale.booleanization (L := A)) B :=
  (glivenkoFactor f).comp (booleanizationToRegularHom A)

theorem booleanizationFactor_def {B : Type w} [CompleteBooleanAlgebra B]
    (f : Order.CompleteHeytingHom A B) :
    booleanizationFactor f = (glivenkoFactor f).comp (booleanizationToRegularHom A) := by rfl

@[simp, grind =]
theorem booleanizationFactor_apply {B : Type w} [CompleteBooleanAlgebra B]
    (f : Order.CompleteHeytingHom A B) (s : Sublocale.booleanization (L := A)) :
    booleanizationFactor f s = f (s : A) := by
  rw [booleanizationFactor_def, Order.CompleteHeytingHom.comp_apply,
    booleanizationToRegularHom_apply, glivenkoFactor_apply,
    Sublocale.booleanizationOrderIsoRegular_apply]

theorem glivenkoFactor_booleanizationOrderIsoRegular {B : Type w} [CompleteBooleanAlgebra B]
    (f : Order.CompleteHeytingHom A B) (s : Sublocale.booleanization (L := A)) :
    glivenkoFactor f (Sublocale.booleanizationOrderIsoRegular s) = f (s : A) := by
  rw [glivenkoFactor_apply, Sublocale.booleanizationOrderIsoRegular_apply]

theorem booleanizationFactor_comp_regularToBooleanizationHom {B : Type w}
    [CompleteBooleanAlgebra B] (f : Order.CompleteHeytingHom A B) :
    (booleanizationFactor f).comp (regularToBooleanizationHom A) = glivenkoFactor f := by
  ext r; simp

end SublocaleBridge

section DoubleNegMapAndRetract

/-- Recursive lift of `Heyting.Regular.toRegular` to Heyting-valued names
`Forcing.BVSet.{u, v} A → Forcing.BVSet.{u, v} (Heyting.Regular A)`. -/
def doubleNegMap {A : Type v} [HeytingAlgebra A] :
    Forcing.BVSet.{u, v} A → Forcing.BVSet.{u, v} (Heyting.Regular A)
  | ⟨α, g, r⟩ => ⟨α, fun i ↦ doubleNegMap (g i), fun i ↦ Heyting.Regular.toRegular (r i)⟩

@[simp, grind =]
theorem doubleNegMap_mk {A : Type v} [HeytingAlgebra A] (α : Type u)
    (g : α → Forcing.BVSet.{u, v} A) (r : α → A) :
    doubleNegMap (Forcing.BVSet.mk α g r) =
      Forcing.BVSet.mk α (fun i ↦ doubleNegMap (g i)) (fun i ↦ Heyting.Regular.toRegular (r i))
        := by
  rfl

@[simp, grind =]
theorem dom_doubleNegMap {A : Type v} [HeytingAlgebra A] (x : Forcing.BVSet.{u, v} A) :
    (doubleNegMap x).dom = x.dom := by cases x; rfl

theorem elem_doubleNegMap {A : Type v} [HeytingAlgebra A] (x : Forcing.BVSet.{u, v} A)
    (i : x.dom) :
    (doubleNegMap x).elem (cast (dom_doubleNegMap x).symm i) = doubleNegMap (x.elem i) := by
  cases x; rfl

theorem val_doubleNegMap {A : Type v} [HeytingAlgebra A] (x : Forcing.BVSet.{u, v} A)
    (i : x.dom) :
    (doubleNegMap x).val (cast (dom_doubleNegMap x).symm i) =
      Heyting.Regular.toRegular (x.val i) := by
  cases x; rfl

/-- Applying `glivenkoFactor f` along `Forcing.BVSet.hvMap` cancels `doubleNegMap`. -/
theorem hvMap_glivenkoFactor_doubleNegMap {A : Type v} {B : Type w} [Order.Frame A]
    [CompleteBooleanAlgebra B] (f : Order.CompleteHeytingHom A B) (x : Forcing.BVSet.{u, v} A) :
    Forcing.BVSet.hvMap (glivenkoFactor f) (doubleNegMap x) = Forcing.BVSet.hvMap f x := by
  induction x with
  | mk _ _ _ ih => simp only [doubleNegMap_mk, Forcing.BVSet.hvMap_mk, glivenkoFactor_toRegular, ih]

/-- Equality truth values in `Forcing.BVSet (Heyting.Regular A)` map under `glivenkoFactor f` to
`f`-images of Heyting equality truth values in `Forcing.BVSet A`. -/
theorem hvEq_doubleNegMap_map {A : Type v} {B : Type w} [Order.Frame A]
    [CompleteBooleanAlgebra B] (f : Order.CompleteHeytingHom A B) (x y : Forcing.BVSet.{u, v} A) :
    (glivenkoFactor f) (Forcing.BVSet.hvEq (doubleNegMap x) (doubleNegMap y)) =
      f (Forcing.BVSet.hvEq x y) := by
  rw [← Forcing.BVSet.hvEq_hvMap (glivenkoFactor f), hvMap_glivenkoFactor_doubleNegMap,
    hvMap_glivenkoFactor_doubleNegMap, Forcing.BVSet.hvEq_hvMap]

theorem hvMem_doubleNegMap_map {A : Type v} {B : Type w} [Order.Frame A]
    [CompleteBooleanAlgebra B] (f : Order.CompleteHeytingHom A B) (x y : Forcing.BVSet.{u, v} A) :
    (glivenkoFactor f) (Forcing.BVSet.hvMem (doubleNegMap x) (doubleNegMap y)) =
      f (Forcing.BVSet.hvMem x y) := by
  rw [← Forcing.BVSet.hvMem_hvMap (glivenkoFactor f), hvMap_glivenkoFactor_doubleNegMap,
    hvMap_glivenkoFactor_doubleNegMap, Forcing.BVSet.hvMem_hvMap]

@[simp]
theorem hvMap_id_eq {A : Type v} [Order.Frame A] (x : Forcing.BVSet.{u, v} A) :
    Forcing.BVSet.hvMap (Order.CompleteHeytingHom.id A) x = x := by
  induction x with
  | mk _ _ _ ih =>
    simp only [Forcing.BVSet.hvMap_mk, Order.CompleteHeytingHom.id_apply]
    congr 1; exact funext ih

theorem hvMap_comp_eq {A : Type v} {B : Type w} {C : Type*} [Order.Frame A] [Order.Frame B]
    [Order.Frame C] (h : Order.CompleteHeytingHom B C) (g : Order.CompleteHeytingHom A B)
    (x : Forcing.BVSet.{u, v} A) :
    Forcing.BVSet.hvMap (h.comp g) x = Forcing.BVSet.hvMap h (Forcing.BVSet.hvMap g x) := by
  induction x with
  | mk _ _ _ ih =>
    simp only [Forcing.BVSet.hvMap_mk,
      Order.CompleteHeytingHom.comp_apply]; congr 1; exact funext ih

/-- **General Boolean-Valued Double-Negation Retraction**: for any section `g : B → A` of
`f : Order.CompleteHeytingHom A B` into a complete Boolean algebra `B`, `glivenkoFactor f`
provides a retraction on `Heyting.Regular A` and `Forcing.BVSet B`. -/
theorem completeHeytingHom_doubleNeg_retract {A : Type v} {B : Type w} [Order.Frame A]
    [CompleteBooleanAlgebra B] (f : Order.CompleteHeytingHom A B)
    (g : Order.CompleteHeytingHom B A) (hfg : f.comp g = Order.CompleteHeytingHom.id B)
    (x : Forcing.BVSet.{u, w} B) :
    (glivenkoFactor f).comp (regularOfBooleanHom g) = Order.CompleteHeytingHom.id B ∧
      doubleNegMap (Forcing.BVSet.hvMap g x) = Forcing.BVSet.hvMap (regularOfBooleanHom g) x ∧
      Forcing.BVSet.hvMap (glivenkoFactor f) (doubleNegMap (Forcing.BVSet.hvMap g x)) = x := by
  refine ⟨by ext b; rw [Order.CompleteHeytingHom.comp_apply, regularOfBooleanHom_apply,
      glivenkoFactor_toRegular]; exact DFunLike.congr_fun hfg b, ?_, ?_⟩
  · induction x with
    | mk _ _ _ ih =>
      simp only [Forcing.BVSet.hvMap_mk, doubleNegMap_mk, regularOfBooleanHom_apply]
      congr 1; exact funext ih
  · rw [hvMap_glivenkoFactor_doubleNegMap, ← hvMap_comp_eq f g x, hfg, hvMap_id_eq]

/-- **Boolean Double-Negation Retraction Theorem**: for any frame `A` and any complete Heyting
homomorphism `f : Order.CompleteHeytingHom A Bool`, `glivenkoFactor f` retracts
`Order.CompleteHeytingHom.bool (Heyting.Regular A)` and recovers every `Bool`-valued name `x`
along `doubleNegMap`. -/
theorem completeHeytingHom_boolDoubleNeg_retract {A : Type v} [Order.Frame A]
    (f : Order.CompleteHeytingHom A Bool) (x : Forcing.BVSet.{u, 0} Bool) :
    f.comp (Order.CompleteHeytingHom.bool A) = Order.CompleteHeytingHom.id Bool ∧
      (glivenkoFactor f).comp (Order.CompleteHeytingHom.bool (Heyting.Regular A)) =
        Order.CompleteHeytingHom.id Bool ∧
      doubleNegMap (Forcing.BVSet.hvMap (Order.CompleteHeytingHom.bool A) x) =
        Forcing.BVSet.hvMap (Order.CompleteHeytingHom.bool (Heyting.Regular A)) x ∧
      Forcing.BVSet.hvMap (glivenkoFactor f)
        (doubleNegMap (Forcing.BVSet.hvMap (Order.CompleteHeytingHom.bool A) x)) = x := by
  have hfg : f.comp (Order.CompleteHeytingHom.bool A) = Order.CompleteHeytingHom.id Bool := by
    ext b; cases b <;> simp
  have hgen := completeHeytingHom_doubleNeg_retract f (Order.CompleteHeytingHom.bool A) hfg x
  rw [regularOfBooleanHom_bool A] at hgen
  exact ⟨hfg, hgen⟩

/-- Complete Heyting homomorphism `Fin 3 → Bool` sending `x ↦ decide (x ≠ 0)`. -/
def finThreeToBoolHom : Order.CompleteHeytingHom (Fin 3) Bool where
  toFun x := decide (x ≠ 0)
  map_sInf' S := by
    change decide (sInf S ≠ 0) = sInf ((fun x : Fin 3 ↦ decide (x ≠ 0)) '' S)
    by_cases h0 : (0 : Fin 3) ∈ S
    · have hf : false ∈ (fun x : Fin 3 ↦ decide (x ≠ 0)) '' S := ⟨0, h0, rfl⟩
      rw [le_bot_iff.mp (sInf_le h0), le_bot_iff.mp (sInf_le hf)]; rfl
    · have hs : sInf S ≠ 0 := fun hbot ↦ by
        have h1le : (1 : Fin 3) ≤ sInf S := le_sInf fun x hx ↦ by
          fin_cases x <;> [exact absurd hx h0; decide; decide]
        rw [hbot] at h1le; exact absurd h1le (by decide)
      have hrs : sInf ((fun x : Fin 3 ↦ decide (x ≠ 0)) '' S) = true := top_unique <| le_sInf <| by
        rintro _ ⟨x, hx, rfl⟩; fin_cases x <;> [exact absurd hx h0; decide; decide]
      rw [decide_eq_true hs, hrs]
  map_sSup' S := by
    change decide (sSup S ≠ 0) = sSup ((fun x : Fin 3 ↦ decide (x ≠ 0)) '' S)
    by_cases hex : ∃ x ∈ S, x ≠ (0 : Fin 3)
    · obtain ⟨x, hx, hx0⟩ := hex
      have h1x : (1 : Fin 3) ≤ x := by fin_cases x <;> [exact absurd rfl hx0; decide; decide]
      have hs : sSup S ≠ 0 := fun hbot ↦
        absurd (hbot ▸ (h1x.trans (le_sSup hx))) (by decide : ¬ (1 : Fin 3) ≤ 0)
      have ht : true ∈ (fun x : Fin 3 ↦ decide (x ≠ 0)) '' S := ⟨x, hx, decide_eq_true hx0⟩
      rw [decide_eq_true hs, top_unique (le_sSup ht)]; rfl
    · have hs : sSup S = 0 := le_bot_iff.mp <| sSup_le fun x hx ↦ by
        by_contra hne; exact hex ⟨x, hx, fun h ↦ hne (h ▸ le_rfl)⟩
      have hrs : sSup ((fun y : Fin 3 ↦ decide (y ≠ 0)) '' S) = false := le_bot_iff.mp <|
        sSup_le <| by
          rintro _ ⟨y, hy, rfl⟩
          have hy0 : y = 0 := not_not.mp fun hne ↦ hex ⟨y, hy, hne⟩
          simp [hy0]
      rw [decide_eq_false (not_not.mpr hs), hrs]
  map_himp' a b := by fin_cases a <;> fin_cases b <;> decide

theorem finThreeToBoolHom_def : ⇑finThreeToBoolHom = fun x : Fin 3 ↦ decide (x ≠ 0) := by rfl

@[simp, grind =]
theorem finThreeToBoolHom_apply (x : Fin 3) : finThreeToBoolHom x = decide (x ≠ 0) := by rfl

/-- Nontrivial witness on the non-Boolean frame `Fin 3`: `finThreeToBoolHom` fails injectivity on
`Fin 3`, whereas `glivenkoFactor finThreeToBoolHom` is injective and retracts
`Forcing.BVSet.checkZF (B := Bool) ∅`. -/
theorem finThree_not_boolean_and_hom_witness :
    ((1 : Fin 3) ⊔ (1 : Fin 3)ᶜ ≠ ⊤) ∧
      ¬ Function.Injective finThreeToBoolHom ∧
      Function.Injective (glivenkoFactor finThreeToBoolHom) ∧
      (glivenkoFactor finThreeToBoolHom).comp
          (Order.CompleteHeytingHom.bool (Heyting.Regular (Fin 3))) =
        Order.CompleteHeytingHom.id Bool ∧
      Forcing.BVSet.hvMap (glivenkoFactor finThreeToBoolHom)
          (doubleNegMap (Forcing.BVSet.hvMap (Order.CompleteHeytingHom.bool (Fin 3))
            (Forcing.BVSet.checkZF (B := Bool) ∅))) =
        Forcing.BVSet.checkZF (B := Bool) ∅ := by
  have hc1 : (1 : Fin 3)ᶜ = 0 := by
    have h : (1 : Fin 3) ⊓ (1 : Fin 3)ᶜ = 0 := inf_compl_eq_bot
    generalize (1 : Fin 3)ᶜ = c at h
    fin_cases c <;> first | rfl | exact absurd h (by decide)
  have hgi : Function.Injective (glivenkoFactor finThreeToBoolHom) := by
    rintro r₁ r₂ hr
    rw [glivenkoFactor_apply, glivenkoFactor_apply, finThreeToBoolHom_apply,
      finThreeToBoolHom_apply] at hr
    rcases r₁ with ⟨a, ha⟩; rcases r₂ with ⟨b, hb⟩; apply Heyting.Regular.coe_injective
    have hc0 : (0 : Fin 3)ᶜ = 2 := compl_bot
    have h1 : (1 : Fin 3)ᶜᶜ = 2 := by rw [hc1, hc0]
    have hne1 : a ≠ 1 := fun h1a ↦ by subst h1a; exact absurd (ha.eq.symm.trans h1) (by decide)
    have hne2 : b ≠ 1 := fun h1b ↦ by subst h1b; exact absurd (hb.eq.symm.trans h1) (by decide)
    change decide (a ≠ 0) = decide (b ≠ 0) at hr
    fin_cases a <;> fin_cases b <;> simp_all
  have hret := completeHeytingHom_boolDoubleNeg_retract finThreeToBoolHom
    (Forcing.BVSet.checkZF (B := Bool) ∅)
  exact ⟨by rw [hc1]; decide, fun h ↦ absurd (h (by simp : finThreeToBoolHom 1 =
      finThreeToBoolHom 2)) (by decide), hgi, hret.2.1, hret.2.2.2⟩

end DoubleNegMapAndRetract

/-! ### 2. Internal Cohen Forcing Poset Bridge (`CohenForcingCond`) -/

section CohenForcingCondBridge

/-- Typed condition wrapper around `M.cohenForcingPoset I`, equipped with the reverse-inclusion
partial order `q ≤ p ↔ p.val ⊆ q.val`. -/
@[ext]
structure CohenForcingCond (M : ZFClass.{u}) (I : ZFSet.{u}) where
  /-- Underlying `ZFSet` partial function in `M.cohenForcingPoset I`. -/
  val : ZFSet.{u}
  /-- Membership witness in `M.cohenForcingPoset I`. -/
  mem_poset : val ∈ M.cohenForcingPoset I

instance instPartialOrderCohenForcingCond (M : ZFClass.{u}) (I : ZFSet.{u}) :
    PartialOrder (CohenForcingCond M I) where
  le q p := p.val ⊆ q.val
  le_refl _ _ h := h
  le_trans _ _ _ hrq hqp := hqp.trans hrq
  le_antisymm _ _ hqp hpq := CohenForcingCond.ext (hpq.antisymm hqp)

theorem cohenForcingCond_le_def {M : ZFClass.{u}} {I : ZFSet.{u}}
    {q p : CohenForcingCond M I} : (q ≤ p) = (p.val ⊆ q.val) := by rfl

@[simp, grind =]
theorem cohenForcingCond_le_iff {M : ZFClass.{u}} {I : ZFSet.{u}}
    {q p : CohenForcingCond M I} : q ≤ p ↔ p.val ⊆ q.val := by rfl

/-- Compatibility of the reverse-inclusion partial order on `CohenForcingCond M I` with the
internal relation `M.cohenForcingLe I`. -/
theorem mem_le_iff {M : ZFClass.{u}} {I : ZFSet.{u}} {q p : CohenForcingCond M I} :
    q ≤ p ↔ ZFSet.pair q.val p.val ∈ M.cohenForcingLe I :=
  (ZFClass.pair_mem_cohenForcingLe_iff (M := M) (I := I)).trans
    ⟨fun ⟨_, _, hsub⟩ ↦ hsub, fun hsub ↦ ⟨q.mem_poset, p.mem_poset, hsub⟩⟩ |>.symm

/-- Canonical top condition `∅` in `CohenForcingCond M I` for any `ZF`-model class `M`. -/
def cohenTop {M : ZFClass.{u}} {I : ZFSet.{u}} (hZF : M.IsZFModel) : CohenForcingCond M I :=
  ⟨∅, ZFClass.empty_mem_cohenForcingPoset hZF I⟩

theorem cohenTop_def {M : ZFClass.{u}} {I : ZFSet.{u}} (hZF : M.IsZFModel) :
    (cohenTop hZF : CohenForcingCond M I) = ⟨∅, ZFClass.empty_mem_cohenForcingPoset hZF I⟩ := by
  rfl

@[simp, grind =]
theorem val_cohenTop {M : ZFClass.{u}} {I : ZFSet.{u}} (hZF : M.IsZFModel) :
    (cohenTop hZF : CohenForcingCond M I).val = ∅ := by rfl

theorem isTop_cohenTop {M : ZFClass.{u}} {I : ZFSet.{u}} (hZF : M.IsZFModel) :
    IsTop (cohenTop hZF : CohenForcingCond M I) := fun _ ↦ by
  rw [cohenForcingCond_le_iff, val_cohenTop]; exact ZFSet.empty_subset _

instance instOrderTopCohenForcingCond (M : ZFClass.{u}) (I : ZFSet.{u})
    [hZF : Fact M.IsZFModel] : OrderTop (CohenForcingCond M I) where
  top := cohenTop hZF.out
  le_top := isTop_cohenTop hZF.out

@[simp]
theorem val_top_cohenForcingCond (M : ZFClass.{u}) (I : ZFSet.{u}) [Fact M.IsZFModel] :
    (⊤ : CohenForcingCond M I).val = ∅ := by rfl

theorem top_eq_cohenTop (M : ZFClass.{u}) (I : ZFSet.{u}) [hZF : Fact M.IsZFModel] :
    (⊤ : CohenForcingCond M I) = cohenTop hZF.out := by rfl

private lemma empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm

private lemma cohenForcingCond_pair_eq_cases {M : ZFClass.{u}} {I : ZFSet.{u}}
    (p : CohenForcingCond M I) {x y : ZFSet.{u}} (hxy : ZFSet.pair x y ∈ p.val) :
    x ∈ I ∧ (y = ∅ ∨ y = {∅}) := by
  obtain ⟨hxI, hy2⟩ := ZFSet.pair_mem_prod.mp
    ((ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset).1 hxy)
  rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hy2; exact ⟨hxI, hy2⟩

private lemma cohenForcingCond_val_isPartialFunc {M : ZFClass.{u}} {I : ZFSet.{u}}
    (p : CohenForcingCond M I) : ZFSet.IsPartialFunc p.val :=
  (ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset).2.2.1

private lemma cohenForcingCond_dom_finite {M : ZFClass.{u}} {I : ZFSet.{u}}
    (hZF : M.IsZFModel) (p : CohenForcingCond M I) :
    ({x : ZFSet.{u} | x ∈ p.val.dom} : Set ZFSet.{u}).Finite := by
  have hcard := (hZF.isModelFinite_iff_card_lt_aleph0.mp
    (ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset).2.2.2).2
  have hlt : #↥p.val.dom < (ℵ₀ : Cardinal.{u + 1}) := by
    rw [ZFSet.cardinalMk_coe_sort]; exact Cardinal.lift_lt_aleph0.mpr hcard
  exact Cardinal.lt_aleph0_iff_set_finite.mp hlt

private lemma pair_singleton_mem_iff_of_partialFunc {p : ZFSet.{u}} (hp : ZFSet.IsPartialFunc p)
    {a y : ZFSet.{u}} (hy : y = ∅ ∨ y = {∅}) (hpy : ZFSet.pair a y ∈ p) :
    @decide (ZFSet.pair a ({∅} : ZFSet.{u}) ∈ p) (Classical.propDecidable _) =
      @decide (y = {∅}) (Classical.propDecidable _) := by
  classical
  rcases hy with rfl | rfl
  · have hnot : ZFSet.pair a ({∅} : ZFSet.{u}) ∉ p := fun hm ↦
      empty_ne_singleton_empty (hp.2 a ∅ {∅} hpy hm)
    simp [decide_eq_false hnot, empty_ne_singleton_empty]
  · simp [hpy]

private noncomputable def condToAddPoset {I : ZFSet.{u}}
    (p : CohenForcingCond (Set.univ : ZFClass.{u}) I) :
    Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool where
  toPFun a := ⟨a.1 ∈ p.val.dom, fun _ ↦
    @decide (ZFSet.pair a.1 ({∅} : ZFSet.{u}) ∈ p.val) (Classical.propDecidable _)⟩
  card_dom_lt := by
    have : Finite {x : ZFSet.{u} // x ∈ p.val.dom} :=
      (cohenForcingCond_dom_finite ZFClass.isZFModel_univ p).to_subtype
    refine Cardinal.lt_aleph0_iff_finite.mpr (Finite.of_injective
      (fun a ↦ (⟨a.1.1, a.2⟩ : {x : ZFSet.{u} // x ∈ p.val.dom})) fun ⟨⟨a₁, _⟩, _⟩ ⟨⟨a₂, _⟩, _⟩ h ↦
        by obtain rfl := congrArg Subtype.val h; rfl)

private lemma mem_condToAddPoset_iff {I : ZFSet.{u}}
    (p : CohenForcingCond Set.univ I) (x : {x : ZFSet.{u} // x ∈ I}) (b : Bool) :
    b ∈ (condToAddPoset p).toPFun x ↔ ZFSet.pair x.1 (cond b {∅} ∅) ∈ p.val := by
  classical
  have hmem : b ∈ (condToAddPoset p).toPFun x ↔
      x.1 ∈ p.val.dom ∧
        @decide (ZFSet.pair x.1 ({∅} : ZFSet.{u}) ∈ p.val) (Classical.propDecidable _) = b := by
    rw [condToAddPoset, Part.mem_mk_iff, exists_prop]
  rw [hmem]
  constructor
  · rintro ⟨hxdom, hb⟩
    obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp hxdom
    have hdec := pair_singleton_mem_iff_of_partialFunc (cohenForcingCond_val_isPartialFunc p)
      (cohenForcingCond_pair_eq_cases p hy).2 hy
    rw [hb] at hdec
    cases b
    · rcases (cohenForcingCond_pair_eq_cases p hy).2 with rfl | rfl
      · exact hy
      · simp at hdec
    · exact of_decide_eq_true hb
  · intro hp
    have hdec := pair_singleton_mem_iff_of_partialFunc (cohenForcingCond_val_isPartialFunc p)
      (cohenForcingCond_pair_eq_cases p hp).2 hp
    refine ⟨ZFSet.mem_dom_iff.mpr ⟨cond b {∅} ∅, hp⟩, ?_⟩
    rw [hdec]; cases b <;> simp [empty_ne_singleton_empty]

private noncomputable def addPosetToCondVal {I : ZFSet.{u}}
    (f : Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool) : ZFSet.{u} :=
  (I.prod ({∅, {∅}} : ZFSet.{u})).sep fun z ↦
    ∃ (x : {x : ZFSet.{u} // x ∈ I}) (b : Bool),
      z = ZFSet.pair x.1 (cond b {∅} ∅) ∧ b ∈ f.toPFun x

private lemma addPosetToCondVal_mem {I : ZFSet.{u}}
    (f : Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool) :
    addPosetToCondVal f ∈ ZFClass.cohenForcingPoset Set.univ I := by
  rw [ZFClass.mem_cohenForcingPoset_iff (M := Set.univ)]
  refine ⟨ZFSet.sep_subset, trivial, ⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩, ?_⟩
  · obtain ⟨_, x, b, rfl, _⟩ := ZFSet.mem_sep.mp hz; exact ⟨x.1, cond b {∅} ∅, rfl⟩
  · obtain ⟨_, x₁, c₁, hEq₁, hc₁⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂, c₂, hEq₂, hc₂⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨hxa₁, hy₁⟩ := ZFSet.pair_injective hEq₁
    obtain ⟨hxa₂, hy₂⟩ := ZFSet.pair_injective hEq₂
    have hxEq : x₁ = x₂ := Subtype.ext (hxa₁.symm.trans hxa₂); subst hxEq
    have hcEq : c₁ = c₂ := Part.mem_unique hc₁ hc₂; subst hcEq
    exact hy₁.trans hy₂.symm
  · rw [ZFClass.isZFModel_univ.isModelFinite_iff_card_lt_aleph0]
    refine ⟨trivial, ?_⟩
    have : Finite f.toPFun.Dom := (Cardinal.lt_aleph0_iff_set_finite.mp f.card_dom_lt).to_subtype
    let g : ↥f.toPFun.Dom → ↥(addPosetToCondVal f).dom := fun x ↦
      ⟨x.1.1, ZFSet.mem_dom_iff.mpr ⟨cond (f.toPFun.fn x.1 x.2) {∅} ∅,
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨x.1.2, by cases f.toPFun.fn x.1 x.2 <;> simp⟩,
          x.1, f.toPFun.fn x.1 x.2, rfl, Part.get_mem x.2⟩⟩⟩
    have hsurj : Function.Surjective g := fun ⟨a, ha⟩ ↦ by
      obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp ha
      obtain ⟨_, x, b, hEq, hb⟩ := ZFSet.mem_sep.mp hy
      exact ⟨⟨x, (PFun.mem_dom f.toPFun x).mpr ⟨b, hb⟩⟩,
        Subtype.ext (ZFSet.pair_injective hEq).1.symm⟩
    have : Finite ↥(addPosetToCondVal f).dom := Finite.of_surjective g hsurj
    have hcard_lt : #↥(addPosetToCondVal f).dom < (ℵ₀ : Cardinal.{u + 1}) :=
      Cardinal.lt_aleph0_iff_finite.mpr inferInstance
    rw [ZFSet.cardinalMk_coe_sort] at hcard_lt; exact Cardinal.lift_lt_aleph0.mp hcard_lt

/-- Order isomorphism identifying the `Set.univ` internal Cohen forcing poset
`CohenForcingCond Set.univ I` with `Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool`. -/
noncomputable def cohenForcingCondUnivOrderIso (I : ZFSet.{u}) :
    CohenForcingCond Set.univ I ≃o Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool where
  toFun := condToAddPoset
  invFun f := ⟨addPosetToCondVal f, addPosetToCondVal_mem f⟩
  left_inv p := by
    apply CohenForcingCond.ext; ext z
    change z ∈ addPosetToCondVal (condToAddPoset p) ↔ z ∈ p.val
    rw [addPosetToCondVal, ZFSet.mem_sep]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, x, b, rfl, hb⟩; exact (mem_condToAddPoset_iff p x b).mp hb
    · obtain ⟨a, b, rfl⟩ := (cohenForcingCond_val_isPartialFunc p).1 z hz
      obtain ⟨haI, hy⟩ := cohenForcingCond_pair_eq_cases p hz
      rcases hy with rfl | rfl
      · exact ⟨(ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset).1 hz,
          ⟨a, haI⟩, false, rfl, (mem_condToAddPoset_iff p ⟨a, haI⟩ false).mpr hz⟩
      · exact ⟨(ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset).1 hz,
          ⟨a, haI⟩, true, rfl, (mem_condToAddPoset_iff p ⟨a, haI⟩ true).mpr hz⟩
  right_inv f := by
    apply Forcing.AddPoset.ext; funext x; apply Part.ext'
    · rw [Part.dom_iff_mem, Part.dom_iff_mem]
      simp only [mem_condToAddPoset_iff, addPosetToCondVal, ZFSet.mem_sep]
      refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨c, hc⟩ ↦
        ⟨c, ZFSet.pair_mem_prod.mpr ⟨x.2, by cases c <;> simp⟩, x, c, rfl, hc⟩⟩
      obtain ⟨_, x', c, hEq, hc⟩ := hb
      exact ⟨c, Subtype.ext (ZFSet.pair_injective hEq).1 ▸ hc⟩
    · intro hL hR
      obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hL
      have h1 : (condToAddPoset ⟨addPosetToCondVal f, addPosetToCondVal_mem f⟩).toPFun.fn x hL =
          b := Part.get_eq_of_mem hb hL
      have hb' := (mem_condToAddPoset_iff _ _ _).mp hb
      change ZFSet.pair x.1 (cond b {∅} ∅) ∈ addPosetToCondVal f at hb'
      unfold addPosetToCondVal at hb'
      rw [ZFSet.mem_sep] at hb'
      obtain ⟨_, x', c, hEq, hc⟩ := hb'
      have hbc : b = c := by
        cases b <;> cases c <;> simp_all [empty_ne_singleton_empty, empty_ne_singleton_empty.symm]
      exact h1.trans (hbc.trans (Part.get_eq_of_mem (Subtype.ext
        (ZFSet.pair_injective hEq).1.symm ▸ hc) hR).symm)
  map_rel_iff' {q p} := by
    change condToAddPoset q ≤ condToAddPoset p ↔ p.val ⊆ q.val
    rw [Forcing.AddPoset.le_iff_forall_mem]
    refine ⟨fun h z hz ↦ ?_, fun hpq x b hx ↦ (mem_condToAddPoset_iff q x b).mpr
      (hpq ((mem_condToAddPoset_iff p x b).mp hx))⟩
    obtain ⟨a, b, rfl⟩ := (cohenForcingCond_val_isPartialFunc p).1 z hz
    obtain ⟨haI, hb⟩ := cohenForcingCond_pair_eq_cases p hz
    rcases hb with rfl | rfl
    · exact (mem_condToAddPoset_iff q ⟨a, haI⟩ false).mp
        (h ⟨a, haI⟩ false ((mem_condToAddPoset_iff p ⟨a, haI⟩ false).mpr hz))
    · exact (mem_condToAddPoset_iff q ⟨a, haI⟩ true).mp
        (h ⟨a, haI⟩ true ((mem_condToAddPoset_iff p ⟨a, haI⟩ true).mpr hz))

@[simp]
theorem mem_toPFun_cohenForcingCondUnivOrderIso_iff {I : ZFSet.{u}}
    (p : CohenForcingCond Set.univ I) (x : {x : ZFSet.{u} // x ∈ I}) (b : Bool) :
    b ∈ (cohenForcingCondUnivOrderIso I p).toPFun x ↔
      ZFSet.pair x.1 (cond b {∅} ∅) ∈ p.val := mem_condToAddPoset_iff p x b

private lemma mem_cohenForcingPoset_union {M : ZFClass.{u}} {I : ZFSet.{u}}
    (hZF : M.IsZFModel) {p q : CohenForcingCond M I}
    (hagree : ∀ x y₁ y₂ : ZFSet.{u},
      ZFSet.pair x y₁ ∈ p.val → ZFSet.pair x y₂ ∈ q.val → y₁ = y₂) :
    p.val ∪ q.val ∈ M.cohenForcingPoset I := by
  have hp := ZFClass.mem_cohenForcingPoset_iff.mp p.mem_poset
  have hq := ZFClass.mem_cohenForcingPoset_iff.mp q.mem_poset
  rw [ZFClass.mem_cohenForcingPoset_iff]
  refine ⟨fun z hz ↦ (ZFSet.mem_union.mp hz).elim (hp.1 ·) (hq.1 ·),
    hZF.isRudimentaryClosed.union_mem hp.2.1 hq.2.1,
    ⟨fun z hz ↦ (ZFSet.mem_union.mp hz).elim (hp.2.2.1.1 z) (hq.2.2.1.1 z),
      fun a b₁ b₂ h1 h2 ↦ ?_⟩, ?_⟩
  · rcases ZFSet.mem_union.mp h1 with h1p | h1q <;> rcases ZFSet.mem_union.mp h2 with h2p | h2q
    · exact hp.2.2.1.2 a b₁ b₂ h1p h2p
    · exact hagree a b₁ b₂ h1p h2q
    · exact (hagree a b₂ b₁ h2p h1q).symm
    · exact hq.2.2.1.2 a b₁ b₂ h1q h2q
  · have hdom : (p.val ∪ q.val).dom = p.val.dom ∪ q.val.dom := by
      ext a; simp only [ZFSet.mem_dom_iff, ZFSet.mem_union]
      exact ⟨fun ⟨b, hb⟩ ↦ hb.elim (fun h ↦ .inl ⟨b, h⟩) (fun h ↦ .inr ⟨b, h⟩),
        fun h ↦ h.elim (fun ⟨b, h⟩ ↦ ⟨b, .inl h⟩) (fun ⟨b, h⟩ ↦ ⟨b, .inr h⟩)⟩
    rw [hdom]; exact hZF.isModelFinite_union hp.2.2.2 hq.2.2.2

private lemma mem_cond_of_optVal_eq {M : ZFClass.{u}} {I : ZFSet.{u}}
    {p q : CohenForcingCond M I} {a b : ZFSet.{u}} (hab : ZFSet.pair a b ∈ p.val)
    (haq : a ∈ q.val.dom)
    (heq : @decide (ZFSet.pair a ({∅} : ZFSet.{u}) ∈ p.val) (Classical.propDecidable _) =
      @decide (ZFSet.pair a ({∅} : ZFSet.{u}) ∈ q.val) (Classical.propDecidable _)) :
    ZFSet.pair a b ∈ q.val := by
  classical
  obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp haq
  have hdp := pair_singleton_mem_iff_of_partialFunc (cohenForcingCond_val_isPartialFunc p)
    (cohenForcingCond_pair_eq_cases p hab).2 hab
  have hdq := pair_singleton_mem_iff_of_partialFunc (cohenForcingCond_val_isPartialFunc q)
    (cohenForcingCond_pair_eq_cases q hy).2 hy
  have hdec := (hdp.symm.trans heq).trans hdq
  rcases (cohenForcingCond_pair_eq_cases p hab).2 with rfl | rfl <;>
    rcases (cohenForcingCond_pair_eq_cases q hy).2 with rfl | rfl
  · exact hy
  · exact absurd (by simpa using hdec) empty_ne_singleton_empty
  · exact absurd (by simpa using hdec) empty_ne_singleton_empty
  · exact hy

/-- **Knaster Property of Internal Cohen Forcing**: for every `ZF`-model class `M` and set `I`,
`CohenForcingCond M I` satisfies `Forcing.IsKnaster` via Shanin's finite-support Δ-system lemma
`Forcing.exists_uncountable_sunflower_agree_on_core_of_ext`. -/
theorem isKnaster_cohenForcingCond {M : ZFClass.{u}} (hZF : M.IsZFModel) (I : ZFSet.{u}) :
    Forcing.IsKnaster (CohenForcingCond M I) := by
  classical
  refine ⟨fun S hS ↦ ?_⟩
  let supp : CohenForcingCond M I → Set ZFSet.{u} := fun p ↦ {x : ZFSet.{u} | x ∈ p.val.dom}
  let val : CohenForcingCond M I → ZFSet.{u} → Option Bool := fun p x ↦
    if x ∈ p.val.dom then some (decide (ZFSet.pair x ({∅} : ZFSet.{u}) ∈ p.val)) else none
  have hval_eq : ∀ {p q : CohenForcingCond M I} {a : ZFSet.{u}},
      a ∈ p.val.dom → a ∈ q.val.dom → val p a = val q a →
      decide (ZFSet.pair a ({∅} : ZFSet.{u}) ∈ p.val) =
        decide (ZFSet.pair a ({∅} : ZFSet.{u}) ∈ q.val) := by
    intro p q a hp hq hv; dsimp only [val] at hv
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hq h)] at hv
    exact Option.some.inj hv
  have hext : ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S →
      (supp p = supp q ∧ ∀ x ∈ supp p, val p x = val q x) → p = q := by
    intro p _ q _ ⟨hsupp, hval⟩
    apply CohenForcingCond.ext; ext z
    constructor
    · intro hz
      obtain ⟨a, b, rfl⟩ := (cohenForcingCond_val_isPartialFunc p).1 z hz
      have hp : a ∈ p.val.dom := ZFSet.mem_dom_iff.mpr ⟨b, hz⟩
      have hq : a ∈ q.val.dom := show a ∈ supp q from hsupp ▸ (hp : a ∈ supp p)
      exact mem_cond_of_optVal_eq hz hq (hval_eq hp hq (hval a hp))
    · intro hz
      obtain ⟨a, b, rfl⟩ := (cohenForcingCond_val_isPartialFunc q).1 z hz
      have hq : a ∈ q.val.dom := ZFSet.mem_dom_iff.mpr ⟨b, hz⟩
      have hp : a ∈ p.val.dom := show a ∈ supp p from hsupp.symm ▸ (hq : a ∈ supp q)
      exact mem_cond_of_optVal_eq hz hp (hval_eq hp hq (hval a hp)).symm
  obtain ⟨r, _, T, hTS, hTunc, hTsun⟩ := Forcing.exists_uncountable_sunflower_agree_on_core_of_ext
    hS (fun p _ ↦ cohenForcingCond_dom_finite hZF p) val hext
  refine ⟨T, hTS, hTunc, fun p hp q hq hpq ↦ ?_⟩
  have hagree : ∀ x y₁ y₂ : ZFSet.{u},
      ZFSet.pair x y₁ ∈ p.val → ZFSet.pair x y₂ ∈ q.val → y₁ = y₂ := fun x y₁ y₂ h1 h2 ↦ by
    have hp' : x ∈ p.val.dom := ZFSet.mem_dom_iff.mpr ⟨y₁, h1⟩
    have hq' : x ∈ q.val.dom := ZFSet.mem_dom_iff.mpr ⟨y₂, h2⟩
    have hxr : x ∈ r := (hTsun hp hq hpq).1 ▸ (⟨hp', hq'⟩ : x ∈ supp p ∩ supp q)
    have h1q := mem_cond_of_optVal_eq h1 hq' (hval_eq hp' hq' ((hTsun hp hq hpq).2 x hxr))
    exact (cohenForcingCond_val_isPartialFunc q).2 x y₁ y₂ h1q h2
  exact Forcing.compat_iff.mpr ⟨⟨p.val ∪ q.val, mem_cohenForcingPoset_union hZF hagree⟩,
    fun _ ↦ ZFSet.mem_union.mpr ∘ .inl, fun _ ↦ ZFSet.mem_union.mpr ∘ .inr⟩

theorem hasCCC_cohenForcingCond {M : ZFClass.{u}} (hZF : M.IsZFModel) (I : ZFSet.{u}) :
    Forcing.HasCCC (CohenForcingCond M I) :=
  (isKnaster_cohenForcingCond hZF I).hasCCC

theorem isProper_cohenForcingCond {M : ZFClass.{u}} (hZF : M.IsZFModel) (I : ZFSet.{u}) :
    Forcing.IsProper (CohenForcingCond M I) :=
  (hasCCC_cohenForcingCond hZF I).isProper

theorem hasKnasterCondition_cohenForcingCond {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (I : ZFSet.{u}) : Order.HasKnasterCondition (CohenForcingCond M I) :=
  Order.HasKnasterCondition.ofForcingIsKnaster (isKnaster_cohenForcingCond hZF I)

/-- When `{x : ZFSet.{u} // x ∈ I}` is countable, `CohenForcingCond Set.univ I` is countable. -/
theorem countable_cohenForcingCond_univ (I : ZFSet.{u}) [Countable {x : ZFSet.{u} // x ∈ I}] :
    Countable (CohenForcingCond Set.univ I) := by
  classical
  let e := cohenForcingCondUnivOrderIso I
  let toFS : Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool →
      Finset ({x : ZFSet.{u} // x ∈ I} × Bool) := fun f ↦
    let hfin : ({z : {x : ZFSet.{u} // x ∈ I} × Bool | z.2 ∈ f.toPFun z.1}).Finite := by
      have hdom : f.toPFun.Dom.Finite := Cardinal.lt_aleph0_iff_set_finite.mp f.card_dom_lt
      refine (hdom.image fun x ↦ @dite ({x : ZFSet.{u} // x ∈ I} × Bool) (x ∈ f.toPFun.Dom)
        (Classical.propDecidable _) (fun h ↦ (x, f.toPFun.fn x h))
        (fun _ ↦ (x, false))).subset ?_
      rintro ⟨x, b⟩ hb
      have hx : x ∈ f.toPFun.Dom := (PFun.mem_dom f.toPFun x).mpr ⟨b, hb⟩
      refine ⟨x, hx, ?_⟩
      simp [hx, Part.get_eq_of_mem hb hx]
    hfin.toFinset
  have hinj : Function.Injective (fun p ↦ toFS (e p)) := fun p q hpq ↦ by
    dsimp only at hpq
    apply e.injective; apply Forcing.AddPoset.ext; funext x; apply Part.ext'
    · rw [Part.dom_iff_mem, Part.dom_iff_mem]
      constructor <;> rintro ⟨b, hb⟩
      · have hmem : (x, b) ∈ toFS (e p) := (Set.Finite.mem_toFinset _).mpr hb
        rw [hpq] at hmem; exact ⟨b, (Set.Finite.mem_toFinset _).mp hmem⟩
      · have hmem : (x, b) ∈ toFS (e q) := (Set.Finite.mem_toFinset _).mpr hb
        rw [← hpq] at hmem; exact ⟨b, (Set.Finite.mem_toFinset _).mp hmem⟩
    · intro hp hq
      have hmem : (x, ((e p).toPFun x).get hp) ∈ toFS (e p) :=
        (Set.Finite.mem_toFinset _).mpr (Part.get_mem hp)
      rw [hpq] at hmem
      exact (Part.get_eq_of_mem ((Set.Finite.mem_toFinset _).mp hmem) hq).symm
  exact Function.Injective.countable hinj

/-- **Internal Cohen Forcing Chain-Condition and Knaster Bridge**: for every `ZF`-model class `M`
and set `I`, `CohenForcingCond M I` satisfies `IsKnaster`, `HasCCC`, `IsProper`, and
`HasKnasterCondition`; over `Set.univ` with countable `{x : ZFSet.{u} // x ∈ I}`, it is countable
and order-isomorphic to `Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool`. -/
theorem cohenForcingPoset_countableCCC_knaster {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (I : ZFSet.{u}) :
    (Forcing.IsKnaster (CohenForcingCond M I) ∧
      Forcing.HasCCC (CohenForcingCond M I) ∧
      Forcing.IsProper (CohenForcingCond M I) ∧
      Order.HasKnasterCondition (CohenForcingCond M I)) ∧
    (M = Set.univ → Countable {x : ZFSet.{u} // x ∈ I} →
      Countable (CohenForcingCond Set.univ I) ∧
      ∃ e : CohenForcingCond Set.univ I ≃o
          Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool,
        Forcing.IsKnaster (Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool) ∧
        Forcing.HasCCC (Forcing.AddPoset ℵ₀ {x : ZFSet.{u} // x ∈ I} Bool) ∧
        ∀ p q, Forcing.Compat p q ↔ Forcing.Compat (e p) (e q)) := by
  refine ⟨⟨isKnaster_cohenForcingCond hZF I, hasCCC_cohenForcingCond hZF I,
    isProper_cohenForcingCond hZF I, hasKnasterCondition_cohenForcingCond hZF I⟩,
    fun _ hcnt ↦ ?_⟩
  have : Countable {x : ZFSet.{u} // x ∈ I} := hcnt
  let e := cohenForcingCondUnivOrderIso I
  refine ⟨countable_cohenForcingCond_univ I, e, inferInstance, inferInstance, fun p q ↦ ?_⟩
  exact ⟨fun ⟨r, hrp, hrq⟩ ↦ ⟨e r, e.monotone hrp, e.monotone hrq⟩,
    fun ⟨r, hrp, hrq⟩ ↦ ⟨e.symm r, e.symm_apply_le.mpr hrp, e.symm_apply_le.mpr hrq⟩⟩

end CohenForcingCondBridge

/-! ### 3. Generic Cohen Subsets, Distinct Slices, and `Forcing.cohenRealName` Bridge -/

section CohenGenericSubsets

/-- Internal bit-decision dense set `{p ∈ M.cohenForcingPoset I | i ∈ p.dom}` inside `M`. -/
noncomputable def cohenBitDenseSet (M : ZFClass.{u}) (I i : ZFSet.{u}) : ZFSet.{u} :=
  (M.cohenForcingPoset I).sep fun p ↦ i ∈ p.dom

theorem cohenBitDenseSet_def (M : ZFClass.{u}) (I i : ZFSet.{u}) :
    cohenBitDenseSet M I i = (M.cohenForcingPoset I).sep fun p ↦ i ∈ p.dom := by rfl

@[simp, grind =]
theorem mem_cohenBitDenseSet_iff {M : ZFClass.{u}} {I i p : ZFSet.{u}} :
    p ∈ cohenBitDenseSet M I i ↔ p ∈ M.cohenForcingPoset I ∧ i ∈ p.dom := by
  rw [cohenBitDenseSet_def, ZFSet.mem_sep]

theorem cohenBitDenseSet_subset (M : ZFClass.{u}) (I i : ZFSet.{u}) :
    cohenBitDenseSet M I i ⊆ M.cohenForcingPoset I := by
  rw [cohenBitDenseSet_def]; exact ZFSet.sep_subset

theorem cohenBitDenseSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I i : ZFSet.{u}}
    (hIM : I ∈ M) (hiM : i ∈ M) : cohenBitDenseSet M I i ∈ M := by
  let htr := hZF.isTransitiveClass
  have hdef : M.StDef 1 (fun xs ↦ i ∈ (xs 0).1.dom) :=
    ZFClass.StDef.congr (fun xs ↦ by
      simp only [ZFSet.mem_dom_iff, Matrix.cons_val_zero]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨⟨b, ZFClass.pair_right_mem htr (htr.mem_of_mem (xs 0).2 hb)⟩, hb⟩,
        fun ⟨b, hb⟩ ↦ ⟨b.1, hb⟩⟩) <| ZFClass.StDef.ex ((ZFClass.isDef_pairMem htr).fix ⟨i, hiM⟩)
  rw [cohenBitDenseSet_def]
  exact hdef.sep_mem htr hZF.satisfiesComprehension (hZF.cohenForcingPoset_mem hIM)

private lemma insert_mem_cohenForcingPoset {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {I p a v : ZFSet.{u}} (hp : p ∈ M.cohenForcingPoset I) (haI : a ∈ I) (haM : a ∈ M)
    (haDom : a ∉ p.dom) (hv2 : v ∈ ({∅, {∅}} : ZFSet.{u})) (hvM : v ∈ M) :
    insert (ZFSet.pair a v) p ∈ M.cohenForcingPoset I := by
  obtain ⟨hpsub, hpM, hpPF, hpFin⟩ := ZFClass.mem_cohenForcingPoset_iff.mp hp
  rw [ZFClass.mem_cohenForcingPoset_iff]
  refine ⟨fun z hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
      (· ▸ ZFSet.pair_mem_prod.mpr ⟨haI, hv2⟩) (hpsub ·),
    hZF.isRudimentaryClosed.insert_mem (hZF.isRudimentaryClosed.pair_mem haM hvM) hpM,
    hpPF.insert_mem_iff haDom, ?_⟩
  have hdom : (insert (ZFSet.pair a v) p).dom = insert a p.dom := by
    ext u; rw [ZFSet.mem_dom_iff, ZFSet.mem_insert_iff, ZFSet.mem_dom_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ (ZFSet.mem_insert_iff.mp hw).elim
        (fun h ↦ .inl (ZFSet.pair_injective h).1) (fun h ↦ .inr ⟨w, h⟩),
      fun h ↦ h.elim (fun hu ↦ ⟨v, ZFSet.mem_insert_iff.mpr (.inl (hu ▸ rfl))⟩)
        (fun ⟨w, hw⟩ ↦ ⟨w, ZFSet.mem_insert_iff.mpr (.inr hw)⟩)⟩
  rw [hdom]; exact hZF.isModelFinite_insert haM hpFin

theorem cohenBitDenseSet_dense {M : ZFClass.{u}} (hZF : M.IsZFModel) {I i : ZFSet.{u}}
    (hiI : i ∈ I) (hiM : i ∈ M) :
    ∀ p ∈ M.cohenForcingPoset I,
      ∃ d ∈ cohenBitDenseSet M I i, ZFSet.pair d p ∈ M.cohenForcingLe I := fun p hp ↦ by
  by_cases hid : i ∈ p.dom
  · exact ⟨p, mem_cohenBitDenseSet_iff.mpr ⟨hp, hid⟩,
      ZFClass.pair_mem_cohenForcingLe_iff.mpr ⟨hp, hp, fun _ h ↦ h⟩⟩
  · have hdP := insert_mem_cohenForcingPoset hZF hp hiI hiM hid
      (ZFSet.mem_insert_iff.mpr (.inl rfl)) hZF.isRudimentaryClosed.empty_mem
    exact ⟨insert (ZFSet.pair i ∅) p, mem_cohenBitDenseSet_iff.mpr ⟨hdP, ZFSet.mem_dom_iff.mpr
        ⟨∅, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩⟩,
      ZFClass.pair_mem_cohenForcingLe_iff.mpr
        ⟨hdP, hp, fun _ hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz)⟩⟩

/-- Canonical generic subset of `ω` extracted from a filter `G` in `M.cohenForcingPoset I`. -/
noncomputable def cohenGenericSubset (G : Set ZFSet.{u}) : ZFSet.{u} :=
  Ordinal.omega0.toZFSet.sep fun n ↦ ∃ p ∈ G, ZFSet.pair n {∅} ∈ p

theorem cohenGenericSubset_def (G : Set ZFSet.{u}) :
    cohenGenericSubset G = Ordinal.omega0.toZFSet.sep fun n ↦ ∃ p ∈ G, ZFSet.pair n {∅} ∈ p := by
  rfl

@[simp, grind =]
theorem mem_cohenGenericSubset_iff {G : Set ZFSet.{u}} {n : ZFSet.{u}} :
    n ∈ cohenGenericSubset G ↔
      n ∈ Ordinal.omega0.toZFSet ∧ ∃ p ∈ G, ZFSet.pair n {∅} ∈ p := by
  rw [cohenGenericSubset_def, ZFSet.mem_sep]

/-- Canonical `i`-th generic slice subset of `ω` extracted from a filter `G`. -/
noncomputable def cohenGenericSlice (G : Set ZFSet.{u}) (i : ZFSet.{u}) : ZFSet.{u} :=
  Ordinal.omega0.toZFSet.sep fun n ↦ ∃ p ∈ G, ZFSet.pair (ZFSet.pair i n) {∅} ∈ p

theorem cohenGenericSlice_def (G : Set ZFSet.{u}) (i : ZFSet.{u}) :
    cohenGenericSlice G i =
      Ordinal.omega0.toZFSet.sep fun n ↦ ∃ p ∈ G, ZFSet.pair (ZFSet.pair i n) {∅} ∈ p := by
  rfl

@[simp, grind =]
theorem mem_cohenGenericSlice_iff {G : Set ZFSet.{u}} {i n : ZFSet.{u}} :
    n ∈ cohenGenericSlice G i ↔
      n ∈ Ordinal.omega0.toZFSet ∧ ∃ p ∈ G, ZFSet.pair (ZFSet.pair i n) {∅} ∈ p := by
  rw [cohenGenericSlice_def, ZFSet.mem_sep]

private noncomputable def cohenAvoidKeySet (M : ZFClass.{u}) (I x : ZFSet.{u})
    (key : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (M.cohenForcingPoset I).sep fun p ↦
    ∃ n ∈ Ordinal.omega0.toZFSet,
      (n ∈ x ∧ ZFSet.pair (key n) ∅ ∈ p) ∨ (n ∉ x ∧ ZFSet.pair (key n) {∅} ∈ p)

/-- Internal dense set forcing `cohenGenericSubset G ≠ x` for a ground set `x ∈ M`. -/
noncomputable def cohenAvoidSubsetSet (M : ZFClass.{u}) (I x : ZFSet.{u}) : ZFSet.{u} :=
  cohenAvoidKeySet M I x id

theorem cohenAvoidSubsetSet_def (M : ZFClass.{u}) (I x : ZFSet.{u}) :
    cohenAvoidSubsetSet M I x =
      (M.cohenForcingPoset I).sep fun p ↦
        ∃ n ∈ Ordinal.omega0.toZFSet,
          (n ∈ x ∧ ZFSet.pair n ∅ ∈ p) ∨ (n ∉ x ∧ ZFSet.pair n {∅} ∈ p) := by rfl

@[simp, grind =]
theorem mem_cohenAvoidSubsetSet_iff {M : ZFClass.{u}} {I x p : ZFSet.{u}} :
    p ∈ cohenAvoidSubsetSet M I x ↔
      p ∈ M.cohenForcingPoset I ∧
      ∃ n ∈ Ordinal.omega0.toZFSet,
        (n ∈ x ∧ ZFSet.pair n ∅ ∈ p) ∨ (n ∉ x ∧ ZFSet.pair n {∅} ∈ p) := by
  rw [cohenAvoidSubsetSet_def, ZFSet.mem_sep]

theorem cohenAvoidSubsetSet_subset (M : ZFClass.{u}) (I x : ZFSet.{u}) :
    cohenAvoidSubsetSet M I x ⊆ M.cohenForcingPoset I := by
  rw [cohenAvoidSubsetSet_def]; exact ZFSet.sep_subset

private lemma cohenAvoidKeySet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I x : ZFSet.{u}}
    (hIM : I ∈ M) (hxM : x ∈ M) (key : ZFSet.{u} → ZFSet.{u})
    (hkeyM : ∀ n : M, key n.1 ∈ M)
    (hkeyDef : M.StDef 2 (fun xs ↦ (xs 1).1 = key (xs 0).1)) :
    cohenAvoidKeySet M I x key ∈ M := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  have hdef : M.StDef 1 (fun xs ↦ ∃ n ∈ Ordinal.omega0.toZFSet,
      (n ∈ x ∧ ZFSet.pair (key n) ∅ ∈ (xs 0).1) ∨
      (n ∉ x ∧ ZFSet.pair (key n) {∅} ∈ (xs 0).1)) :=
    (ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <|
      (ZFClass.StDef.of_mem_const 3 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
      (ZFClass.StDef.of_const_eq 2 ⟨∅, h0M⟩).and <|
      (ZFClass.StDef.of_const_eq 1 ⟨{∅}, h1M⟩).and <| (hkeyDef.relabel ![3, 0]).and <|
      (((ZFClass.StDef.of_mem_const 3 ⟨x, hxM⟩).and ((ZFClass.isDef_pairMem htr).relabel ![0, 2,
        4])).or
        ((ZFClass.StDef.of_mem_const 3 ⟨x, hxM⟩).not.and
          ((ZFClass.isDef_pairMem htr).relabel ![0, 1, 4])))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨n, hnω, hd⟩ ↦ let hnM := htr.mem_of_mem hωM hnω; ⟨⟨n, hnM⟩, ⟨∅, h0M⟩,
        ⟨{∅}, h1M⟩, ⟨key n, hkeyM ⟨n, hnM⟩⟩, hnω, rfl, rfl, rfl, hd⟩,
        fun ⟨n, _, _, _, hn, hu0, hu1, hk, hd⟩ ↦ by
          rw [congrArg Subtype.val hu0, congrArg Subtype.val hu1, hk] at hd; exact ⟨n.1, hn, hd⟩⟩
  dsimp only [cohenAvoidKeySet]
  exact hdef.sep_mem htr hZF.satisfiesComprehension (hZF.cohenForcingPoset_mem hIM)

private lemma exists_omega_key_notMem_dom {M : ZFClass.{u}} (hZF : M.IsZFModel) {I p : ZFSet.{u}}
    (hp : p ∈ M.cohenForcingPoset I) (key : ZFSet.{u} → ZFSet.{u})
    (hinj : Function.Injective key) : ∃ n ∈ Ordinal.omega0.toZFSet, key n ∉ p.dom := by
  have hcard := (hZF.isModelFinite_iff_card_lt_aleph0.mp
    (ZFClass.mem_cohenForcingPoset_iff.mp hp).2.2.2).2
  let S : ZFSet.{u} := Ordinal.omega0.toZFSet.sep fun n ↦ key n ∈ p.dom
  have hScard : S.card ≤ p.dom.card := by
    apply Cardinal.lift_le.{u +
      1, u}.mp; rw [← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
    exact Cardinal.mk_le_of_injective (f := fun n : ↥S ↦ (⟨key n.1, (ZFSet.mem_sep.mp n.2).2⟩ :
      ↥p.dom)) fun _ _ hEq ↦ Subtype.ext (hinj (congrArg Subtype.val hEq))
  have hnotSub : ¬ Ordinal.omega0.toZFSet ⊆ S := fun hsub ↦ by
    have hc := (ZFSet.card_le_of_subset hsub).trans hScard
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0] at hc; exact not_lt_of_ge hc hcard
  by_contra hall
  exact hnotSub fun n hn ↦ ZFSet.mem_sep.mpr ⟨hn, by by_contra hnot; exact hall ⟨n, hn, hnot⟩⟩

private lemma cohenAvoidKeySet_dense {M : ZFClass.{u}} (hZF : M.IsZFModel) {I x : ZFSet.{u}}
    (key : ZFSet.{u} → ZFSet.{u}) (hinj : Function.Injective key)
    (hkeyI : ∀ n ∈ Ordinal.omega0.toZFSet, key n ∈ I) (hkeyM : ∀ n : M, key n.1 ∈ M) :
    ∀ p ∈ M.cohenForcingPoset I,
      ∃ d ∈ cohenAvoidKeySet M I x key, ZFSet.pair d p ∈ M.cohenForcingLe I := fun p hp ↦ by
  obtain ⟨n, hnω, hnp⟩ := exists_omega_key_notMem_dom hZF hp key hinj
  have hnM : n ∈ M := hZF.isTransitiveClass.mem_of_mem hZF.stOmg0_toZFSet_mem hnω
  classical
  let v : ZFSet.{u} := if n ∈ x then ∅ else {∅}
  have hv2 : v ∈ ({∅, {∅}} : ZFSet.{u}) := by dsimp only [v]; split_ifs <;> simp
  have hvM : v ∈ M := by
    dsimp only [v]; split_ifs
    · exact hZF.isRudimentaryClosed.empty_mem
    · exact hZF.isRudimentaryClosed.singleton_mem hZF.isRudimentaryClosed.empty_mem
  have hdP := insert_mem_cohenForcingPoset hZF hp (hkeyI n hnω) (hkeyM ⟨n, hnM⟩) hnp hv2 hvM
  dsimp only [cohenAvoidKeySet]
  refine ⟨insert (ZFSet.pair (key n) v) p, ZFSet.mem_sep.mpr ⟨hdP, n, hnω, ?_⟩,
    ZFClass.pair_mem_cohenForcingLe_iff.mpr ⟨hdP, hp,
      fun _ hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz)⟩⟩
  by_cases hnx : n ∈ x
  · exact .inl ⟨hnx, by
      rw [← (ite_eq_left_iff.mpr (fun h ↦ absurd hnx h) : v = ∅)]
      exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  · exact .inr ⟨hnx, by
      rw [← (ite_eq_right_iff.mpr (fun h ↦ absurd h hnx) : v = {∅})]
      exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩

theorem cohenAvoidSubsetSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I x : ZFSet.{u}}
    (hIM : I ∈ M) (hxM : x ∈ M) : cohenAvoidSubsetSet M I x ∈ M :=
  cohenAvoidKeySet_mem hZF hIM hxM id (fun n ↦ n.2)
    ((ZFClass.StDef.of_eq 1 0).congr fun _ ↦ Subtype.ext_iff.symm)

theorem cohenAvoidSubsetSet_dense {M : ZFClass.{u}} (hZF : M.IsZFModel) {I x : ZFSet.{u}}
    (hωI : Ordinal.omega0.toZFSet ⊆ I) :
    ∀ p ∈ M.cohenForcingPoset I,
      ∃ d ∈ cohenAvoidSubsetSet M I x, ZFSet.pair d p ∈ M.cohenForcingLe I :=
  cohenAvoidKeySet_dense hZF id Function.injective_id (fun _ hn ↦ hωI hn) (fun n ↦ n.2)

/-- Internal dense separation set forcing `cohenGenericSlice G i ≠ x` for a ground set `x ∈ M`. -/
noncomputable def cohenAvoidSliceSubsetSet (M : ZFClass.{u}) (I i x : ZFSet.{u}) : ZFSet.{u} :=
  cohenAvoidKeySet M I x (ZFSet.pair i)

/-- Internal dense separation set forcing `cohenGenericSlice G i ≠ cohenGenericSlice G j` for
`i ≠ j`. -/
noncomputable def cohenSliceSepDenseSet (M : ZFClass.{u}) (I i j : ZFSet.{u}) : ZFSet.{u} :=
  (M.cohenForcingPoset I).sep fun p ↦
    ∃ n ∈ Ordinal.omega0.toZFSet,
      ZFSet.pair (ZFSet.pair i n) {∅} ∈ p ∧ ZFSet.pair (ZFSet.pair j n) ∅ ∈ p

private lemma cohenSliceSepDenseSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {I i j : ZFSet.{u}} (hIM : I ∈ M) (hiM : i ∈ M) (hjM : j ∈ M) :
    cohenSliceSepDenseSet M I i j ∈ M := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  have hdef : M.StDef 1 (fun xs ↦ ∃ n ∈ Ordinal.omega0.toZFSet,
      ZFSet.pair (ZFSet.pair i n) {∅} ∈ (xs 0).1 ∧ ZFSet.pair (ZFSet.pair j n) ∅ ∈ (xs 0).1) :=
    (ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <|
      ZFClass.StDef.ex <| (ZFClass.StDef.of_mem_const 4 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
      (ZFClass.StDef.of_const_eq 3 ⟨∅, h0M⟩).and <| (ZFClass.StDef.of_const_eq 2 ⟨{∅}, h1M⟩).and <|
      (((ZFClass.isDef_isPair htr).fix ⟨i, hiM⟩).relabel ![4, 1]).and <|
      (((ZFClass.isDef_isPair htr).fix ⟨j, hjM⟩).relabel ![4, 0]).and <|
      ((ZFClass.isDef_pairMem htr).relabel ![1, 2, 5]).and <|
      ((ZFClass.isDef_pairMem htr).relabel ![0, 3, 5])).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨n, hnω, h1, h2⟩ ↦ let hnM := htr.mem_of_mem hωM hnω; ⟨⟨n, hnM⟩, ⟨∅, h0M⟩,
        ⟨{∅}, h1M⟩, ⟨ZFSet.pair i n, hrud.pair_mem hiM hnM⟩,
        ⟨ZFSet.pair j n, hrud.pair_mem hjM hnM⟩, hnω, rfl, rfl, rfl, rfl, h1, h2⟩,
        fun ⟨n, _, _, _, _, hn, hu0, hu1, hki, hkj, h1, h2⟩ ↦ by
          rw [congrArg Subtype.val hu1, hki] at h1; rw [congrArg Subtype.val hu0, hkj] at h2
          exact ⟨n.1, hn, h1, h2⟩⟩
  exact hdef.sep_mem htr hZF.satisfiesComprehension (hZF.cohenForcingPoset_mem hIM)

private lemma cohenSliceSepDenseSet_dense {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {I i j : ZFSet.{u}} (hij : i ≠ j) (hiM : i ∈ M) (hjM : j ∈ M)
    (hijI : ∀ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair i n ∈ I ∧ ZFSet.pair j n ∈ I) :
    ∀ p ∈ M.cohenForcingPoset I,
      ∃ d ∈ cohenSliceSepDenseSet M I i j, ZFSet.pair d p ∈ M.cohenForcingLe I := fun p hp ↦ by
  have hcard := (hZF.isModelFinite_iff_card_lt_aleph0.mp
    (ZFClass.mem_cohenForcingPoset_iff.mp hp).2.2.2).2
  let sliceDom (a : ZFSet.{u}) : ZFSet.{u} :=
    Ordinal.omega0.toZFSet.sep fun n ↦ ZFSet.pair a n ∈ p.dom
  have hle : ∀ a : ZFSet.{u}, (sliceDom a).card ≤ p.dom.card := fun a ↦ by
    apply Cardinal.lift_le.{u +
      1, u}.mp; rw [← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
    exact Cardinal.mk_le_of_injective (f := fun n : ↥(sliceDom a) ↦ (⟨ZFSet.pair a n.1,
      (ZFSet.mem_sep.mp n.2).2⟩ : ↥p.dom)) fun _ _ hEq ↦ Subtype.ext
        (ZFSet.pair_injective (congrArg Subtype.val hEq)).2
  have hUcard : (sliceDom i ∪ sliceDom j).card < ℵ₀ := ZFSet.card_union_le.trans_lt
    (Cardinal.add_lt_aleph0 ((hle i).trans_lt hcard) ((hle j).trans_lt hcard))
  have hex : ∃ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair i n ∉ p.dom ∧ ZFSet.pair j n ∉ p.dom := by
    by_contra hall
    have hsub : Ordinal.omega0.toZFSet ⊆ sliceDom i ∪ sliceDom j := fun n hn ↦ by
      by_contra hnot
      exact hall ⟨n, hn, fun hi ↦ hnot (ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hn, hi⟩))),
        fun hj ↦ hnot (ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨hn, hj⟩)))⟩
    have hc := (ZFSet.card_le_of_subset hsub).trans_lt hUcard
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0] at hc; exact lt_irrefl ℵ₀ hc
  obtain ⟨n, hnω, hni, hnj⟩ := hex
  have hnM : n ∈ M := hZF.isTransitiveClass.mem_of_mem hZF.stOmg0_toZFSet_mem hnω
  have h0M : (∅ : ZFSet.{u}) ∈ M := hZF.isRudimentaryClosed.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hZF.isRudimentaryClosed.singleton_mem h0M
  let p₁ : ZFSet.{u} := insert (ZFSet.pair (ZFSet.pair i n) {∅}) p
  have hp₁ : p₁ ∈ M.cohenForcingPoset I := insert_mem_cohenForcingPoset hZF hp (hijI n hnω).1
    (hZF.isRudimentaryClosed.pair_mem hiM hnM) hni
    (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) h1M
  have hnj₁ : ZFSet.pair j n ∉ p₁.dom := by
    rw [ZFSet.mem_dom_iff]; rintro ⟨b, hb⟩
    rcases ZFSet.mem_insert_iff.mp hb with hEq | hbp
    · exact hij (ZFSet.pair_injective (ZFSet.pair_injective hEq).1).1.symm
    · exact hnj (ZFSet.mem_dom_iff.mpr ⟨b, hbp⟩)
  let q : ZFSet.{u} := insert (ZFSet.pair (ZFSet.pair j n) ∅) p₁
  have hq : q ∈ M.cohenForcingPoset I := insert_mem_cohenForcingPoset hZF hp₁ (hijI n hnω).2
    (hZF.isRudimentaryClosed.pair_mem hjM hnM) hnj₁ (ZFSet.mem_insert_iff.mpr (.inl rfl)) h0M
  exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, n, hnω, ZFSet.mem_insert_iff.mpr (.inr
      (ZFSet.mem_insert_iff.mpr (.inl rfl))), ZFSet.mem_insert_iff.mpr (.inl rfl)⟩,
    ZFClass.pair_mem_cohenForcingLe_iff.mpr ⟨hq, hp, fun _ hz ↦
      ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inr hz)))⟩⟩

private lemma not_mem_pair_both_of_generic {M : ZFClass.{u}} {I : ZFSet.{u}}
    {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (M.cohenForcingPoset I) (M.cohenForcingLe I) ∅ G)
    {p p' k : ZFSet.{u}} (hp : p ∈ G) (hp' : p' ∈ G)
    (h0 : ZFSet.pair k ∅ ∈ p) (h1 : ZFSet.pair k {∅} ∈ p') : False := by
  obtain ⟨r, hrG, hrp, hrp'⟩ := hG.2.2.2.1 p hp p' hp'
  have hrPF := (ZFClass.mem_cohenForcingPoset_iff.mp (hG.1 r hrG)).2.2.1
  exact empty_ne_singleton_empty (hrPF.2 k ∅ {∅}
    ((ZFClass.pair_mem_cohenForcingLe_iff.mp hrp).2.2 h0)
    ((ZFClass.pair_mem_cohenForcingLe_iff.mp hrp').2.2 h1))

private lemma exists_name_omega_key_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I : ZFSet.{u}}
    (key : ZFSet.{u} → ZFSet.{u}) (hkeyI : ∀ n ∈ Ordinal.omega0.toZFSet, key n ∈ I)
    (hkeyM : ∀ n : M, key n.1 ∈ M)
    (hkeyDef : M.StDef 2 (fun xs ↦ (xs 1).1 = key (xs 0).1))
    {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (M.cohenForcingPoset I) (M.cohenForcingLe I) ∅ G) :
    Ordinal.omega0.toZFSet.sep (fun n ↦ ∃ p ∈ G, ZFSet.pair (key n) {∅} ∈ p) ∈
      M.genericExtension G := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  let R : M → M → Prop := fun n z ↦
    z.1 = ZFSet.pair (ZFSet.checkName ∅ n.1) {ZFSet.pair (key n.1) {∅}}
  have hRDef : M.StDef 2 (fun xs ↦ R (xs 0) (xs 1)) := by
    have hchk := (ZFClass.isDef_isCheckName hZF).fix ⟨∅, h0M⟩
    have h0 : M.StDef 2 (fun xs ↦ ∃ u1 c k pr s : M,
        u1 = ⟨{∅}, h1M⟩ ∧ c.1 = ZFSet.checkName ∅ (xs 0).1 ∧ k.1 = key (xs 0).1 ∧
        pr.1 = ZFSet.pair k.1 u1.1 ∧ s.1 = {pr.1} ∧ (xs 1).1 = ZFSet.pair c.1 s.1) :=
      (ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <| ZFClass.StDef.ex <|
        ZFClass.StDef.ex <| (ZFClass.StDef.of_const_eq 4 ⟨{∅}, h1M⟩).and <|
        (hchk.relabel ![5, 3]).and <| (hkeyDef.relabel ![5, 2]).and <|
        ((ZFClass.isDef_isPair htr).relabel ![2, 4, 1]).and <|
        ((ZFClass.isDef_isSingleton htr).relabel ![1, 0]).and <|
        ((ZFClass.isDef_isPair htr).relabel ![3, 0, 6])).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact h0.congr fun xs ↦
      ⟨fun h ↦ ⟨⟨{∅}, h1M⟩, ⟨ZFSet.checkName ∅ (xs 0).1, hZF.stChckNam_mem h0M (xs 0).2⟩,
          ⟨key (xs 0).1, hkeyM (xs 0)⟩, ⟨_, hrud.pair_mem (hkeyM (xs 0)) h1M⟩,
          ⟨_, hrud.singleton_mem (hrud.pair_mem (hkeyM (xs 0)) h1M)⟩,
          rfl, rfl, rfl, rfl, rfl, h⟩,
        fun ⟨_, _, _, _, _, hu1, hc, hk, hpr, hs, hz⟩ ↦ by
          dsimp only [R]; rw [hz, hs, hpr, hk, hc, congrArg Subtype.val hu1]⟩
  have huniq : ∀ n : M, n.1 ∈ Ordinal.omega0.toZFSet → ∃! z : M, R n z := fun n _ ↦
    ⟨⟨_, hrud.pair_mem (hZF.stChckNam_mem h0M n.2)
      (hrud.singleton_mem (hrud.pair_mem (hkeyM n) h1M))⟩, rfl, fun _ hz ↦ Subtype.ext hz⟩
  obtain ⟨τ, hτM, hτ⟩ := hRDef.replacement hZF.satisfiesReplacement hωM huniq
  refine ⟨τ, hτM, ZFSet.ext fun z ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨σ, q, hqG, hmem, rfl⟩
    obtain ⟨_, n, hnω, hEq⟩ := (hτ _).mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [ZFSet.nameVal_checkName hG.2.1]
    exact ⟨hnω, {ZFSet.pair (key n.1) {∅}}, hqG, ZFSet.mem_singleton.mpr rfl⟩
  · rintro ⟨hzω, p, hpG, hpair⟩
    have hzM : z ∈ M := htr.mem_of_mem hωM hzω
    have hkzM : key z ∈ M := hkeyM ⟨z, hzM⟩
    let q : ZFSet.{u} := {ZFSet.pair (key z) {∅}}
    have hqP : q ∈ M.cohenForcingPoset I := by
      rw [ZFClass.mem_cohenForcingPoset_iff]
      refine ⟨fun w hw ↦ (ZFSet.mem_singleton.mp hw) ▸ ZFSet.pair_mem_prod.mpr
          ⟨hkeyI z hzω, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))⟩,
        hrud.singleton_mem (hrud.pair_mem hkzM h1M), ?_, ?_⟩
      · rw [ZFSet.isPartialFunc_iff]
        refine ⟨fun w hw ↦ ⟨key z, {∅}, ZFSet.mem_singleton.mp hw⟩, fun a b₁ b₂ h1 h2 ↦ ?_⟩
        rw [ZFSet.mem_singleton] at h1 h2
        exact (ZFSet.pair_injective h1).2.trans (ZFSet.pair_injective h2).2.symm
      · have hdom : q.dom = insert (key z) ∅ := by
          ext u; rw [ZFSet.mem_dom_iff, ZFSet.mem_insert_iff, or_iff_left (ZFSet.notMem_empty u)]
          exact ⟨fun ⟨_, hb⟩ ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).1,
            fun hu ↦ ⟨{∅}, ZFSet.mem_singleton.mpr (hu ▸ rfl)⟩⟩
        rw [hdom]; exact hZF.isModelFinite_insert hkzM hZF.isModelFinite_empty
    have hqG : q ∈ G := hG.2.2.1 p hpG q hqP (ZFClass.pair_mem_cohenForcingLe_iff.mpr
      ⟨hG.1 p hpG, hqP, fun _ hw ↦ (ZFSet.mem_singleton.mp hw) ▸ hpair⟩)
    exact ⟨ZFSet.checkName ∅ z, q, hqG, (hτ _).mpr ⟨hrud.pair_mem (hZF.stChckNam_mem h0M hzM)
      (hrud.singleton_mem (hrud.pair_mem hkzM h1M)), ⟨z, hzM⟩, hzω, rfl⟩,
      ZFSet.nameVal_checkName hG.2.1 z⟩

/-- **Cohen Generic Subset and Distinct Slices Theorem**: over any transitive `ZFC`-model `M` with
`I ∈ M` and `ω ⊆ I`, any `M`-generic filter `G` for `(M.cohenForcingPoset I, M.cohenForcingLe I)`
decides every bit `n ∈ ω`, adjoins `cohenGenericSubset G ∈ M[G] \ M`, and adjoins pairwise distinct
generic slices `cohenGenericSlice G i ≠ cohenGenericSlice G j` outside `M` whenever `i ≠ j` admit
`ω`-blocks inside `I`. -/
theorem cohenGeneric_addsNewSubset_distinct {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {I : ZFSet.{u}} (hIM : I ∈ M) (hωI : Ordinal.omega0.toZFSet ⊆ I) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (M.cohenForcingPoset I) (M.cohenForcingLe I) ∅ G) :
    (∀ n ∈ Ordinal.omega0.toZFSet, ∃ p ∈ G, n ∈ p.dom) ∧
      cohenGenericSubset G ∈ M.genericExtension G ∧ cohenGenericSubset G ∉ M ∧
      (∀ x ∈ M, cohenGenericSubset G ≠ x) ∧
      (∀ i j : ZFSet.{u}, i ≠ j →
        (∀ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair i n ∈ I ∧ ZFSet.pair j n ∈ I) →
        cohenGenericSlice G i ∈ M.genericExtension G ∧
          cohenGenericSlice G j ∈ M.genericExtension G ∧
          cohenGenericSlice G i ∉ M ∧ cohenGenericSlice G j ∉ M ∧
          cohenGenericSlice G i ≠ cohenGenericSlice G j) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hbit : ∀ n ∈ Ordinal.omega0.toZFSet, ∃ p ∈ G, n ∈ p.dom := fun n hnω ↦ by
    have hnM : n ∈ M := htr.mem_of_mem hZF.stOmg0_toZFSet_mem hnω
    obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 (cohenBitDenseSet M I n)
      (cohenBitDenseSet_mem hZF hIM hnM) (cohenBitDenseSet_subset M I n)
      (cohenBitDenseSet_dense hZF (hωI hnω) hnM)
    exact ⟨p, hpG, (mem_cohenBitDenseSet_iff.mp hpD).2⟩
  have hsubMem : cohenGenericSubset G ∈ M.genericExtension G :=
    exists_name_omega_key_mem hZF id (fun _ hn ↦ hωI hn) (fun n ↦ n.2)
      ((ZFClass.StDef.of_eq 1 0).congr fun _ ↦ Subtype.ext_iff.symm) hG
  have havoid : ∀ x ∈ M, cohenGenericSubset G ≠ x := fun x hxM hEq ↦ by
    obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 (cohenAvoidSubsetSet M I x)
      (cohenAvoidSubsetSet_mem hZF hIM hxM) (cohenAvoidSubsetSet_subset M I x)
      (cohenAvoidSubsetSet_dense hZF hωI)
    obtain ⟨_, n, hnω, ⟨hnx, hn0⟩ | ⟨hnx, hn1⟩⟩ := mem_cohenAvoidSubsetSet_iff.mp hpD
    · obtain ⟨_, p', hp'G, hn1⟩ := mem_cohenGenericSubset_iff.mp (hEq ▸ hnx)
      exact not_mem_pair_both_of_generic hG hpG hp'G hn0 hn1
    · exact hnx (hEq ▸ mem_cohenGenericSubset_iff.mpr ⟨hnω, p, hpG, hn1⟩)
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.omega0_pos
  have hsliceNotMem : ∀ (a : ZFSet.{u}) (haM : a ∈ M),
      (∀ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair a n ∈ I) →
      cohenGenericSlice G a ∈ M.genericExtension G ∧ cohenGenericSlice G a ∉ M :=
    fun a haM haI ↦ ⟨exists_name_omega_key_mem hZF (ZFSet.pair a) haI
      (fun n ↦ hrud.pair_mem haM n.2) ((ZFClass.isDef_isPair htr).fix ⟨a, haM⟩) hG, fun hmemM ↦ by
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 (cohenAvoidSliceSubsetSet M I a (cohenGenericSlice G a))
        (cohenAvoidKeySet_mem hZF hIM hmemM (ZFSet.pair a)
          (fun n ↦ hrud.pair_mem haM n.2) ((ZFClass.isDef_isPair htr).fix ⟨a, haM⟩))
        (by rw [cohenAvoidSliceSubsetSet, cohenAvoidKeySet]; exact ZFSet.sep_subset)
        (cohenAvoidKeySet_dense hZF (ZFSet.pair a)
          (fun _ _ h ↦ (ZFSet.pair_injective h).2) haI (fun n ↦ hrud.pair_mem haM n.2))
      rw [cohenAvoidSliceSubsetSet, cohenAvoidKeySet, ZFSet.mem_sep] at hpD
      obtain ⟨_, n, hnω, ⟨hnS, hn0⟩ | ⟨hnS, hn1⟩⟩ := hpD
      · obtain ⟨_, p', hp'G, hn1⟩ := mem_cohenGenericSlice_iff.mp hnS
        exact not_mem_pair_both_of_generic hG hpG hp'G hn0 hn1
      · exact hnS (mem_cohenGenericSlice_iff.mpr ⟨hnω, p, hpG, hn1⟩)⟩
  refine ⟨hbit, hsubMem, fun hmem ↦ havoid _ hmem rfl, havoid, fun i j hij hijI ↦ ?_⟩
  have hiM : i ∈ M := ZFClass.pair_left_mem htr (htr.mem_of_mem hIM (hijI ∅ h0ω).1)
  have hjM : j ∈ M := ZFClass.pair_left_mem htr (htr.mem_of_mem hIM (hijI ∅ h0ω).2)
  have hi := hsliceNotMem i hiM fun n hn ↦ (hijI n hn).1
  have hj := hsliceNotMem j hjM fun n hn ↦ (hijI n hn).2
  refine ⟨hi.1, hj.1, hi.2, hj.2, fun hEq ↦ by
    obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 (cohenSliceSepDenseSet M I i j)
      (cohenSliceSepDenseSet_mem hZF hIM hiM hjM)
        (by rw [cohenSliceSepDenseSet]; exact ZFSet.sep_subset)
      (cohenSliceSepDenseSet_dense hZF hij hiM hjM hijI)
    obtain ⟨_, n, hnω, hni, hnj⟩ := ZFSet.mem_sep.mp hpD
    obtain ⟨_, p', hp'G, hnj'⟩ := mem_cohenGenericSlice_iff.mp
      (hEq ▸ mem_cohenGenericSlice_iff.mpr ⟨hnω, p, hpG, hni⟩)
    exact not_mem_pair_both_of_generic hG hpG hp'G hnj hnj'⟩

private noncomputable def prodOmegaEquiv (J : ZFSet.{u}) :
    ({x : ZFSet.{u} // x ∈ J} × ℕ) ≃ {z : ZFSet.{u} // z ∈ J.prod Ordinal.omega0.toZFSet} := by
  have hex : ∀ z : {z : ZFSet.{u} // z ∈ J.prod Ordinal.omega0.toZFSet},
      ∃ p : {x : ZFSet.{u} // x ∈ J} × ℕ, ZFSet.pair p.1.1 (p.2 : Ordinal.{u}).toZFSet = z.1 :=
    fun z ↦ by
      obtain ⟨a, haJ, b, hbω, hz⟩ := ZFSet.mem_prod.mp z.2
      obtain ⟨o, hoω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hoω; exact ⟨(⟨a, haJ⟩, n), hz.symm⟩
  refine
    { toFun := fun ⟨i, n⟩ ↦ ⟨ZFSet.pair i.1 (n : Ordinal.{u}).toZFSet, ZFSet.pair_mem_prod.mpr
        ⟨i.2, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩⟩
      invFun := fun z ↦ Classical.choose (hex z)
      left_inv := fun ⟨i, n⟩ ↦ ?_
      right_inv := fun z ↦ Subtype.ext (Classical.choose_spec (hex z)) }
  obtain ⟨hi, hn⟩ := ZFSet.pair_injective (Classical.choose_spec (hex ⟨ZFSet.pair i.1
    (n : Ordinal.{u}).toZFSet, ZFSet.pair_mem_prod.mpr
    ⟨i.2, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩⟩))
  exact Prod.ext (Subtype.ext hi) (Nat.cast_injective (Ordinal.toZFSet_injective hn))

private def addPosetCongrLeft {κ : Cardinal.{u}} {α β : Type u} {Y : Type v} (e : α ≃ β) :
    Forcing.AddPoset κ α Y ≃o Forcing.AddPoset κ β Y where
  toFun p :=
    { toPFun := fun b ↦ p.toPFun (e.symm b)
      card_dom_lt := by
        have hdom : (PFun.Dom fun b : β ↦ p.toPFun (e.symm b)) = e '' p.toPFun.Dom := by
          ext b; simp only [Set.mem_image]
          change (p.toPFun (e.symm b)).Dom ↔ ∃ a, (p.toPFun a).Dom ∧ e a = b
          exact ⟨fun h ↦ ⟨e.symm b, h, e.apply_symm_apply b⟩,
            fun ⟨a, ha, h⟩ ↦ h ▸ by simpa using ha⟩
        rw [hdom, Cardinal.mk_image_eq e.injective]; exact p.card_dom_lt }
  invFun q :=
    { toPFun := fun a ↦ q.toPFun (e a)
      card_dom_lt := by
        have hdom : (PFun.Dom fun a : α ↦ q.toPFun (e a)) = e.symm '' q.toPFun.Dom := by
          ext a; simp only [Set.mem_image]
          change (q.toPFun (e a)).Dom ↔ ∃ b, (q.toPFun b).Dom ∧ e.symm b = a
          exact ⟨fun h ↦ ⟨e a, h, e.symm_apply_apply a⟩,
            fun ⟨b, hb, h⟩ ↦ h ▸ by simpa using hb⟩
        rw [hdom, Cardinal.mk_image_eq e.symm.injective]; exact q.card_dom_lt }
  left_inv p := by apply Forcing.AddPoset.ext; funext a; simp
  right_inv q := by apply Forcing.AddPoset.ext; funext b; simp
  map_rel_iff' {q p} := e.symm.forall_congr (fun _ ↦ Iff.rfl)

/-- Order isomorphism identifying `CohenForcingCond Set.univ (J.prod Ordinal.omega0.toZFSet)` with
`Forcing.CohenPoset {x : ZFSet.{u} // x ∈ J}`. -/
noncomputable def cohenForcingCondProdOmegaOrderIso (J : ZFSet.{u}) :
    CohenForcingCond Set.univ (J.prod Ordinal.omega0.toZFSet) ≃o
      Forcing.CohenPoset {x : ZFSet.{u} // x ∈ J} :=
  (cohenForcingCondUnivOrderIso (J.prod Ordinal.omega0.toZFSet)).trans
    (addPosetCongrLeft (prodOmegaEquiv J)).symm

/-- **Cohen-Real Name vs. Internal Cohen Slice Bridge**: over `J.prod Ordinal.omega0.toZFSet`,
`cohenGenericSlice` agrees identically with `Forcing.evalPName G (Forcing.cohenRealName i)` along
`cohenForcingCondProdOmegaOrderIso`, bridging internal slices with
`Forcing.forces_cohenRealName_ne_of_ne` and `Forcing.exists_generic_cohenReal`. -/
theorem cohenRealName_cohenForcingSlice_bridge (J : ZFSet.{u})
    (G : Order.PFilter (Forcing.CohenPoset {x : ZFSet.{u} // x ∈ J}))
    (htot : ∀ (j : {x : ZFSet.{u} // x ∈ J}) (n : ℕ),
      (Forcing.cohenTotalitySet j n ∩
        (G : Set (Forcing.CohenPoset {x : ZFSet.{u} // x ∈ J}))).Nonempty)
    (i : {x : ZFSet.{u} // x ∈ J}) :
    let S := cohenGenericSlice {pVal : ZFSet.{u} |
        ∃ p : CohenForcingCond Set.univ (J.prod Ordinal.omega0.toZFSet),
          p.val = pVal ∧ cohenForcingCondProdOmegaOrderIso J p ∈ G} i.1
    (∀ z ∈ S, ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet) ∧
      (∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ S ↔
        (n : Ordinal.{u + 1}).toZFSet ∈ Forcing.evalPName G (Forcing.cohenRealName i)) ∧
      (Forcing.evalPName G (Forcing.cohenRealName i) = ZFSet.omega.sep fun z ↦
        ∃ n : ℕ, z = (n : Ordinal.{u + 1}).toZFSet ∧ (n : Ordinal.{u}).toZFSet ∈ S) ∧
    (∀ j : {x : ZFSet.{u} // x ∈ J}, i ≠ j →
      Forcing.Forces (⊤ : Forcing.CohenPoset {x : ZFSet.{u} // x ∈ J})
        (((&0 : Language.set.Term _).bdEqual (&1)).not)
        Empty.elim ![Forcing.cohenRealName i, Forcing.cohenRealName j]) ∧
    (∀ ℱ : Set (ℕ → Bool), ℱ.Countable →
      ∃ (H : Order.PFilter (Forcing.CohenPoset PUnit.{u + 1}))
        (htotH : ∀ (k : PUnit.{u + 1}) (n : ℕ),
          (Forcing.cohenTotalitySet k n ∩
            (H : Set (Forcing.CohenPoset PUnit.{u + 1}))).Nonempty),
        ∀ f ∈ ℱ, Forcing.cohenReal H htotH PUnit.unit ≠ f ∧
          Forcing.evalPName H (Forcing.cohenRealName PUnit.unit) ≠
            ZFSet.omega.sep fun z ↦
              ∃ n : ℕ, z = ((n : ℕ) : Ordinal.{u}).toZFSet ∧ f n = true) := by
  let e := cohenForcingCondProdOmegaOrderIso J
  let S := cohenGenericSlice {pVal : ZFSet.{u} |
      ∃ p : CohenForcingCond Set.univ (J.prod Ordinal.omega0.toZFSet),
        p.val = pVal ∧ e p ∈ G} i.1
  have hSsub : ∀ z ∈ S, ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet := fun z hz ↦ by
    obtain ⟨o, hoω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (mem_cohenGenericSlice_iff.mp hz).1
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hoω; exact ⟨n, rfl⟩
  have hbit : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ S ↔
      (n : Ordinal.{u + 1}).toZFSet ∈ Forcing.evalPName G (Forcing.cohenRealName i) := fun n ↦ by
    rw [Forcing.evalPName_cohenRealName_eq G htot i, ZFSet.mem_sep, mem_cohenGenericSlice_iff]
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hnω' : (n : Ordinal.{u + 1}).toZFSet ∈ (ZFSet.omega : ZFSet.{u + 1}) := by
      rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 n
    constructor
    · rintro ⟨_, pVal, ⟨p, rfl, hpG⟩, hpair⟩
      have hmem : true ∈ (e p).toPFun (i, n) := by
        change true ∈ (cohenForcingCondUnivOrderIso _ p).toPFun (prodOmegaEquiv J (i, n))
        rw [mem_toPFun_cohenForcingCondUnivOrderIso_iff]; exact hpair
      have hdom : (i, n) ∈ (e p).toPFun.Dom := (PFun.mem_dom _ _).mpr ⟨true, hmem⟩
      exact ⟨hnω', n, rfl,
        (Forcing.cohenReal_eq_fn G htot hpG hdom).trans (Part.get_eq_of_mem hmem hdom)⟩
    · rintro ⟨_, m, hmEq, hreal⟩
      obtain rfl : n = m := Nat.cast_injective (Ordinal.toZFSet_injective hmEq)
      obtain ⟨q, hqdom, hqG⟩ := htot i n
      have hmem : true ∈ q.toPFun (i, n) :=
        (Part.get_eq_iff_mem hqdom).mp ((Forcing.cohenReal_eq_fn G htot hqG hqdom).symm.trans hreal)
      let p := e.symm q
      have hmemp : true ∈ (e p).toPFun (i, n) := by simpa [p] using hmem
      change true ∈ (cohenForcingCondUnivOrderIso _ p).toPFun (prodOmegaEquiv J (i, n)) at hmemp
      rw [mem_toPFun_cohenForcingCondUnivOrderIso_iff] at hmemp
      exact ⟨hnω, p.val, ⟨p, rfl, by simpa [p] using hqG⟩, hmemp⟩
  have heq : Forcing.evalPName G (Forcing.cohenRealName i) = ZFSet.omega.sep fun z ↦
      ∃ n : ℕ, z = (n : Ordinal.{u + 1}).toZFSet ∧ (n : Ordinal.{u}).toZFSet ∈ S := by
    ext z; rw [Forcing.evalPName_cohenRealName_eq G htot i, ZFSet.mem_sep, ZFSet.mem_sep]
    refine ⟨fun ⟨hzω, n, hzn, hn⟩ ↦ ⟨hzω, n, hzn, (hbit n).mpr (by
        subst hzn; rw [Forcing.evalPName_cohenRealName_eq G htot i, ZFSet.mem_sep]
        exact ⟨hzω, n, rfl, hn⟩)⟩,
      fun ⟨_, n, hzn, hnS⟩ ↦ by
        subst hzn
        exact ZFSet.mem_sep.mp ((Forcing.evalPName_cohenRealName_eq G htot i) ▸ (hbit n).mp hnS)⟩
  exact ⟨hSsub, hbit, heq, fun _ hij ↦ Forcing.forces_cohenRealName_ne_of_ne hij,
    fun ℱ hℱ ↦ Forcing.exists_generic_cohenReal ℱ hℱ⟩

end CohenGenericSubsets

/-! ### 4. Trivial-Poset Unification and Sharpness Witnesses -/

section SiloWitnesses

private lemma eq_bot_or_eq_top_regularOpenAlgebra_punit
    (b : Forcing.RegularOpenAlgebra PUnit) : b = ⊥ ∨ b = ⊤ := by
  by_cases hb : b = ⊥
  · exact .inl hb
  · obtain ⟨p, hp⟩ := Forcing.exists_toRegularOpen_le hb
    rw [Subsingleton.elim p ⊤, Forcing.toRegularOpen_top, top_le_iff] at hp; exact .inr hp

/-- Sharpness note: `Forcing.RegularOpenAlgebra PUnit` has two distinct elements (`⊥ ≠ ⊤`),
whereas `Forcing.NonzeroRegularOpen PUnit` is a `Subsingleton`. -/
theorem not_subsingleton_regularOpenAlgebra_punit :
    ¬ Subsingleton (Forcing.RegularOpenAlgebra PUnit) := fun _ ↦
  bot_ne_top (Subsingleton.elim (⊥ : Forcing.RegularOpenAlgebra PUnit) ⊤)

/-- **Trivial Atomic Poset Unification Witness**: combines the Boolean-completion, Heyting-valued
quotient, and internal ZF-forcing views of the one-element poset under standard Lean axioms. -/
theorem atomicPoset_trivialGeneric_silo_witness :
    (Subsingleton (Forcing.NonzeroRegularOpen PUnit) ∧
      Nontrivial (Forcing.RegularOpenAlgebra PUnit) ∧
      (∀ b : Forcing.RegularOpenAlgebra PUnit, b = ⊥ ∨ b = ⊤) ∧
      Forcing.toRegularOpen (PUnit.unit : PUnit) = ⊤ ∧
      (Forcing.GenericUltrafilter.principal PUnit PUnit.unit).val Set.univ = ⊤) ∧
    (Order.CompleteHeytingHom.bool Bool = Order.CompleteHeytingHom.id Bool ∧
      (glivenkoFactor (Order.CompleteHeytingHom.id Bool)).comp
          (Order.CompleteHeytingHom.bool (Heyting.Regular Bool)) =
        Order.CompleteHeytingHom.id Bool) ∧
    (ZFSet.IsZFForcingPoset ({∅} : ZFSet.{u}) {ZFSet.pair ∅ ∅} ∅ ∧
      (∀ M : ZFClass.{u}, M.IsZFModel →
        M.cohenForcingPoset ∅ = ({∅} : ZFSet.{u}) ∧
        M.IsGenericFilter (M.cohenForcingPoset ∅) (M.cohenForcingLe ∅) ∅ {∅}) ∧
      (Cardinal.ContinuumHypothesis →
        ZFClass.IsCohenExtensionAt (Set.univ : ZFClass.{u}) 0 {∅} ∧
        ZFClass.genericExtension (Set.univ : ZFClass.{u}) {∅} = Set.univ)) := by
  have hnz : Subsingleton (Forcing.NonzeroRegularOpen PUnit) := ⟨fun a b ↦ Subtype.ext <|
    ((eq_bot_or_eq_top_regularOpenAlgebra_punit a.1).resolve_left a.2).trans
      ((eq_bot_or_eq_top_regularOpenAlgebra_punit b.1).resolve_left b.2).symm⟩
  refine ⟨⟨hnz, inferInstance, eq_bot_or_eq_top_regularOpenAlgebra_punit,
      Forcing.toRegularOpen_top (P := PUnit),
      (Forcing.GenericUltrafilter.principal PUnit PUnit.unit).val_univ⟩,
    ⟨by ext b; cases b <;> simp, by ext b; cases b <;> simp⟩,
    ⟨ZFSet.isZFForcingPoset_trivial, fun M hZF ↦ ⟨ZFClass.cohenForcingPoset_empty hZF, by
      rw [ZFClass.cohenForcingPoset_empty hZF, ZFClass.cohenForcingLe_empty hZF]
      exact ZFClass.isGenericFilter_trivial M⟩,
      ZFClass.isCohenExtensionAt_zero_of_continuumHypothesis⟩⟩

private lemma not_isOmegaClosed_cohenForcingCond_univ_omega0 :
    ¬ Forcing.IsOmegaClosed (CohenForcingCond (Set.univ : ZFClass.{u}) Ordinal.omega0.toZFSet) := by
  intro hclosed
  let D (m : ℕ) : {x : ZFSet.{u} // x ∈ Ordinal.omega0.toZFSet} →. Bool := fun x ↦
    ⟨∃ k : ℕ, k < m ∧ (k : Ordinal.{u}).toZFSet = x.1, fun _ ↦ false⟩
  let f : ℕ → CohenForcingCond (Set.univ : ZFClass.{u}) Ordinal.omega0.toZFSet := fun m ↦
    (cohenForcingCondUnivOrderIso Ordinal.omega0.toZFSet).symm
      { toPFun := D m
        card_dom_lt := by
          have hex : ∀ x : ↥(D m).Dom, ∃ k < m, (k : Ordinal.{u}).toZFSet = x.1.1 := fun x ↦ x.2
          have hinj : Function.Injective (fun x : ↥(D m).Dom ↦
              (⟨(hex x).choose, (hex x).choose_spec.1⟩ : Fin m)) := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
            exact Subtype.ext (Subtype.ext ((hex ⟨x₁, hx₁⟩).choose_spec.2.symm.trans ((congrArg
              (fun k : Fin m ↦ (k.1 : Ordinal.{u}).toZFSet) hEq).trans
              (hex ⟨x₂, hx₂⟩).choose_spec.2)))
          have : Finite ↥(D m).Dom := Finite.of_injective _ hinj
          exact Cardinal.lt_aleph0_iff_finite.mpr inferInstance }
  have hanti : Antitone f := fun _ _ hm ↦
    (cohenForcingCondUnivOrderIso Ordinal.omega0.toZFSet).symm.monotone
      (Forcing.AddPoset.le_iff_forall_mem.mpr fun _ _ ⟨⟨k, hkm, hkx⟩, hb⟩ ↦
        ⟨⟨k, lt_of_lt_of_le hkm hm, hkx⟩, hb⟩)
  obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat f hanti
  have hnotSub : ¬ Ordinal.omega0.toZFSet ⊆ q.val.dom := fun hsub ↦ by
    have hc := (ZFSet.card_le_of_subset hsub).trans_lt
      ((ZFClass.isZFModel_univ.isModelFinite_iff_card_lt_aleph0.mp
        (ZFClass.mem_cohenForcingPoset_iff.mp q.mem_poset).2.2.2).2)
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0] at hc; exact lt_irrefl ℵ₀ hc
  apply hnotSub; intro a haω
  obtain ⟨o, hoω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haω; obtain ⟨k, rfl⟩ :=
    Ordinal.lt_omega0.mp hoω
  have hmem : false ∈ ((cohenForcingCondUnivOrderIso Ordinal.omega0.toZFSet) (f (k + 1))).toPFun
      ⟨(k : Ordinal.{u}).toZFSet, haω⟩ := by
    rw [OrderIso.apply_symm_apply]; exact ⟨⟨k, Nat.lt_succ_self k, rfl⟩, rfl⟩
  rw [mem_toPFun_cohenForcingCondUnivOrderIso_iff] at hmem
  exact ZFSet.mem_dom_iff.mpr ⟨∅, hq (k + 1) hmem⟩

/-- **Sharpness and Countable-Model Consistency Witnesses** across all three forcing silos:
non-Boolean `Fin 3`, non-subsingleton `RegularOpenAlgebra PUnit`, empty-filter refutation,
failure of `ω`-closure for Cohen forcing, and countable Cohen generic extension strictly enlarging
`M` via `cohenGenericSubset`. -/
theorem silo_sharpness_witnesses :
    ((1 : Fin 3) ⊔ (1 : Fin 3)ᶜ ≠ ⊤) ∧
      ¬ Subsingleton (Forcing.RegularOpenAlgebra PUnit) ∧
      (∀ (M : ZFClass.{u}) (κ : Ordinal.{u}), ¬ M.IsCohenExtensionAt κ ∅) ∧
      ¬ Forcing.IsOmegaClosed (Forcing.CohenPoset ℕ) ∧
      ¬ Forcing.IsOmegaClosed
        (CohenForcingCond (Set.univ : ZFClass.{u}) Ordinal.omega0.toZFSet) ∧
      (∀ {M : ZFClass.{u}}, M.Countable → M.IsZFCModel →
        M.HasModelContinuumEq M.modelOmegaOne →
        ∀ {κ : Ordinal.{u}}, κ.toZFSet ∈ M → Ordinal.omega0 ≤ κ →
          ∃ G : Set ZFSet.{u},
            M.IsCohenExtensionAt κ G ∧ M ⊆ M.genericExtension G ∧
            (M.genericExtension G).Countable ∧ (M.genericExtension G).IsZFCModel ∧
            cohenGenericSubset G ∈ M.genericExtension G ∧ cohenGenericSubset G ∉ M) := by
  refine ⟨finThree_not_boolean_and_hom_witness.{0}.1, not_subsingleton_regularOpenAlgebra_punit,
    ZFClass.not_isCohenExtensionAt_empty_filter, Forcing.not_isOmegaClosed_cohenPoset_nat,
    not_isOmegaClosed_cohenForcingCond_univ_omega0, ?_⟩
  intro M hMcnt hM hCH κ hκM hωκ
  obtain ⟨G, hExt, hSub, hCnt, hZFC⟩ := ZFClass.exists_countable_cohenExtension hMcnt hM hCH hκM
  have hωκ_sub : Ordinal.omega0.toZFSet ⊆ κ.toZFSet := fun x hx ↦ by
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hαω.trans_le hωκ)
  have hgen := cohenGeneric_addsNewSubset_distinct hM hκM hωκ_sub
    (ZFClass.isCohenExtensionAt_iff.mp hExt).2.2.2
  exact ⟨G, hExt, hSub, hCnt, hZFC, hgen.2.1, hgen.2.2.1⟩

end SiloWitnesses

end SetTheory.ForcingSemanticsSiloInterop
