/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.BooleanAlgebra.GeneralizedBoolean.Basic
public import PaperLib.Order.Heyting.Subdirect

/-!
# Generalized Boolean Subalgebras, Finite Disjoint Refinements, and Ideal Quotients

Subalgebra, finite disjoint refinement, and ideal-quotient theory for generalized Boolean algebras:

1. **Subalgebras (`PaperLib.GeneralizedBooleanSubalgebra B`)**: `SetLike`, induced
   `GeneralizedBooleanAlgebra`, injective `subtype`, `rangeGenBoolSubalgebra`, `codRestrict`,
   `CompleteLattice`, `closure` with `closure_induction`, `principalIic`, and `Bool × Bool`
   witnesses.
2. **Finite pairwise-disjoint refinement
   (`PaperLib.GeneralizedBooleanAlgebra.exists_finset_disjoint_refinement`)**: refines any
   `F : Finset B` inside `closure (F : Set B)` without decidability hypotheses on `B`.
3. **Ideal quotients (`PaperLib.Order.Ideal.GenBoolQuotient`)**: `∆`-subadditivity,
   join-perturbation criterion, constructive quotients, `liftGenBoolQuotient`, `mapGenBoolQuotient`,
   `kerIdeal`, First Isomorphism Theorem
   (`PaperLib.GeneralizedBooleanAlgHom.quotientKerEquivOfSurjective`), and ideal correspondence
   (`PaperLib.Order.Ideal.genBoolQuotientIdealOrderIso`).
4. **Unital bridge to Heyting filter quotients (`PaperLib.Order.Heyting.Subdirect`)**: Contrast
   with `HeytingHom.quotientKerEquivOfSurjective`, which quotients a `HeytingAlgebra` by the order
   filter `f.ker = {a | f a = ⊤}` via implication congruence `a ⇨ b ∈ F ∧ b ⇨ a ∈ F`. On a
   general `GeneralizedBooleanAlgebra`, neither `⊤` nor `⇨` exists, and a
   `PaperLib.GeneralizedBooleanAlgHom` need not preserve `⊤` even when both algebras have `⊤`.
   When `[BooleanAlgebra A]` and `[BooleanAlgebra B]` are present (via
   `GeneralizedBooleanAlgebra.toBooleanAlgebra` whenever `[OrderTop]`) and
   `f : PaperLib.GeneralizedBooleanAlgHom A B` is surjective, `f` preserves `⊤` and `⇨`, inducing
   `f.toHeytingHomOfSurjective hf : HeytingHom A B` and a canonical order isomorphism
   `GenBoolQuotient f.kerIdeal ≃o (f.toHeytingHomOfSurjective hf).ker.HeytingQuotient` commuting
   with `HeytingHom.quotientKerEquivOfSurjective`.

## Main definitions

- `PaperLib.GeneralizedBooleanSubalgebra`, `PaperLib.GeneralizedBooleanSubalgebra.subtype`,
  `PaperLib.GeneralizedBooleanSubalgebra.closure`,
  `PaperLib.GeneralizedBooleanSubalgebra.principalIic`: subalgebras, generated subalgebras, and
  principal lower intervals.
- `PaperLib.GeneralizedBooleanAlgHom.rangeGenBoolSubalgebra`,
  `PaperLib.GeneralizedBooleanAlgHom.codRestrict`,
  `PaperLib.GeneralizedBooleanAlgHom.rangeRestrict`,
  `PaperLib.GeneralizedBooleanAlgHom.kerIdeal`: homomorphism ranges, corestrictions, and kernel
  ideals.
- `PaperLib.Order.Ideal.genBoolSymmDiffSetoid`, `PaperLib.Order.Ideal.GenBoolQuotient`,
  `PaperLib.Order.Ideal.mkGenBoolQuotient`, `PaperLib.Order.Ideal.liftGenBoolQuotient`,
  `PaperLib.Order.Ideal.mapGenBoolQuotient`,
  `PaperLib.GeneralizedBooleanAlgHom.quotientKerEquivRange`,
  `PaperLib.GeneralizedBooleanAlgHom.quotientKerEquivOfSurjective`,
  `PaperLib.Order.Ideal.comapGenBoolHom`, `PaperLib.Order.Ideal.genBoolQuotientIdealOrderIso`,
  `PaperLib.GeneralizedBooleanAlgHom.toHeytingHomOfSurjective`,
  `PaperLib.GeneralizedBooleanAlgHom.kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient`: ideal
  quotients, descent, isomorphism theorems, ideal correspondence, and Heyting bridge.

## Main results

- `PaperLib.GeneralizedBooleanSubalgebra.closure_induction`,
  `PaperLib.GeneralizedBooleanAlgHom.map_symmDiff`,
  `PaperLib.GeneralizedBooleanAlgEquiv.map_symmDiff`: structural induction and symmetric
  difference preservation.
- `PaperLib.GeneralizedBooleanAlgebra.exists_finset_disjoint_refinement`,
  `PaperLib.GeneralizedBooleanAlgebra.eq_sup_filter_of_refinement`,
  `PaperLib.GeneralizedBooleanAlgebra.subset_ideal_of_refinement`,
  `PaperLib.GeneralizedBooleanAlgebra.sup_symmDiff_sup_le`,
  `PaperLib.GeneralizedBooleanAlgebra.sdiff_symmDiff_sdiff_le`: finite disjoint refinements and
  symmetric-difference subadditivity.
- `PaperLib.Order.Ideal.symmDiff_mem_iff_exists_sup_eq`,
  `PaperLib.GeneralizedBooleanAlgHom.injective_iff_kerIdeal_eq_bot`,
  `PaperLib.Order.Ideal.nontrivial_genBoolQuotient_iff_isProper`,
  `PaperLib.GeneralizedBooleanAlgHom.toHeytingHomOfSurjective_surjective`,
  `PaperLib.GeneralizedBooleanAlgHom.quotientKerEquivOfSurjective_eq_heyting`: quotient
  characterizations and unital Heyting factorization.

## References

- M. H. Stone, *The theory of representations for Boolean algebras*, Trans. Amer. Math. Soc.
  **40** (1936), 37–111, `doi:10.1090/s0002-9947-1936-1501865-8`.
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser/Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
-/

public section

namespace PaperLib


open scoped symmDiff

variable {A B : Type*} [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] in
/-- Every homomorphism of generalized Boolean algebras preserves symmetric differences `∆`. -/
@[simp, grind =]
theorem GeneralizedBooleanAlgHom.map_symmDiff (f : GeneralizedBooleanAlgHom A B) (a b : A) :
    f (a ∆ b) = f a ∆ f b := by rw [symmDiff_def, symmDiff_def, map_sup, map_sdiff, map_sdiff]

variable {A B : Type*} [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] in
/-- Every isomorphism of generalized Boolean algebras preserves symmetric differences `∆`. -/
@[simp, grind =]
theorem GeneralizedBooleanAlgEquiv.map_symmDiff (e : GeneralizedBooleanAlgEquiv A B) (a b : A) :
    e (a ∆ b) = e a ∆ e b := e.toHom.map_symmDiff a b

/-! ### Generalized Boolean subalgebras, complete lattice, and closure induction -/

/-- A subalgebra of a generalized Boolean algebra `B`: a subset containing `⊥` and closed under
binary joins `⊔`, binary meets `⊓`, and relative complements `\`. -/
structure GeneralizedBooleanSubalgebra (B : Type*) [GeneralizedBooleanAlgebra B] where
  /-- The underlying subset of elements belonging to the subalgebra. -/
  carrier : Set B
  /-- Closure under binary joins `⊔`. -/
  sup_mem' : ∀ {a b : B}, a ∈ carrier → b ∈ carrier → a ⊔ b ∈ carrier
  /-- Closure under binary meets `⊓`. -/
  inf_mem' : ∀ {a b : B}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  /-- Closure under relative complements `\`. -/
  sdiff_mem' : ∀ {a b : B}, a ∈ carrier → b ∈ carrier → a \ b ∈ carrier
  /-- Membership of the bottom element `⊥`. -/
  bot_mem' : (⊥ : B) ∈ carrier

namespace GeneralizedBooleanSubalgebra

section Basic

variable {B : Type*} [GeneralizedBooleanAlgebra B]

/-- `SetLike` instance viewing a `GeneralizedBooleanSubalgebra B` as a subset of `B`. -/
instance instSetLike : SetLike (GeneralizedBooleanSubalgebra B) B where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Partial order on `GeneralizedBooleanSubalgebra B` by subset inclusion. -/
instance instPartialOrder : PartialOrder (GeneralizedBooleanSubalgebra B) :=
  .ofSetLike (GeneralizedBooleanSubalgebra B)

/-- Two generalized Boolean subalgebras are equal iff they contain the same elements. -/
@[ext] theorem ext {S T : GeneralizedBooleanSubalgebra B} (h : ∀ x : B, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

@[simp, grind =]
lemma mem_carrier {S : GeneralizedBooleanSubalgebra B} {x : B} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp, grind =] lemma mem_mk {s : Set B} (hsup hinf hsdiff hbot) {x : B} :
    x ∈ mk s hsup hinf hsdiff hbot ↔ x ∈ s := Iff.rfl

@[simp] lemma coe_mk (s : Set B) (hsup hinf hsdiff hbot) :
    (mk s hsup hinf hsdiff hbot : Set B) = s := rfl

@[simp] lemma bot_mem (S : GeneralizedBooleanSubalgebra B) : (⊥ : B) ∈ S := S.bot_mem'

lemma sup_mem {S : GeneralizedBooleanSubalgebra B} {a b : B} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊔ b ∈ S := S.sup_mem' ha hb

lemma inf_mem {S : GeneralizedBooleanSubalgebra B} {a b : B} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊓ b ∈ S := S.inf_mem' ha hb

lemma sdiff_mem {S : GeneralizedBooleanSubalgebra B} {a b : B} (ha : a ∈ S) (hb : b ∈ S) :
    a \ b ∈ S := S.sdiff_mem' ha hb

lemma symmDiff_mem {S : GeneralizedBooleanSubalgebra B} {a b : B} (ha : a ∈ S) (hb : b ∈ S) :
    a ∆ b ∈ S := S.sup_mem (S.sdiff_mem ha hb) (S.sdiff_mem hb ha)

/-- A generalized Boolean subalgebra is closed under finite joins `Finset.sup`. -/
theorem finsetSup_mem {ι : Type*} (S : GeneralizedBooleanSubalgebra B) (s : Finset ι) (g : ι → B)
    (hg : ∀ i ∈ s, g i ∈ S) : s.sup g ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact S.sup_mem (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Induced bottom element on a `GeneralizedBooleanSubalgebra`. -/
instance instBotCoe (S : GeneralizedBooleanSubalgebra B) : Bot S := ⟨⟨⊥, S.bot_mem⟩⟩

/-- Induced binary join on a `GeneralizedBooleanSubalgebra`. -/
instance instSupCoe (S : GeneralizedBooleanSubalgebra B) : Max S :=
  ⟨fun x y ↦ ⟨x.1 ⊔ y.1, S.sup_mem x.2 y.2⟩⟩

/-- Induced binary meet on a `GeneralizedBooleanSubalgebra`. -/
instance instInfCoe (S : GeneralizedBooleanSubalgebra B) : Min S :=
  ⟨fun x y ↦ ⟨x.1 ⊓ y.1, S.inf_mem x.2 y.2⟩⟩

/-- Induced relative complement on a `GeneralizedBooleanSubalgebra`. -/
instance instSDiffCoe (S : GeneralizedBooleanSubalgebra B) : SDiff S :=
  ⟨fun x y ↦ ⟨x.1 \ y.1, S.sdiff_mem x.2 y.2⟩⟩

@[simp, norm_cast, grind =]
lemma coe_sup {S : GeneralizedBooleanSubalgebra B} (x y : S) : (↑(x ⊔ y) : B) = ↑x ⊔ ↑y := rfl

@[simp, norm_cast, grind =]
lemma coe_inf {S : GeneralizedBooleanSubalgebra B} (x y : S) : (↑(x ⊓ y) : B) = ↑x ⊓ ↑y := rfl

@[simp, norm_cast, grind =]
lemma coe_sdiff {S : GeneralizedBooleanSubalgebra B} (x y : S) : (↑(x \ y) : B) = ↑x \ ↑y := rfl

@[simp, norm_cast] lemma coe_bot (S : GeneralizedBooleanSubalgebra B) : ((⊥ : S) : B) = ⊥ := rfl

/-- Every `GeneralizedBooleanSubalgebra B` inherits a `GeneralizedBooleanAlgebra` structure. -/
instance instGeneralizedBooleanAlgebraCoe (S : GeneralizedBooleanSubalgebra B) :
    GeneralizedBooleanAlgebra S :=
  Subtype.coe_injective.generalizedBooleanAlgebra Subtype.val .rfl .rfl
    coe_sup coe_inf (coe_bot S) coe_sdiff

@[simp, norm_cast, grind =] lemma coe_symmDiff {S : GeneralizedBooleanSubalgebra B} (x y : S) :
    (↑(x ∆ y) : B) = (↑x : B) ∆ ↑y := rfl

/-- Canonical injective generalized Boolean algebra homomorphism `S → B` via subtype coercion. -/
@[expose] def subtype (S : GeneralizedBooleanSubalgebra B) : GeneralizedBooleanAlgHom S B :=
  ⟨⟨⟨Subtype.val, coe_sup⟩, coe_inf⟩, coe_bot S⟩

theorem subtype_def (S : GeneralizedBooleanSubalgebra B) : (S.subtype : S → B) = Subtype.val := rfl

@[simp, norm_cast]
lemma coe_subtype (S : GeneralizedBooleanSubalgebra B) : ⇑S.subtype = ((↑) : S → B) := rfl

@[grind =]
lemma subtype_apply (S : GeneralizedBooleanSubalgebra B) (x : S) : S.subtype x = (x : B) := rfl

/-- The canonical inclusion `GeneralizedBooleanSubalgebra.subtype` is injective. -/
theorem subtype_injective (S : GeneralizedBooleanSubalgebra B) : Function.Injective S.subtype :=
  Subtype.coe_injective

end Basic

section LatticeAndClosure

variable {B : Type*} [GeneralizedBooleanAlgebra B]

/-- Top generalized Boolean subalgebra `⊤` with carrier `Set.univ`. -/
instance instTop : Top (GeneralizedBooleanSubalgebra B) :=
  ⟨⟨Set.univ, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, trivial⟩⟩

/-- Bottom generalized Boolean subalgebra `⊥` with carrier `{⊥}`. -/
instance instBot : Bot (GeneralizedBooleanSubalgebra B) :=
  ⟨⟨{⊥}, by rintro _ _ rfl rfl; simp, by rintro _ _ rfl rfl; simp,
    by rintro _ _ rfl rfl; simp, rfl⟩⟩

/-- Binary intersection of generalized Boolean subalgebras. -/
instance instInf : Min (GeneralizedBooleanSubalgebra B) where
  min S T := ⟨(S : Set B) ∩ T, fun ha hb ↦ ⟨S.sup_mem ha.1 hb.1, T.sup_mem ha.2 hb.2⟩,
    fun ha hb ↦ ⟨S.inf_mem ha.1 hb.1, T.inf_mem ha.2 hb.2⟩,
    fun ha hb ↦ ⟨S.sdiff_mem ha.1 hb.1, T.sdiff_mem ha.2 hb.2⟩, ⟨S.bot_mem, T.bot_mem⟩⟩

/-- Arbitrary intersection of generalized Boolean subalgebras. -/
instance instInfSet : InfSet (GeneralizedBooleanSubalgebra B) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set B)
      sup_mem' := fun ha hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sup_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS)
      inf_mem' := fun ha hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.inf_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS)
      sdiff_mem' := fun ha hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sdiff_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS)
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem }

/-- `GeneralizedBooleanSubalgebra B` is inhabited by `⊥` (`{⊥}`). -/
instance instInhabited : Inhabited (GeneralizedBooleanSubalgebra B) := ⟨⊥⟩

@[simp, norm_cast]
lemma coe_top_set : ((⊤ : GeneralizedBooleanSubalgebra B) : Set B) = Set.univ := rfl

@[simp, norm_cast]
lemma coe_bot_set : ((⊥ : GeneralizedBooleanSubalgebra B) : Set B) = {⊥} := rfl

@[simp, norm_cast] lemma coe_inf_set (S T : GeneralizedBooleanSubalgebra B) :
    ((S ⊓ T : GeneralizedBooleanSubalgebra B) : Set B) = (S : Set B) ∩ T := rfl

@[simp, norm_cast] lemma coe_sInf_set (𝒮 : Set (GeneralizedBooleanSubalgebra B)) :
    ((sInf 𝒮 : GeneralizedBooleanSubalgebra B) : Set B) = ⋂ S ∈ 𝒮, (S : Set B) := rfl

@[simp] lemma mem_top (x : B) : x ∈ (⊤ : GeneralizedBooleanSubalgebra B) := trivial

@[simp, grind =]
lemma mem_bot {x : B} : x ∈ (⊥ : GeneralizedBooleanSubalgebra B) ↔ x = ⊥ := Iff.rfl

@[simp, grind =] lemma mem_inf {S T : GeneralizedBooleanSubalgebra B} {x : B} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

@[simp, grind =] lemma mem_sInf {𝒮 : Set (GeneralizedBooleanSubalgebra B)} {x : B} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := by rw [← SetLike.mem_coe]; simp

/-- Generalized Boolean subalgebras of `B` form a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (GeneralizedBooleanSubalgebra B) where
  bot := ⊥
  bot_le S _ hx := hx.symm ▸ S.bot_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  __ := completeLatticeOfInf (GeneralizedBooleanSubalgebra B)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- The smallest `GeneralizedBooleanSubalgebra B` containing a subset `s : Set B`. -/
@[expose] def closure (s : Set B) : GeneralizedBooleanSubalgebra B :=
  sInf {S : GeneralizedBooleanSubalgebra B | s ⊆ S}

theorem closure_def (s : Set B) :
    closure s = sInf {S : GeneralizedBooleanSubalgebra B | s ⊆ S} := rfl

lemma mem_closure {s : Set B} {x : B} :
    x ∈ closure s ↔ ∀ S : GeneralizedBooleanSubalgebra B, s ⊆ S → x ∈ S := mem_sInf

@[simp] lemma subset_closure {s : Set B} : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hS ↦ hS hx

lemma mem_closure_of_mem {s : Set B} {x : B} (hx : x ∈ s) : x ∈ closure s := subset_closure hx

/-- Galois insertion property: `closure s ≤ S ↔ s ⊆ S`. -/
@[simp, grind =] theorem closure_le {s : Set B} {S : GeneralizedBooleanSubalgebra B} :
    closure s ≤ S ↔ s ⊆ S := ⟨subset_closure.trans, fun h ↦ sInf_le h⟩

/-- Monotonicity of `GeneralizedBooleanSubalgebra.closure`. -/
theorem closure_mono {s t : Set B} (hst : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (hst.trans subset_closure)

/-- Characterization of `closure s` as the least subalgebra containing `s`. -/
theorem closure_eq_of_le {s : Set B} {S : GeneralizedBooleanSubalgebra B}
    (hs : s ⊆ S) (hS : S ≤ closure s) : closure s = S := le_antisymm (closure_le.mpr hs) hS

/-- Structural induction principle for `GeneralizedBooleanSubalgebra.closure`: a predicate `p` on
`closure s` holds everywhere if it holds on `s` and `⊥` and is preserved under `⊔`, `⊓`, and `\`. -/
@[elab_as_elim]
theorem closure_induction {s : Set B} {p : (x : B) → x ∈ closure s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (subset_closure hx))
    (bot : p ⊥ (bot_mem (closure s)))
    (sup : ∀ x y hx hy, p x hx → p y hy → p (x ⊔ y) (sup_mem hx hy))
    (inf : ∀ x y hx hy, p x hx → p y hy → p (x ⊓ y) (inf_mem hx hy))
    (sdiff : ∀ x y hx hy, p x hx → p y hy → p (x \ y) (sdiff_mem hx hy))
    {x : B} (hx : x ∈ closure s) : p x hx := by
  let S : GeneralizedBooleanSubalgebra B :=
    { carrier := {y : B | ∃ hy : y ∈ closure s, p y hy}
      sup_mem' := fun ⟨hx₁, px₁⟩ ⟨hx₂, px₂⟩ ↦ ⟨sup_mem hx₁ hx₂, sup _ _ hx₁ hx₂ px₁ px₂⟩
      inf_mem' := fun ⟨hx₁, px₁⟩ ⟨hx₂, px₂⟩ ↦ ⟨inf_mem hx₁ hx₂, inf _ _ hx₁ hx₂ px₁ px₂⟩
      sdiff_mem' := fun ⟨hx₁, px₁⟩ ⟨hx₂, px₂⟩ ↦ ⟨sdiff_mem hx₁ hx₂, sdiff _ _ hx₁ hx₂ px₁ px₂⟩
      bot_mem' := ⟨bot_mem (closure s), bot⟩ }
  exact (closure_le (S := S).mpr (fun y hy ↦ ⟨subset_closure hy, mem y hy⟩) hx).2

/-- Every principal lower interval `Set.Iic a` (`[⊥, a]`) is a generalized Boolean subalgebra. -/
@[expose] def principalIic (a : B) : GeneralizedBooleanSubalgebra B :=
  ⟨Set.Iic a, fun ha hb ↦ sup_le ha hb, fun ha _ ↦ inf_le_left.trans ha,
    fun ha _ ↦ sdiff_le.trans ha, bot_le⟩

theorem principalIic_def (a : B) : (principalIic a : Set B) = Set.Iic a := rfl

@[simp, grind =] lemma mem_principalIic {a x : B} : x ∈ principalIic a ↔ x ≤ a := Iff.rfl

end LatticeAndClosure

/-- Positive witness on `Bool × Bool`: `principalIic (true, false)` is a proper (`≠ ⊤`), nontrivial
`GeneralizedBooleanSubalgebra (Bool × Bool)` omitting `⊤ = (true, true)`. -/
theorem exists_proper_nontrivial_boolProd :
    ∃ S : GeneralizedBooleanSubalgebra (Bool × Bool),
      S ≠ ⊤ ∧ (⊤ : Bool × Bool) ∉ S ∧ Nontrivial S := by
  refine ⟨principalIic (true, false), fun htop ↦ ?_, by rw [mem_principalIic]; decide,
    ⟨⟨(false, false), by rw [mem_principalIic]; decide⟩,
      ⟨(true, false), by rw [mem_principalIic]⟩,
      fun heq ↦ absurd (congrArg Subtype.val heq) (by decide)⟩⟩
  have hmem : ((false, true) : Bool × Bool) ∈ principalIic (true, false) :=
    htop ▸ mem_top (false, true)
  rw [mem_principalIic] at hmem; exact absurd hmem (by decide)

/-- Non-redundancy witness on `Bool × Bool`: `{(false, false), (true, false), (true, true)}`
contains `⊥` and `⊤` and is closed under `⊔` and `⊓`, yet is not the carrier of any
`GeneralizedBooleanSubalgebra` because `(true, true) \ (true, false) = (false, true)` lies outside
it. -/
theorem not_exists_coe_eq_three_elem_boolProd :
    let s : Set (Bool × Bool) := {(false, false), (true, false), (true, true)}
    (⊥ : Bool × Bool) ∈ s ∧ (⊤ : Bool × Bool) ∈ s ∧ SupClosed s ∧ InfClosed s ∧
      ¬ ∃ S : GeneralizedBooleanSubalgebra (Bool × Bool), (S : Set (Bool × Bool)) = s := by
  dsimp only
  refine ⟨Or.inl rfl, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
  · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp at ha hb ⊢
  · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp at ha hb ⊢
  · rintro ⟨S, hS⟩
    have htop : ((true, true) : Bool × Bool) ∈ S := by
      rw [← SetLike.mem_coe, hS]; exact Or.inr (Or.inr rfl)
    have htf : ((true, false) : Bool × Bool) ∈ S := by
      rw [← SetLike.mem_coe, hS]; exact Or.inr (Or.inl rfl)
    have hsdiff : ((true, true) : Bool × Bool) \ (true, false) ∈ (S : Set (Bool × Bool)) :=
      S.sdiff_mem htop htf
    rw [hS] at hsdiff; exact absurd hsdiff (by decide)

end GeneralizedBooleanSubalgebra

namespace GeneralizedBooleanAlgHom

variable {A B : Type*} [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]

/-- The image of `f : GeneralizedBooleanAlgHom A B` as a `GeneralizedBooleanSubalgebra B`. -/
@[expose] def rangeGenBoolSubalgebra (f : GeneralizedBooleanAlgHom A B) :
    GeneralizedBooleanSubalgebra B where
  carrier := Set.range f
  sup_mem' := by rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩; exact ⟨a₁ ⊔ a₂, map_sup f a₁ a₂⟩
  inf_mem' := by rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩; exact ⟨a₁ ⊓ a₂, map_inf f a₁ a₂⟩
  sdiff_mem' := by rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩; exact ⟨a₁ \ a₂, f.map_sdiff a₁ a₂⟩
  bot_mem' := ⟨⊥, map_bot f⟩

theorem rangeGenBoolSubalgebra_def (f : GeneralizedBooleanAlgHom A B) :
    (f.rangeGenBoolSubalgebra : Set B) = Set.range f := rfl

@[simp] lemma coe_rangeGenBoolSubalgebra (f : GeneralizedBooleanAlgHom A B) :
    (f.rangeGenBoolSubalgebra : Set B) = Set.range f := rfl

@[simp, grind =] lemma mem_rangeGenBoolSubalgebra {f : GeneralizedBooleanAlgHom A B} {b : B} :
    b ∈ f.rangeGenBoolSubalgebra ↔ ∃ a : A, f a = b := Iff.rfl

lemma rangeGenBoolSubalgebra_eq_top_iff {f : GeneralizedBooleanAlgHom A B} :
    f.rangeGenBoolSubalgebra = ⊤ ↔ Function.Surjective f := by
  rw [← SetLike.coe_set_eq, coe_rangeGenBoolSubalgebra, GeneralizedBooleanSubalgebra.coe_top_set,
    Set.range_eq_univ]

/-- Corestriction of `f : GeneralizedBooleanAlgHom A B` to a target subalgebra containing its
image. -/
@[expose] def codRestrict (f : GeneralizedBooleanAlgHom A B) (S : GeneralizedBooleanSubalgebra B)
    (hf : ∀ a : A, f a ∈ S) : GeneralizedBooleanAlgHom A S :=
  ⟨⟨⟨fun a ↦ ⟨f a, hf a⟩, fun a b ↦ Subtype.ext (map_sup f a b)⟩,
    fun a b ↦ Subtype.ext (map_inf f a b)⟩, Subtype.ext (map_bot f)⟩

theorem codRestrict_def (f : GeneralizedBooleanAlgHom A B) (S : GeneralizedBooleanSubalgebra B)
    (hf : ∀ a : A, f a ∈ S) : (f.codRestrict S hf : A → S) = fun a ↦ ⟨f a, hf a⟩ := rfl

@[simp, grind =]
lemma coe_codRestrict_apply (f : GeneralizedBooleanAlgHom A B) (S : GeneralizedBooleanSubalgebra B)
    (hf : ∀ a : A, f a ∈ S) (a : A) : (f.codRestrict S hf a : B) = f a := rfl

@[simp] lemma subtype_comp_codRestrict (f : GeneralizedBooleanAlgHom A B)
    (S : GeneralizedBooleanSubalgebra B) (hf : ∀ a : A, f a ∈ S) :
    S.subtype.comp (f.codRestrict S hf) = f := by ext; rfl

/-- Corestriction of `f : GeneralizedBooleanAlgHom A B` onto `f.rangeGenBoolSubalgebra`. -/
@[expose] def rangeRestrict (f : GeneralizedBooleanAlgHom A B) :
    GeneralizedBooleanAlgHom A f.rangeGenBoolSubalgebra :=
  f.codRestrict f.rangeGenBoolSubalgebra fun a ↦ ⟨a, rfl⟩

theorem rangeRestrict_def (f : GeneralizedBooleanAlgHom A B) :
    f.rangeRestrict = f.codRestrict f.rangeGenBoolSubalgebra (fun a ↦ ⟨a, rfl⟩) := rfl

@[simp, grind =] lemma coe_rangeRestrict_apply (f : GeneralizedBooleanAlgHom A B) (a : A) :
    (f.rangeRestrict a : B) = f a := rfl

lemma rangeRestrict_surjective (f : GeneralizedBooleanAlgHom A B) :
    Function.Surjective f.rangeRestrict := fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩

end GeneralizedBooleanAlgHom

/-! ### Finite pairwise-disjoint refinement and symmetric-difference subadditivity -/

namespace GeneralizedBooleanAlgebra

variable {B : Type*} [GeneralizedBooleanAlgebra B]

private lemma inf_finsetSup_eq {ι : Type*} (b : B) (s : Finset ι) (g : ι → B) :
    b ⊓ s.sup g = s.sup (fun i ↦ b ⊓ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- **Finite Pairwise-Disjoint Refinement**: for every finite subset `F : Finset B` of a
generalized Boolean algebra `B`, there exists `R : Finset B` such that `⊥ ∉ R`, `R` is pairwise
disjoint, every `r ∈ R` lies below some `a ∈ F` and belongs to every `GeneralizedBooleanSubalgebra`
containing `F`, every `r ∈ R` and `a ∈ F` satisfy `r ≤ a ∨ Disjoint r a`, and every `a ∈ F` is the
join of `{r ∈ R | r ≤ a}` witnessed without decidability assumptions on `B`. -/
theorem exists_finset_disjoint_refinement (F : Finset B) :
    ∃ R : Finset B,
      ⊥ ∉ R ∧
      (R : Set B).PairwiseDisjoint id ∧
      (∀ r ∈ R, (∃ a ∈ F, r ≤ a) ∧
        ∀ S : GeneralizedBooleanSubalgebra B, (F : Set B) ⊆ S → r ∈ S) ∧
      (∀ r ∈ R, ∀ a ∈ F, r ≤ a ∨ Disjoint r a) ∧
      (∀ a ∈ F, ∃ Ra : Finset B, Ra ⊆ R ∧ (∀ r ∈ R, r ∈ Ra ↔ r ≤ a) ∧ a = Ra.sup id) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.notMem_empty ⊥, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert b F _ ih =>
    obtain ⟨R, _, hdisj, hsub, hdich, hsup⟩ := ih
    let u : B := R.sup id
    let R' : Finset B := (R.image (· ⊓ b) ∪ R.image (· \ b) ∪ {b \ u}).erase ⊥
    have hmem_R' : ∀ {x : B}, x ∈ R' ↔ x ≠ ⊥ ∧
        (((∃ r ∈ R, r ⊓ b = x) ∨ (∃ r ∈ R, r \ b = x)) ∨ x = b \ u) := fun {x} ↦ by
      simp only [R', Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    have hle_u_piece : ∀ {x : B}, ((∃ r ∈ R, r ⊓ b = x) ∨ (∃ r ∈ R, r \ b = x)) → x ≤ u := by
      rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact inf_le_left.trans (Finset.le_sup (f := id) hr)
      · exact sdiff_le.trans (Finset.le_sup (f := id) hr)
    have hle_u_F : ∀ a ∈ F, a ≤ u := fun a ha ↦
      let ⟨_, hRaR, _, ha_eq⟩ := hsup a ha; ha_eq.trans_le (Finset.sup_mono hRaR)
    refine ⟨R', Finset.notMem_erase ⊥ _, ?_, ?_, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨_, hp₁ | rfl⟩ := hmem_R'.mp (Finset.mem_coe.mp hx₁) <;>
        obtain ⟨_, hp₂ | rfl⟩ := hmem_R'.mp (Finset.mem_coe.mp hx₂)
      · rcases hp₁ with ⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩ <;>
          rcases hp₂ with ⟨r₂, hr₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩
        · exact (hdisj hr₁ hr₂ fun h ↦ hne (congrArg (· ⊓ b) h)).mono inf_le_left inf_le_left
        · exact disjoint_sdiff_self_right.mono_left inf_le_right
        · exact disjoint_sdiff_self_left.mono_right inf_le_right
        · exact (hdisj hr₁ hr₂ fun h ↦ hne (congrArg (· \ b) h)).mono sdiff_le sdiff_le
      · exact disjoint_sdiff_self_right.mono_left (hle_u_piece hp₁)
      · exact disjoint_sdiff_self_left.mono_right (hle_u_piece hp₂)
      · exact (hne rfl).elim
    · intro x hx
      obtain ⟨_, hx_cases⟩ := hmem_R'.mp hx
      refine ⟨?_, fun S hS ↦ ?_⟩
      · rcases hx_cases with (⟨_, _, rfl⟩ | ⟨r, hr, rfl⟩) | rfl
        · exact ⟨b, Finset.mem_insert_self b F, inf_le_right⟩
        · obtain ⟨a, haF, hra⟩ := (hsub r hr).1
          exact ⟨a, Finset.mem_insert_of_mem haF, sdiff_le.trans hra⟩
        · exact ⟨b, Finset.mem_insert_self b F, sdiff_le⟩
      · have hbS : b ∈ S := hS (Finset.mem_coe.mpr (Finset.mem_insert_self b F))
        have hFS : (F : Set B) ⊆ S :=
          fun y hy ↦ hS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
        rcases hx_cases with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | rfl
        · exact S.inf_mem ((hsub r hr).2 S hFS) hbS
        · exact S.sdiff_mem ((hsub r hr).2 S hFS) hbS
        · exact S.sdiff_mem hbS (S.finsetSup_mem R id fun r hr ↦ (hsub r hr).2 S hFS)
    · intro x hx a ha
      obtain ⟨_, hx_cases⟩ := hmem_R'.mp hx
      rcases Finset.mem_insert.mp ha with hab | haF
      · subst hab
        rcases hx_cases with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl
        · exact Or.inl inf_le_right
        · exact Or.inr disjoint_sdiff_self_left
        · exact Or.inl sdiff_le
      · rcases hx_cases with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | rfl
        · exact (hdich r hr a haF).imp (inf_le_left.trans) (fun h ↦ h.mono_left inf_le_left)
        · exact (hdich r hr a haF).imp (sdiff_le.trans) (fun h ↦ h.mono_left sdiff_le)
        · exact Or.inr (disjoint_sdiff_self_left.mono_right (hle_u_F a haF))
    · intro a ha
      refine ⟨R'.filter (· ≤ a), Finset.filter_subset _ _,
        fun x hx ↦ Finset.mem_filter.trans (and_iff_right hx),
        le_antisymm ?_ (Finset.sup_le fun _ hx ↦ (Finset.mem_filter.mp hx).2)⟩
      have hpiece : ∀ z : B, (((∃ r ∈ R, r ⊓ b = z) ∨ (∃ r ∈ R, r \ b = z)) ∨ z = b \ u) →
          z ≤ a → z ≤ (R'.filter (· ≤ a)).sup id := fun z hz hza ↦ by
        by_cases hzbot : z = ⊥
        · exact hzbot.symm ▸ bot_le
        · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hmem_R'.mpr ⟨hzbot, hz⟩, hza⟩)
      rcases Finset.mem_insert.mp ha with hab | haF
      · subst hab
        calc
          a = (a ⊓ u) ⊔ (a \ u) := (sup_inf_sdiff a u).symm
          _ ≤ (R'.filter (· ≤ a)).sup id := by
            refine sup_le ?_ (hpiece (a \ u) (Or.inr rfl) sdiff_le)
            rw [inf_finsetSup_eq]
            refine Finset.sup_le fun r hr ↦ ?_
            rw [inf_comm]
            exact hpiece (r ⊓ a) (Or.inl (Or.inl ⟨r, hr, rfl⟩)) inf_le_right
      · obtain ⟨Ra, hRaR, hRa_iff, ha_eq⟩ := hsup a haF
        conv_lhs => rw [ha_eq]
        refine Finset.sup_le fun r hrRa ↦ ?_
        have hrR : r ∈ R := hRaR hrRa
        have hra : r ≤ a := (hRa_iff r hrR).mp hrRa
        exact (sup_inf_sdiff r b).symm.trans_le
          (sup_le (hpiece (r ⊓ b) (Or.inl (Or.inl ⟨r, hrR, rfl⟩)) (inf_le_left.trans hra))
            (hpiece (r \ b) (Or.inl (Or.inr ⟨r, hrR, rfl⟩)) (sdiff_le.trans hra)))

/-- Whenever `· ≤ a` is decidable, the witness subset `Ra` in `exists_finset_disjoint_refinement`
equals `R.filter (· ≤ a)` and satisfies `a = (R.filter (· ≤ a)).sup id`. -/
theorem eq_sup_filter_of_refinement {R Ra : Finset B} {a : B} [DecidablePred (· ≤ a)]
    (hsub : Ra ⊆ R) (hiff : ∀ r ∈ R, r ∈ Ra ↔ r ≤ a) (hsup : a = Ra.sup id) :
    Ra = R.filter (· ≤ a) ∧ a = (R.filter (· ≤ a)).sup id := by
  have hRa : Ra = R.filter (· ≤ a) := Finset.ext fun r ↦ by
    rw [Finset.mem_filter]
    exact ⟨fun hr ↦ ⟨hsub hr, (hiff r (hsub hr)).mp hr⟩, fun ⟨hr, hra⟩ ↦ (hiff r hr).mpr hra⟩
  exact ⟨hRa, hRa ▸ hsup⟩

/-- If every element of `R` lies below some element of `F` and `(F : Set B) ⊆ I` for an order
ideal `I : Order.Ideal B`, then `(R : Set B) ⊆ I`. -/
theorem subset_ideal_of_refinement {F R : Finset B} {I : _root_.Order.Ideal B}
    (hFI : (F : Set B) ⊆ I) (href : ∀ r ∈ R, ∃ a ∈ F, r ≤ a) : (R : Set B) ⊆ I :=
  fun r hr ↦ let ⟨_, haF, hra⟩ := href r hr; I.lower hra (hFI haF)

/-- In any generalized Boolean algebra, `(x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)`. -/
theorem sup_symmDiff_sup_le (x₁ y₁ x₂ y₂ : B) :
    (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
  let u : B := (x₁ ⊔ y₁) ⊔ (x₂ ⊔ y₂)
  exact Subtype.coe_le_coe.mpr (BooleanAlgebra.sup_symmDiff_sup_le
    (⟨x₁, le_sup_left.trans le_sup_left⟩ : Set.Iic u) ⟨y₁, le_sup_right.trans le_sup_left⟩
    ⟨x₂, le_sup_left.trans le_sup_right⟩ ⟨y₂, le_sup_right.trans le_sup_right⟩)

/-- In any generalized Boolean algebra, `(x₁ \ y₁) ∆ (x₂ \ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)`. -/
theorem sdiff_symmDiff_sdiff_le (x₁ y₁ x₂ y₂ : B) :
    (x₁ \ y₁) ∆ (x₂ \ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
  let u : B := (x₁ ⊔ y₁) ⊔ (x₂ ⊔ y₂)
  let x₁' : Set.Iic u := ⟨x₁, le_sup_left.trans le_sup_left⟩
  let y₁' : Set.Iic u := ⟨y₁, le_sup_right.trans le_sup_left⟩
  let x₂' : Set.Iic u := ⟨x₂, le_sup_left.trans le_sup_right⟩
  let y₂' : Set.Iic u := ⟨y₂, le_sup_right.trans le_sup_right⟩
  have hIic : (x₁' \ y₁') ∆ (x₂' \ y₂') ≤ (x₁' ∆ x₂') ⊔ (y₁' ∆ y₂') := by
    rw [sdiff_eq, sdiff_eq, ← compl_symmDiff_compl y₁' y₂']
    exact BooleanAlgebra.inf_symmDiff_inf_le x₁' y₁'ᶜ x₂' y₂'ᶜ
  exact Subtype.coe_le_coe.mpr hIic

end GeneralizedBooleanAlgebra

/-! ### Quotients of generalized Boolean algebras by order ideals -/

namespace Order.Ideal

section QuotientConstruction

variable {B : Type*} [GeneralizedBooleanAlgebra B]

/-- Join-perturbation characterization of symmetric-difference membership in an order ideal `I` of
a generalized Boolean algebra: `x ∆ y ∈ I` iff `x ⊔ i = y ⊔ j` for some `i, j ∈ I`. -/
theorem symmDiff_mem_iff_exists_sup_eq {I : _root_.Order.Ideal B} {x y : B} :
    x ∆ y ∈ I ↔ ∃ i ∈ I, ∃ j ∈ I, x ⊔ i = y ⊔ j := by
  refine ⟨fun hxy ↦ ⟨y \ x, I.lower le_sup_right hxy, x \ y, I.lower le_sup_left hxy,
    (sup_sdiff_self_right x y).trans ((sup_comm x y).trans (sup_sdiff_self_right y x).symm)⟩, ?_⟩
  rintro ⟨i, hi, j, hj, heq⟩
  exact I.sup_mem (I.lower (sdiff_le_iff.mpr (le_sup_left.trans_eq heq)) hj)
    (I.lower (sdiff_le_iff.mpr (le_sup_left.trans_eq heq.symm)) hi)

lemma genBool_mem_iff_of_symmDiff_mem {I J : _root_.Order.Ideal B} (hIJ : I ≤ J) {x y : B}
    (hxy : x ∆ y ∈ I) : x ∈ J ↔ y ∈ J :=
  ⟨fun hx ↦ J.lower (le_symmDiff_sup_left x y) (J.sup_mem (hIJ hxy) hx),
   fun hy ↦ J.lower (le_symmDiff_sup_right x y) (J.sup_mem (hIJ hxy) hy)⟩

/-- Symmetric-difference congruence `Setoid B` associated with `I : Order.Ideal B`. -/
@[expose] def genBoolSymmDiffSetoid (I : _root_.Order.Ideal B) : Setoid B where
  r x y := x ∆ y ∈ I
  iseqv := ⟨fun _ ↦ by simp, fun h ↦ by rwa [symmDiff_comm],
    fun {x y z} hxy hyz ↦ I.lower (symmDiff_triangle x y z) (I.sup_mem hxy hyz)⟩

@[simp] lemma genBoolSymmDiffSetoid_rel_iff {I : _root_.Order.Ideal B} {x y : B} :
    genBoolSymmDiffSetoid I x y ↔ x ∆ y ∈ I := Iff.rfl

lemma genBoolSymmDiffSetoid_sup {I : _root_.Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : genBoolSymmDiffSetoid I x₁ x₂) (hy : genBoolSymmDiffSetoid I y₁ y₂) :
    genBoolSymmDiffSetoid I (x₁ ⊔ y₁) (x₂ ⊔ y₂) :=
  I.lower (GeneralizedBooleanAlgebra.sup_symmDiff_sup_le x₁ y₁ x₂ y₂) (I.sup_mem hx hy)

lemma genBoolSymmDiffSetoid_inf {I : _root_.Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : genBoolSymmDiffSetoid I x₁ x₂) (hy : genBoolSymmDiffSetoid I y₁ y₂) :
    genBoolSymmDiffSetoid I (x₁ ⊓ y₁) (x₂ ⊓ y₂) :=
  I.lower (BooleanAlgebra.inf_symmDiff_inf_le x₁ y₁ x₂ y₂) (I.sup_mem hx hy)

lemma genBoolSymmDiffSetoid_sdiff {I : _root_.Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : genBoolSymmDiffSetoid I x₁ x₂) (hy : genBoolSymmDiffSetoid I y₁ y₂) :
    genBoolSymmDiffSetoid I (x₁ \ y₁) (x₂ \ y₂) :=
  I.lower (GeneralizedBooleanAlgebra.sdiff_symmDiff_sdiff_le x₁ y₁ x₂ y₂) (I.sup_mem hx hy)

/-- The quotient generalized Boolean algebra `B / I` modulo `genBoolSymmDiffSetoid I`. -/
@[expose] def GenBoolQuotient (I : _root_.Order.Ideal B) : Type _ :=
  Quotient (genBoolSymmDiffSetoid I)

theorem genBoolQuotient_def (I : _root_.Order.Ideal B) :
    GenBoolQuotient I = Quotient (genBoolSymmDiffSetoid I) := rfl

/-- Constructive `GeneralizedBooleanAlgebra` instance on `Order.Ideal.GenBoolQuotient I`, defined
explicitly via `Quotient.map₂` and `Quotient.lift₂` without invoking choice. -/
instance instGeneralizedBooleanAlgebraGenBoolQuotient (I : _root_.Order.Ideal B) :
    GeneralizedBooleanAlgebra (GenBoolQuotient I) where
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ hx _ _ hy ↦ genBoolSymmDiffSetoid_sup hx hy
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ hx _ _ hy ↦ genBoolSymmDiffSetoid_inf hx hy
  sdiff := Quotient.map₂ (· \ ·) fun _ _ hx _ _ hy ↦ genBoolSymmDiffSetoid_sdiff hx hy
  bot := Quotient.mk (genBoolSymmDiffSetoid I) ⊥
  le := Quotient.lift₂ (fun x y ↦ x \ y ∈ I) fun _ _ _ _ hx hy ↦
    propext (genBool_mem_iff_of_symmDiff_mem le_rfl (genBoolSymmDiffSetoid_sdiff hx hy))
  le_refl := Quotient.ind fun x ↦ by change x \ x ∈ I; simp
  le_trans := Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z hxy hyz ↦
    I.lower (sdiff_triangle x y z) (I.sup_mem hxy hyz)
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ hxy hyx ↦
    Quotient.sound (I.sup_mem hxy hyx)
  le_sup_left := Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
    change x \ (x ⊔ y) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_left]; exact I.bot_mem
  le_sup_right := Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
    change y \ (x ⊔ y) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_right]; exact I.bot_mem
  sup_le := Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z hxz hyz ↦ by
    change (x ⊔ y) \ z ∈ I; rw [sup_sdiff]; exact I.sup_mem hxz hyz
  inf_le_left := Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
    change (x ⊓ y) \ x ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_left]; exact I.bot_mem
  inf_le_right := Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
    change (x ⊓ y) \ y ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_right]; exact I.bot_mem
  le_inf := Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z hxy hxz ↦ by
    change x \ (y ⊓ z) ∈ I; rw [sdiff_inf]; exact I.sup_mem hxy hxz
  le_sup_inf := Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z ↦ by
    change ((x ⊔ y) ⊓ (x ⊔ z)) \ (x ⊔ y ⊓ z) ∈ I
    rw [sdiff_eq_bot_iff.mpr le_sup_inf]; exact I.bot_mem
  sup_inf_sdiff := Quotient.ind fun x ↦ Quotient.ind fun y ↦
    congrArg (Quotient.mk (genBoolSymmDiffSetoid I)) (sup_inf_sdiff x y)
  inf_inf_sdiff := Quotient.ind fun x ↦ Quotient.ind fun y ↦
    congrArg (Quotient.mk (genBoolSymmDiffSetoid I)) (inf_inf_sdiff x y)

/-- Canonical surjective generalized Boolean algebra homomorphism `π_I : B → B / I`. -/
@[expose] def mkGenBoolQuotient (I : _root_.Order.Ideal B) :
    GeneralizedBooleanAlgHom B (GenBoolQuotient I) :=
  ⟨⟨⟨Quotient.mk (genBoolSymmDiffSetoid I), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl⟩

theorem mkGenBoolQuotient_def (I : _root_.Order.Ideal B) :
    (mkGenBoolQuotient I : B → GenBoolQuotient I) = Quotient.mk (genBoolSymmDiffSetoid I) := rfl

/-- Induction principle for `Order.Ideal.GenBoolQuotient` along `Order.Ideal.mkGenBoolQuotient`. -/
@[elab_as_elim] theorem GenBoolQuotient.ind {I : _root_.Order.Ideal B}
    {motive : GenBoolQuotient I → Prop} (h : ∀ x : B, motive (mkGenBoolQuotient I x))
    (q : GenBoolQuotient I) : motive q := Quotient.ind h q

/-- The canonical projection `Order.Ideal.mkGenBoolQuotient I` is surjective. -/
theorem mkGenBoolQuotient_surjective (I : _root_.Order.Ideal B) :
    Function.Surjective (mkGenBoolQuotient I) := Quotient.mk_surjective

lemma mkGenBoolQuotient_isProper (I : _root_.Order.Ideal B) : (mkGenBoolQuotient I).IsProper :=
  GeneralizedBooleanAlgHom.IsProper.of_surjective (mkGenBoolQuotient_surjective I)

/-- Quotient equality criterion `[x]_I = [y]_I ↔ x ∆ y ∈ I`. -/
@[simp, grind =] theorem mkGenBoolQuotient_eq_iff {I : _root_.Order.Ideal B} {x y : B} :
    mkGenBoolQuotient I x = mkGenBoolQuotient I y ↔ x ∆ y ∈ I := Quotient.eq

/-- Alternative quotient equality criterion `[x]_I = [y]_I ↔ ∃ i ∈ I, ∃ j ∈ I, x ⊔ i = y ⊔ j`. -/
theorem mkGenBoolQuotient_eq_iff_exists_sup_eq {I : _root_.Order.Ideal B} {x y : B} :
    mkGenBoolQuotient I x = mkGenBoolQuotient I y ↔ ∃ i ∈ I, ∃ j ∈ I, x ⊔ i = y ⊔ j :=
  mkGenBoolQuotient_eq_iff.trans symmDiff_mem_iff_exists_sup_eq

/-- Quotient order criterion `[x]_I ≤ [y]_I ↔ x \ y ∈ I`. -/
@[simp, grind =] theorem mkGenBoolQuotient_le_iff {I : _root_.Order.Ideal B} {x y : B} :
    mkGenBoolQuotient I x ≤ mkGenBoolQuotient I y ↔ x \ y ∈ I := Iff.rfl

/-- Quotient bottom criterion `[x]_I = ⊥ ↔ x ∈ I`. -/
@[simp, grind =] theorem mkGenBoolQuotient_eq_bot_iff {I : _root_.Order.Ideal B} {x : B} :
    mkGenBoolQuotient I x = ⊥ ↔ x ∈ I :=
  mkGenBoolQuotient_eq_iff.trans ((symmDiff_bot x).symm ▸ Iff.rfl)

end QuotientConstruction

section UniversalAndFunctorialDescent

variable {A B C : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] [GeneralizedBooleanAlgebra C]

/-- Universal descent of `f : GeneralizedBooleanAlgHom B C` vanishing on `I : Order.Ideal B`. -/
@[expose] def liftGenBoolQuotient (I : _root_.Order.Ideal B) (f : GeneralizedBooleanAlgHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) : GeneralizedBooleanAlgHom (GenBoolQuotient I) C :=
  ⟨⟨⟨Quotient.lift f fun a b hab ↦ symmDiff_eq_bot.mp ((f.map_symmDiff a b).symm.trans
      (hf (a ∆ b) (genBoolSymmDiffSetoid_rel_iff.mp hab))),
    Quotient.ind fun a ↦ Quotient.ind fun b ↦ map_sup f a b⟩,
    Quotient.ind fun a ↦ Quotient.ind fun b ↦ map_inf f a b⟩, map_bot f⟩

theorem liftGenBoolQuotient_def (I : _root_.Order.Ideal B) (f : GeneralizedBooleanAlgHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) :
    (liftGenBoolQuotient I f hf : GenBoolQuotient I → C) = Quotient.lift f fun a b hab ↦
      symmDiff_eq_bot.mp ((f.map_symmDiff a b).symm.trans
        (hf (a ∆ b) (genBoolSymmDiffSetoid_rel_iff.mp hab))) := rfl

@[simp, grind =] lemma liftGenBoolQuotient_mk (I : _root_.Order.Ideal B)
    (f : GeneralizedBooleanAlgHom B C) (hf : ∀ x ∈ I, f x = ⊥) (x : B) :
    liftGenBoolQuotient I f hf (mkGenBoolQuotient I x) = f x :=
  congrFun (liftGenBoolQuotient_def I f hf) (mkGenBoolQuotient I x)

@[simp, grind =] lemma liftGenBoolQuotient_comp_mk (I : _root_.Order.Ideal B)
    (f : GeneralizedBooleanAlgHom B C) (hf : ∀ x ∈ I, f x = ⊥) :
    (liftGenBoolQuotient I f hf).comp (mkGenBoolQuotient I) = f :=
  DFunLike.ext _ _ (liftGenBoolQuotient_mk I f hf)

lemma ext_genBoolQuotient {I : _root_.Order.Ideal B}
    {g₁ g₂ : GeneralizedBooleanAlgHom (GenBoolQuotient I) C}
    (h : ∀ x : B, g₁ (mkGenBoolQuotient I x) = g₂ (mkGenBoolQuotient I x)) : g₁ = g₂ :=
  DFunLike.ext _ _ (GenBoolQuotient.ind h)

/-- Uniqueness of universal descent out of `GenBoolQuotient I`. -/
theorem liftGenBoolQuotient_unique {I : _root_.Order.Ideal B} {f : GeneralizedBooleanAlgHom B C}
    (hf : ∀ x ∈ I, f x = ⊥) {g : GeneralizedBooleanAlgHom (GenBoolQuotient I) C}
    (hg : g.comp (mkGenBoolQuotient I) = f) : g = liftGenBoolQuotient I f hf :=
  ext_genBoolQuotient fun x ↦ by
    rw [← GeneralizedBooleanAlgHom.comp_apply, hg, ← liftGenBoolQuotient_mk I f hf x]

/-- Functorial descent of `f : GeneralizedBooleanAlgHom A B` mapping `I` into `J`. -/
@[expose] def mapGenBoolQuotient (I : _root_.Order.Ideal A) (J : _root_.Order.Ideal B)
    (f : GeneralizedBooleanAlgHom A B)
    (hf : ∀ x ∈ I, f x ∈ J) : GeneralizedBooleanAlgHom (GenBoolQuotient I) (GenBoolQuotient J) :=
  liftGenBoolQuotient I ((mkGenBoolQuotient J).comp f) fun x hx ↦
    mkGenBoolQuotient_eq_bot_iff.mpr (hf x hx)

theorem mapGenBoolQuotient_def (I : _root_.Order.Ideal A) (J : _root_.Order.Ideal B)
    (f : GeneralizedBooleanAlgHom A B) (hf : ∀ x ∈ I, f x ∈ J) :
    mapGenBoolQuotient I J f hf = liftGenBoolQuotient I ((mkGenBoolQuotient J).comp f)
      (fun x hx ↦ mkGenBoolQuotient_eq_bot_iff.mpr (hf x hx)) := rfl

@[simp, grind =] lemma mapGenBoolQuotient_mk (I : _root_.Order.Ideal A) (J : _root_.Order.Ideal B)
    (f : GeneralizedBooleanAlgHom A B) (hf : ∀ x ∈ I, f x ∈ J) (x : A) :
    mapGenBoolQuotient I J f hf (mkGenBoolQuotient I x) = mkGenBoolQuotient J (f x) :=
  liftGenBoolQuotient_mk I ((mkGenBoolQuotient J).comp f)
    (fun y hy ↦ mkGenBoolQuotient_eq_bot_iff.mpr (hf y hy)) x

@[simp] lemma mapGenBoolQuotient_id (I : _root_.Order.Ideal A) :
    mapGenBoolQuotient I I (GeneralizedBooleanAlgHom.id A) (fun _ hx ↦ hx) =
      GeneralizedBooleanAlgHom.id (GenBoolQuotient I) :=
  ext_genBoolQuotient fun _ ↦ mapGenBoolQuotient_mk _ _ _ _ _

lemma mapGenBoolQuotient_comp {I : _root_.Order.Ideal A} {J : _root_.Order.Ideal B}
    {K : _root_.Order.Ideal C}
    (g : GeneralizedBooleanAlgHom B C) (hg : ∀ y ∈ J, g y ∈ K)
    (f : GeneralizedBooleanAlgHom A B) (hf : ∀ x ∈ I, f x ∈ J) :
    (mapGenBoolQuotient J K g hg).comp (mapGenBoolQuotient I J f hf) =
      mapGenBoolQuotient I K (g.comp f)
        (fun x hx ↦ (g.comp_apply f x).symm ▸ hg (f x) (hf x hx)) :=
  ext_genBoolQuotient fun x ↦ by
    rw [GeneralizedBooleanAlgHom.comp_apply, mapGenBoolQuotient_mk, mapGenBoolQuotient_mk,
      mapGenBoolQuotient_mk, GeneralizedBooleanAlgHom.comp_apply]

/-- Properness descends along `Order.Ideal.mapGenBoolQuotient`. -/
theorem mapGenBoolQuotient_isProper {I : _root_.Order.Ideal A} {J : _root_.Order.Ideal B}
    {f : GeneralizedBooleanAlgHom A B} (hf : ∀ x ∈ I, f x ∈ J) (hprop : f.IsProper) :
    (mapGenBoolQuotient I J f hf).IsProper :=
  GenBoolQuotient.ind fun b ↦ let ⟨a, hab⟩ := hprop b
    ⟨mkGenBoolQuotient I a,
      (OrderHomClass.mono (mkGenBoolQuotient J) hab).trans_eq
        (mapGenBoolQuotient_mk I J f hf a).symm⟩

end UniversalAndFunctorialDescent

end Order.Ideal

/-! ### Kernel ideals, First Isomorphism Theorem, and Ideal Correspondence -/

namespace GeneralizedBooleanAlgHom

variable {A B C : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] [GeneralizedBooleanAlgebra C]

/-- The kernel order ideal `{a : A | f a = ⊥}` of `f : GeneralizedBooleanAlgHom A B`. -/
@[expose] def kerIdeal (f : GeneralizedBooleanAlgHom A B) : _root_.Order.Ideal A where
  carrier := {a : A | f a = ⊥}
  lower' {_ _} hxy hx := le_bot_iff.mp ((OrderHomClass.mono f hxy).trans_eq hx)
  nonempty' := ⟨⊥, map_bot f⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, by change f (x ⊔ y) = ⊥; rw [map_sup, hx, hy, bot_sup_eq], le_sup_left, le_sup_right⟩

theorem kerIdeal_def (f : GeneralizedBooleanAlgHom A B) :
    (f.kerIdeal : Set A) = {a : A | f a = ⊥} := rfl

@[simp, grind =] lemma mem_kerIdeal {f : GeneralizedBooleanAlgHom A B} {a : A} :
    a ∈ f.kerIdeal ↔ f a = ⊥ := Iff.rfl

lemma le_kerIdeal_iff {f : GeneralizedBooleanAlgHom A B} {I : _root_.Order.Ideal A} :
    I ≤ f.kerIdeal ↔ ∀ a ∈ I, f a = ⊥ := Iff.rfl

@[simp, grind =] lemma kerIdeal_id : (GeneralizedBooleanAlgHom.id A).kerIdeal = ⊥ :=
  SetLike.ext fun a ↦ by
    rw [mem_kerIdeal, id_apply, ← _root_.Order.Ideal.principal_bot,
      _root_.Order.Ideal.mem_principal, le_bot_iff]

lemma kerIdeal_le_kerIdeal_comp (g : GeneralizedBooleanAlgHom B C)
    (f : GeneralizedBooleanAlgHom A B) : f.kerIdeal ≤ (g.comp f).kerIdeal :=
  fun _ ha ↦ by simp [mem_kerIdeal.mp ha]

/-- A homomorphism of generalized Boolean algebras is injective iff its kernel ideal is `⊥`. -/
theorem injective_iff_kerIdeal_eq_bot (f : GeneralizedBooleanAlgHom A B) :
    Function.Injective f ↔ f.kerIdeal = ⊥ := by
  refine ⟨fun hf ↦ SetLike.ext fun a ↦ ?_, fun hker x y hxy ↦ ?_⟩
  · rw [mem_kerIdeal, ← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal,
      le_bot_iff,
      ← map_bot f, hf.eq_iff]
  · have hmem : x ∆ y ∈ f.kerIdeal := by rw [mem_kerIdeal, f.map_symmDiff, hxy, symmDiff_self]
    rwa [hker, ← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff,
      symmDiff_eq_bot] at hmem

/-- The kernel ideal of the quotient projection `mkGenBoolQuotient I` equals `I`. -/
@[simp, grind =]
theorem kerIdeal_mkGenBoolQuotient (I : _root_.Order.Ideal A) :
    (PaperLib.Order.Ideal.mkGenBoolQuotient I).kerIdeal = I :=
  SetLike.ext fun _ ↦ PaperLib.Order.Ideal.mkGenBoolQuotient_eq_bot_iff

/-- Induced isomorphism `GenBoolQuotient I ≃ C` from a surjective homomorphism `g : A → C` whose
kernel coincides with `I`. -/
@[expose] noncomputable def quotientEquivOfSurjectiveAndKer {I : _root_.Order.Ideal A}
    (g : GeneralizedBooleanAlgHom A C) (hg : Function.Surjective g)
    (hker : ∀ a : A, g a = ⊥ ↔ a ∈ I) :
    GeneralizedBooleanAlgEquiv (PaperLib.Order.Ideal.GenBoolQuotient I) C where
  toFun := PaperLib.Order.Ideal.liftGenBoolQuotient I g fun a ha ↦ (hker a).mpr ha
  invFun c := PaperLib.Order.Ideal.mkGenBoolQuotient I (hg c).choose
  left_inv := PaperLib.Order.Ideal.GenBoolQuotient.ind fun a ↦ by
    rw [PaperLib.Order.Ideal.liftGenBoolQuotient_mk,
      PaperLib.Order.Ideal.mkGenBoolQuotient_eq_iff, ← hker,
      g.map_symmDiff, (hg (g a)).choose_spec, symmDiff_self]
  right_inv c := (PaperLib.Order.Ideal.liftGenBoolQuotient_mk I g (fun a ha ↦ (hker a).mpr ha)
    (hg c).choose).trans (hg c).choose_spec
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using PaperLib.Order.Ideal.GenBoolQuotient.ind with | h a =>
    induction q₂ using PaperLib.Order.Ideal.GenBoolQuotient.ind with | h b =>
    simp only [Equiv.coe_fn_mk, PaperLib.Order.Ideal.liftGenBoolQuotient_mk,
      PaperLib.Order.Ideal.mkGenBoolQuotient_le_iff, ← hker, g.map_sdiff, sdiff_eq_bot_iff]

/-- **First Isomorphism Theorem for generalized Boolean algebras**:
`PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal` is
canonically isomorphic to `f.rangeGenBoolSubalgebra`. -/
@[expose] noncomputable def quotientKerEquivRange (f : GeneralizedBooleanAlgHom A B) :
    GeneralizedBooleanAlgEquiv (PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal)
      f.rangeGenBoolSubalgebra :=
  quotientEquivOfSurjectiveAndKer f.rangeRestrict f.rangeRestrict_surjective
    fun _ ↦ Subtype.ext_iff

theorem quotientKerEquivRange_def (f : GeneralizedBooleanAlgHom A B) :
    (f.quotientKerEquivRange :
        PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal → f.rangeGenBoolSubalgebra) =
      PaperLib.Order.Ideal.liftGenBoolQuotient f.kerIdeal f.rangeRestrict
        fun _ ha ↦ Subtype.ext ha := rfl

@[simp, grind =] lemma quotientKerEquivRange_apply_mk (f : GeneralizedBooleanAlgHom A B) (a : A) :
    f.quotientKerEquivRange (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a) =
      f.rangeRestrict a :=
  (congrFun f.quotientKerEquivRange_def (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a)).trans
    (PaperLib.Order.Ideal.liftGenBoolQuotient_mk f.kerIdeal f.rangeRestrict
      (fun _ hb ↦ Subtype.ext hb) a)

@[simp, grind =] lemma quotientKerEquivRange_symm_apply (f : GeneralizedBooleanAlgHom A B) (a : A)
    (ha : f a ∈ f.rangeGenBoolSubalgebra) :
    f.quotientKerEquivRange.symm ⟨f a, ha⟩ = PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a :=
  f.quotientKerEquivRange.toRelIso.symm_apply_eq.mpr (f.quotientKerEquivRange_apply_mk a).symm

/-- **Surjective First Isomorphism Theorem for generalized Boolean algebras**: a surjective
homomorphism `f : GeneralizedBooleanAlgHom A B` induces
`PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal ≃ B`.

Unlike `HeytingHom.quotientKerEquivOfSurjective` (which quotients a `HeytingAlgebra` by the
order filter `{a | f a = ⊤}` via implication congruence), this isomorphism applies to non-unital
generalized Boolean algebras and non-top-preserving homomorphisms by quotienting modulo the order
ideal `f.kerIdeal = {a | f a = ⊥}`; in the unital surjective setting (`[BooleanAlgebra A]`,
`[BooleanAlgebra B]`), `quotientKerEquivOfSurjective_eq_heyting` relates the two directly. -/
@[expose] noncomputable def quotientKerEquivOfSurjective (f : GeneralizedBooleanAlgHom A B)
    (hf : Function.Surjective f) :
    GeneralizedBooleanAlgEquiv (PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal) B :=
  quotientEquivOfSurjectiveAndKer f hf fun _ ↦ Iff.rfl

theorem quotientKerEquivOfSurjective_def (f : GeneralizedBooleanAlgHom A B)
    (hf : Function.Surjective f) :
    (f.quotientKerEquivOfSurjective hf : (PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal) → B) =
      PaperLib.Order.Ideal.liftGenBoolQuotient f.kerIdeal f fun _ ha ↦ ha := rfl

@[simp, grind =]
lemma quotientKerEquivOfSurjective_apply_mk (f : GeneralizedBooleanAlgHom A B)
    (hf : Function.Surjective f) (a : A) :
    f.quotientKerEquivOfSurjective hf (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a) = f a :=
  (congrFun (f.quotientKerEquivOfSurjective_def hf)
      (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a)).trans
    (PaperLib.Order.Ideal.liftGenBoolQuotient_mk f.kerIdeal f (fun _ hb ↦ hb) a)

@[simp, grind =]
lemma quotientKerEquivOfSurjective_symm_apply (f : GeneralizedBooleanAlgHom A B)
    (hf : Function.Surjective f) (a : A) :
    (f.quotientKerEquivOfSurjective hf).symm (f a) =
      PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a :=
  (f.quotientKerEquivOfSurjective hf).toRelIso.symm_apply_eq.mpr
    (f.quotientKerEquivOfSurjective_apply_mk hf a).symm

section UnitalHeytingBridge

/-- In the unital case `[BooleanAlgebra A] [BooleanAlgebra B]`, every surjective generalized
Boolean algebra homomorphism `f : GeneralizedBooleanAlgHom A B` preserves `⊤` and Heyting
implication `⇨`, yielding a `HeytingHom A B`. -/
@[expose] def toHeytingHomOfSurjective {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) : HeytingHom A B where
  toFun := f
  map_sup' := map_sup f
  map_inf' := map_inf f
  map_bot' := map_bot f
  map_himp' a b := by
    have htop : f ⊤ = ⊤ := by
      obtain ⟨c, hc⟩ := hf ⊤
      exact top_unique (hc ▸ OrderHomClass.mono f le_top)
    rw [himp_eq, himp_eq, map_sup, ← top_sdiff, f.map_sdiff, htop, top_sdiff]

@[simp, grind =]
lemma toHeytingHomOfSurjective_apply {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) (a : A) :
    f.toHeytingHomOfSurjective hf a = f a := rfl

/-- The induced Heyting homomorphism `f.toHeytingHomOfSurjective hf` is surjective. -/
lemma toHeytingHomOfSurjective_surjective {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) :
    Function.Surjective (f.toHeytingHomOfSurjective hf) := hf

/-- In the unital case `[BooleanAlgebra A] [BooleanAlgebra B]`, for a surjective
`f : GeneralizedBooleanAlgHom A B`, the ideal quotient
`PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal` is canonically
order-isomorphic to `(f.toHeytingHomOfSurjective hf).ker.HeytingQuotient` from
`PaperLib.Order.Heyting.Subdirect`. -/
@[expose] noncomputable def kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient
    {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) :
    PaperLib.Order.Ideal.GenBoolQuotient f.kerIdeal ≃o
      (f.toHeytingHomOfSurjective hf).ker.HeytingQuotient :=
  f.quotientKerEquivOfSurjective hf |>.toRelIso.trans
    ((f.toHeytingHomOfSurjective hf).quotientKerEquivOfSurjective
      (f.toHeytingHomOfSurjective_surjective hf)).symm

@[simp, grind =]
lemma kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient_apply_mk
    {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) (a : A) :
    f.kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient hf
        (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a) =
      (f.toHeytingHomOfSurjective hf).ker.heytingMk a := by
  change ((f.toHeytingHomOfSurjective hf).quotientKerEquivOfSurjective
      (f.toHeytingHomOfSurjective_surjective hf)).symm
      (f.quotientKerEquivOfSurjective hf (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a)) =
    (f.toHeytingHomOfSurjective hf).ker.heytingMk a
  rw [f.quotientKerEquivOfSurjective_apply_mk hf a, ← f.toHeytingHomOfSurjective_apply hf a,
    HeytingHom.quotientKerEquivOfSurjective_symm_apply]

/-- Factorization of `GeneralizedBooleanAlgHom.quotientKerEquivOfSurjective` through
`HeytingHom.quotientKerEquivOfSurjective` (`PaperLib.Order.Heyting.Subdirect`) in the unital
case `[BooleanAlgebra A] [BooleanAlgebra B]`. -/
theorem quotientKerEquivOfSurjective_eq_heyting
    {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : GeneralizedBooleanAlgHom A B) (hf : Function.Surjective f) :
    (f.quotientKerEquivOfSurjective hf).toRelIso =
      (f.kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient hf).trans
        ((f.toHeytingHomOfSurjective hf).quotientKerEquivOfSurjective
          (f.toHeytingHomOfSurjective_surjective hf)) := by
  ext q
  induction q using PaperLib.Order.Ideal.GenBoolQuotient.ind with
  | h a =>
    change f.quotientKerEquivOfSurjective hf (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a) =
      (f.toHeytingHomOfSurjective hf).quotientKerEquivOfSurjective
        (f.toHeytingHomOfSurjective_surjective hf)
        (f.kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient hf
          (PaperLib.Order.Ideal.mkGenBoolQuotient f.kerIdeal a))
    rw [f.quotientKerEquivOfSurjective_apply_mk hf a,
      f.kerIdealGenBoolQuotientOrderIsoHeytingKerQuotient_apply_mk hf a,
      HeytingHom.quotientKerEquivOfSurjective_mk]
    rfl

end UnitalHeytingBridge

end GeneralizedBooleanAlgHom

namespace Order.Ideal

variable {A B : Type*} [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]

/-- Pullback of an order ideal `K : Order.Ideal B` along `f : GeneralizedBooleanAlgHom A B`. -/
@[expose] def comapGenBoolHom (f : GeneralizedBooleanAlgHom A B)
    (K : _root_.Order.Ideal B) : _root_.Order.Ideal A where
  carrier := f ⁻¹' K
  lower' {_ _} hxy hx := K.lower (OrderHomClass.mono f hxy) hx
  nonempty' := ⟨⊥, by rw [Set.mem_preimage, map_bot]; exact K.bot_mem⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, by rw [Set.mem_preimage, map_sup]; exact K.sup_mem hx hy, le_sup_left, le_sup_right⟩

theorem comapGenBoolHom_def (f : GeneralizedBooleanAlgHom A B) (K : _root_.Order.Ideal B) :
    (comapGenBoolHom f K : Set A) = f ⁻¹' K := rfl

@[simp, grind =]
lemma mem_comapGenBoolHom {f : GeneralizedBooleanAlgHom A B} {K : _root_.Order.Ideal B} {a : A} :
    a ∈ comapGenBoolHom f K ↔ f a ∈ K := Iff.rfl

lemma comapGenBoolHom_mono (f : GeneralizedBooleanAlgHom A B) :
    Monotone (comapGenBoolHom f) := fun _ _ h _ ha ↦ h ha

lemma kerIdeal_le_comapGenBoolHom (f : GeneralizedBooleanAlgHom A B) (K : _root_.Order.Ideal B) :
    f.kerIdeal ≤ comapGenBoolHom f K := fun _ ha ↦ by
  rw [mem_comapGenBoolHom, GeneralizedBooleanAlgHom.mem_kerIdeal.mp ha]; exact K.bot_mem

/-- **Lattice Correspondence Theorem for generalized Boolean quotients**: pullback and pushforward
along `mkGenBoolQuotient I` define an order isomorphism
`Order.Ideal GenBoolQuotient I ≃o Set.Ici I`. -/
@[expose] def genBoolQuotientIdealOrderIso (I : _root_.Order.Ideal B) :
    _root_.Order.Ideal (GenBoolQuotient I) ≃o Set.Ici I where
  toFun K := ⟨comapGenBoolHom (mkGenBoolQuotient I) K,
    (GeneralizedBooleanAlgHom.kerIdeal_mkGenBoolQuotient I).symm.trans_le
      (kerIdeal_le_comapGenBoolHom (mkGenBoolQuotient I) K)⟩
  invFun J :=
    { carrier := {q : GenBoolQuotient I |
        Quotient.lift (· ∈ J.1)
          (fun _ _ hab ↦ propext
            (genBool_mem_iff_of_symmDiff_mem J.2 (genBoolSymmDiffSetoid_rel_iff.mp hab))) q}
      lower' := fun {q₁ q₂} ↦ GenBoolQuotient.ind (fun _ ↦ GenBoolQuotient.ind (fun _ hyx hx ↦
        J.1.lower le_sup_sdiff (J.1.sup_mem hx (J.2 (mkGenBoolQuotient_le_iff.mp hyx)))) q₁) q₂
      nonempty' := ⟨mkGenBoolQuotient I ⊥, J.1.bot_mem⟩
      directed' := fun q₁ hq₁ q₂ ↦ GenBoolQuotient.ind (fun x hx ↦
        GenBoolQuotient.ind (fun y hy ↦
          ⟨mkGenBoolQuotient I (x ⊔ y), J.1.sup_mem hx hy,
            OrderHomClass.mono (mkGenBoolQuotient I) le_sup_left,
            OrderHomClass.mono (mkGenBoolQuotient I) le_sup_right⟩) q₂) q₁ hq₁ }
  left_inv _ := SetLike.ext (GenBoolQuotient.ind fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (SetLike.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h ↦ GenBoolQuotient.ind (fun _ hx ↦ h hx), fun h _ hx ↦ h hx⟩

@[simp, grind =] lemma coe_genBoolQuotientIdealOrderIso_apply (I : _root_.Order.Ideal B)
    (K : _root_.Order.Ideal (GenBoolQuotient I)) :
    (genBoolQuotientIdealOrderIso I K : _root_.Order.Ideal B) =
      comapGenBoolHom (mkGenBoolQuotient I) K := rfl

@[simp, grind =] lemma mem_genBoolQuotientIdealOrderIso_symm_apply_mk (I : _root_.Order.Ideal B)
    (J : Set.Ici I) (x : B) :
    mkGenBoolQuotient I x ∈ (genBoolQuotientIdealOrderIso I).symm J ↔ x ∈ J.1 := Iff.rfl

lemma coe_genBoolQuotientIdealOrderIso_symm_apply (I : _root_.Order.Ideal B) (J : Set.Ici I) :
    (((genBoolQuotientIdealOrderIso I).symm J : _root_.Order.Ideal (GenBoolQuotient I)) :
        Set (GenBoolQuotient I)) = mkGenBoolQuotient I '' (J.1 : Set B) := by
  ext q; induction q using GenBoolQuotient.ind with | h x =>
  simp only [SetLike.mem_coe, mem_genBoolQuotientIdealOrderIso_symm_apply_mk, Set.mem_image,
    mkGenBoolQuotient_eq_iff]
  exact ⟨fun hx ↦ ⟨x, hx, by simp⟩,
    fun ⟨j, hj, hjx⟩ ↦ (genBool_mem_iff_of_symmDiff_mem J.2 hjx).mp hj⟩

/-- `GenBoolQuotient I` is nontrivial if and only if `I` is a proper order ideal. -/
theorem nontrivial_genBoolQuotient_iff_isProper {I : _root_.Order.Ideal B} :
    Nontrivial (GenBoolQuotient I) ↔ I.IsProper := by
  refine ⟨fun hnt ↦ ?_, fun hprop ↦ ?_⟩
  · obtain ⟨q, hq⟩ := exists_ne (⊥ : GenBoolQuotient I)
    induction q using GenBoolQuotient.ind with | h x =>
    exact _root_.Order.Ideal.isProper_of_notMem (mt mkGenBoolQuotient_eq_bot_iff.mpr hq)
  · obtain ⟨x, hx⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hprop.ne_univ)
    exact ⟨⟨mkGenBoolQuotient I x, ⊥, mt mkGenBoolQuotient_eq_bot_iff.mp hx⟩⟩

/-- Whenever `I : Order.Ideal B` is proper, `GenBoolQuotient I` is nontrivial. -/
instance instNontrivialGenBoolQuotient (I : _root_.Order.Ideal B) [hI : I.IsProper] :
    Nontrivial (GenBoolQuotient I) := nontrivial_genBoolQuotient_iff_isProper.mpr hI

/-- Positive witness on `Bool × Bool`: the quotient by `Order.Ideal.principal (true, false)` is
nontrivial. -/
theorem nontrivial_genBoolQuotient_principal_true_false :
    Nontrivial (GenBoolQuotient (_root_.Order.Ideal.principal ((true, false) : Bool × Bool))) :=
  nontrivial_genBoolQuotient_iff_isProper.mpr
    _root_.Order.Ideal.isPrime_principal_true_false.toIsProper

/-- Non-tautology witness on `Bool × Bool`: the quotient by `⊤` is not nontrivial. -/
theorem not_nontrivial_genBoolQuotient_top_boolProd :
    ¬ Nontrivial (GenBoolQuotient (⊤ : _root_.Order.Ideal (Bool × Bool))) := by
  rw [nontrivial_genBoolQuotient_iff_isProper, _root_.Order.Ideal.isProper_iff_ne_top]
  exact not_not.mpr rfl

end Order.Ideal

end PaperLib
