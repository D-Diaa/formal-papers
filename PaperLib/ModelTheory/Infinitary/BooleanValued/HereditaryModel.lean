/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Semantics
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Regular-Open Dense Embeddings and Hereditarily Bounded Boolean-Valued Set Models

This module establishes general set-theoretic and order-theoretic prerequisites for forcing and
Boolean-valued model theory of infinitary logics under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Regular open completion from a dense map (`PaperLib.Forcing.regularOpenOrderIsoOfDenseMap`)**:
   any forcing preorder `P` admitting a monotone map `π : P → B` into a complete Boolean algebra
   `B` with nonzero values, compatibility preservation and reflection
   (`Compat p q ↔ π p ⊓ π q ≠ ⊥`), and dense image in `B⁺` satisfies `RegularOpenAlgebra P ≃o B`.
2. **Hereditarily `< μ`-indexed Boolean names (`PaperLib.Forcing.BVSet.IsHereditarilyLt`)**:
   inductive hereditary cardinality bound `#α < μ` on `BVSet B`, together with preservation under
   check names `check o.toPSet` of von Neumann ordinals (`o.card < μ` and `o < μ.ord`).
3. **Membership signature, restricted Boolean-valued model, and canonical generic filter name
   (`PaperLib.InfinitaryLogic.memSig`, `PaperLib.InfinitaryLogic.bvSetRestrictedModel`,
   `PaperLib.InfinitaryLogic.dotGenericFilter`)**: the binary relational $\omega$-signature
   $\{\in\}$ (`memSig.IsOmegaSig`), the `memSig`-valued `BVStructure` on `hereditaryNames B κ`
   ($V^{\mathsf{B}} \cap H_{\kappa^+}$), and the canonical generic filter name
   `dotGenericFilter : hereditaryNames B κ` built from an ordinal bijection
   `B ≃ (#B).ord.ToType` satisfying `bvMem (checkName b) dotGenericFilter.1 = b` for all `b : B`.

## Main definitions

- `PaperLib.Forcing.regularOpenOrderIsoOfDenseMap`
- `PaperLib.Forcing.BVSet.IsHereditarilyLt`
- `PaperLib.InfinitaryLogic.memSig`, `PaperLib.InfinitaryLogic.memSentence`
- `PaperLib.InfinitaryLogic.hereditaryNames`, `PaperLib.InfinitaryLogic.bvSetRestrictedModel`
- `PaperLib.InfinitaryLogic.ordEquiv`, `PaperLib.InfinitaryLogic.ordOfElem`,
  `PaperLib.InfinitaryLogic.checkName`, `PaperLib.InfinitaryLogic.checkHereditaryName`,
  `PaperLib.InfinitaryLogic.dotGenericFilter`

## Main results

- `PaperLib.Forcing.regularOpenOrderIsoOfDenseMap_toRegularOpen`
- `PaperLib.Forcing.BVSet.isHereditarilyLt_check_toPSet`,
  `PaperLib.Forcing.BVSet.isHereditarilyLt_check_toPSet_of_lt_ord`
- `PaperLib.InfinitaryLogic.isOmegaSig_memSig`, `PaperLib.InfinitaryLogic.evalSentence_memSentence`
- `PaperLib.InfinitaryLogic.bvEq_checkName_of_ne`,
  `PaperLib.InfinitaryLogic.isHereditarilyLt_checkName`,
  `PaperLib.InfinitaryLogic.bvMem_checkName_dotGenericFilter`,
  `PaperLib.InfinitaryLogic.evalSentence_memSentence_checkHereditaryName_dotGenericFilter`
- `PaperLib.InfinitaryLogic.exists_intermediate_memSentence_setBool`

## References

- Thomas Jech, *Set Theory*, 3rd Millennium ed., Springer Monographs in Mathematics, Springer, 2003,
  Ch. 14, `doi:10.1007/3-540-44761-x`, `ISBN 978-3-540-44085-7`.
- John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, 3rd ed., Oxford Logic
  Guides 47, Oxford University Press, 2005, `doi:10.1093/acprof:oso/9780198568520.001.0001`.
- Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland, 1980, `doi:10.1016/s0049-237x(08)x7037-5`.
- Roman Sikorski, *Boolean Algebras*, 3rd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete 25,
  Springer-Verlag, 1969, `doi:10.1007/978-3-642-85820-8`.

## Tags

forcing, regular open algebra, Boolean completion, Boolean-valued models, infinitary logic
-/

public section

universe u v

open scoped Cardinal

namespace PaperLib

namespace Forcing

open _root_.Forcing

/-! ### Regular open Boolean completion from a dense compatibility-preserving map -/

section DenseMapEquiv

private lemma inf_compl_ne_bot_of_not_le {B : Type*} [BooleanAlgebra B] {a b : B}
    (hnot : ¬ a ≤ b) : a ⊓ bᶜ ≠ ⊥ :=
  fun hbot ↦ hnot (disjoint_compl_right_iff.mp (disjoint_iff.mpr hbot))

private lemma mem_of_le_biSup {P B : Type*} [Preorder P] [CompleteBooleanAlgebra B]
    (π : P → B) (hpos : ∀ p : P, π p ≠ ⊥) (hmono : Monotone π)
    (hcompat : ∀ p q : P, Compat p q ↔ π p ⊓ π q ≠ ⊥)
    (u : RegularOpenAlgebra P) {p : P}
    (hle : π p ≤ ⨆ q ∈ ((u : LowerSet P) : Set P), π q) :
    p ∈ (u : LowerSet P) := by
  refine LowerSet.isRegular_iff.mp u.prop p (isDenseBelow_iff.mpr fun q hqp ↦ ?_)
  have hq_le : π q ≤ ⨆ r ∈ ((u : LowerSet P) : Set P), π r := (hmono hqp).trans hle
  have hnot_all : ¬ ∀ r ∈ ((u : LowerSet P) : Set P), π q ⊓ π r = ⊥ := by
    intro hall
    have hdisj : π q ⊓ (⨆ r ∈ ((u : LowerSet P) : Set P), π r) = ⊥ := by
      rw [inf_iSup₂_eq]
      exact iSup₂_eq_bot.mpr hall
    rw [inf_eq_left.mpr hq_le] at hdisj
    exact hpos q hdisj
  push Not at hnot_all
  obtain ⟨r₀, hr₀u, hqr₀⟩ := hnot_all
  obtain ⟨r, hrq, hrr₀⟩ := compat_iff.mp ((hcompat q r₀).mpr hqr₀)
  exact ⟨r, hrq, (u : LowerSet P).lower' hrr₀ hr₀u⟩

/-- Any forcing preorder `P` admitting a monotone map `π : P → B` into a complete Boolean algebra
`B` with nonzero values, compatibility preservation and reflection, and dense image in `B⁺` has
regular open completion `RegularOpenAlgebra P` order-isomorphic to `B`. -/
@[expose] noncomputable def regularOpenOrderIsoOfDenseMap {P : Type*} [Preorder P]
    {B : Type*} [CompleteBooleanAlgebra B] (π : P → B)
    (hpos : ∀ p : P, π p ≠ ⊥) (hmono : Monotone π)
    (hcompat : ∀ p q : P, Compat p q ↔ π p ⊓ π q ≠ ⊥)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ p : P, π p ≤ b) :
    RegularOpenAlgebra P ≃o B where
  toFun u := ⨆ p ∈ ((u : LowerSet P) : Set P), π p
  invFun b := ⟨⟨{p : P | π p ≤ b}, fun _ _ hqp hp ↦ (hmono hqp).trans hp⟩, by
    rw [LowerSet.isRegular_iff]
    intro p hdb
    change π p ≤ b
    by_contra hnot
    obtain ⟨q, hqc⟩ := hdense (π p ⊓ bᶜ) (inf_compl_ne_bot_of_not_le hnot)
    have hqp_ne : π q ⊓ π p ≠ ⊥ := by
      rw [inf_eq_left.mpr (hqc.trans inf_le_left)]
      exact hpos q
    obtain ⟨w, hwq, hwp⟩ := compat_iff.mp ((hcompat q p).mpr hqp_ne)
    obtain ⟨r, hrw, hr_mem⟩ := isDenseBelow_iff.mp hdb w hwp
    have hrb : π r ≤ b := hr_mem
    have hrc : π r ≤ bᶜ := (hmono (hrw.trans hwq)).trans (hqc.trans inf_le_right)
    exact hpos r (le_bot_iff.mp ((le_inf hrb hrc).trans inf_compl_eq_bot.le))⟩
  left_inv u := by
    apply Heyting.Regular.coe_injective
    apply SetLike.coe_injective
    ext p
    change (π p ≤ ⨆ q ∈ ((u : LowerSet P) : Set P), π q) ↔ p ∈ (u : LowerSet P)
    exact ⟨mem_of_le_biSup π hpos hmono hcompat u, fun hp ↦ le_biSup π hp⟩
  right_inv b := by
    refine le_antisymm (iSup₂_le fun p (hp : π p ≤ b) ↦ hp) ?_
    by_contra hnot
    set s : B := ⨆ p ∈ {p : P | π p ≤ b}, π p
    obtain ⟨q, hqc⟩ := hdense (b ⊓ sᶜ) (inf_compl_ne_bot_of_not_le hnot)
    have hqs : π q ≤ s := le_biSup π (hqc.trans inf_le_left)
    exact hpos q (le_bot_iff.mp ((le_inf hqs (hqc.trans inf_le_right)).trans inf_compl_eq_bot.le))
  map_rel_iff' {u₁ u₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ iSup₂_le fun p hp ↦
      le_biSup π ((Heyting.Regular.coe_le_coe.mpr hle) hp)⟩
    exact Heyting.Regular.coe_le_coe.mp fun p hp₁ ↦
      mem_of_le_biSup π hpos hmono hcompat u₂ ((le_biSup π hp₁).trans hle)

/-- Evaluation of `regularOpenOrderIsoOfDenseMap` as the supremum of `π p` over `p ∈ u`. -/
@[simp, grind =]
theorem regularOpenOrderIsoOfDenseMap_apply {P B : Type*} [Preorder P] [CompleteBooleanAlgebra B]
    (π : P → B) (hpos : ∀ p : P, π p ≠ ⊥) (hmono : Monotone π)
    (hcompat : ∀ p q : P, Compat p q ↔ π p ⊓ π q ≠ ⊥)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ p : P, π p ≤ b) (u : RegularOpenAlgebra P) :
    regularOpenOrderIsoOfDenseMap π hpos hmono hcompat hdense u =
      ⨆ p ∈ ((u : LowerSet P) : Set P), π p :=
  rfl

/-- Membership characterization of the inverse `(regularOpenOrderIsoOfDenseMap ...).symm b`. -/
@[simp, grind =]
theorem mem_regularOpenOrderIsoOfDenseMap_symm_iff {P B : Type*} [Preorder P]
    [CompleteBooleanAlgebra B] (π : P → B) (hpos : ∀ p : P, π p ≠ ⊥) (hmono : Monotone π)
    (hcompat : ∀ p q : P, Compat p q ↔ π p ⊓ π q ≠ ⊥)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ p : P, π p ≤ b) (b : B) (p : P) :
    p ∈ (((regularOpenOrderIsoOfDenseMap π hpos hmono hcompat hdense).symm b :
        RegularOpenAlgebra P) : LowerSet P) ↔ π p ≤ b :=
  Iff.rfl

/-- `regularOpenOrderIsoOfDenseMap` agrees with `π` on principal regular open neighborhoods
`toRegularOpen p`. -/
theorem regularOpenOrderIsoOfDenseMap_toRegularOpen {P B : Type*} [Preorder P]
    [CompleteBooleanAlgebra B] (π : P → B) (hpos : ∀ p : P, π p ≠ ⊥) (hmono : Monotone π)
    (hcompat : ∀ p q : P, Compat p q ↔ π p ⊓ π q ≠ ⊥)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ p : P, π p ≤ b) (p : P) :
    regularOpenOrderIsoOfDenseMap π hpos hmono hcompat hdense (toRegularOpen p) = π p := by
  rw [regularOpenOrderIsoOfDenseMap_apply]
  refine le_antisymm (iSup₂_le fun q hq ↦ ?_) (le_biSup π (self_mem_toRegularOpen p))
  rw [SetLike.mem_coe, mem_toRegularOpen_iff] at hq
  by_contra hnot
  obtain ⟨s, hsc⟩ := hdense (π q ⊓ (π p)ᶜ) (inf_compl_ne_bot_of_not_le hnot)
  have hsq_ne : π s ⊓ π q ≠ ⊥ := by
    rw [inf_eq_left.mpr (hsc.trans inf_le_left)]
    exact hpos s
  obtain ⟨r, hrs, hrq⟩ := compat_iff.mp ((hcompat s q).mpr hsq_ne)
  have hrp_ne : π r ⊓ π p ≠ ⊥ := (hcompat r p).mp (hq r hrq)
  have hr_le : π r ≤ (π p)ᶜ := (hmono hrs).trans (hsc.trans inf_le_right)
  exact hrp_ne (le_bot_iff.mp ((inf_le_inf_right (π p) hr_le).trans_eq compl_inf_eq_bot))

end DenseMapEquiv

/-! ### Hereditarily `< μ`-indexed Boolean-valued names -/

namespace BVSet

open _root_.Forcing.BVSet

/-- A Boolean-valued set name `x : BVSet B` is hereditarily `< μ`-indexed if `#x.dom < μ` and
every immediate constituent `x.elem i` is hereditarily `< μ`-indexed. -/
inductive IsHereditarilyLt {B : Type v} (μ : Cardinal.{u}) : BVSet.{u, v} B → Prop
  | mk {α : Type u} (hα : #α < μ) (f : α → BVSet.{u, v} B) (w : α → B) :
      (∀ i, IsHereditarilyLt μ (f i)) → IsHereditarilyLt μ (mk α f w)

/-- Constructor characterization of `IsHereditarilyLt` on `BVSet.mk α f w`. -/
@[grind =]
theorem isHereditarilyLt_mk_iff {B : Type v} {μ : Cardinal.{u}} {α : Type u}
    {f : α → BVSet.{u, v} B} {w : α → B} :
    IsHereditarilyLt μ (mk α f w) ↔ #α < μ ∧ ∀ i, IsHereditarilyLt μ (f i) := by
  refine ⟨?_, fun ⟨hα, hf⟩ ↦ .mk hα f w hf⟩
  rintro ⟨hα, _, _, hf⟩
  exact ⟨hα, hf⟩

/-- Field-level characterization of `IsHereditarilyLt μ x` in terms of `x.dom` and `x.elem`. -/
theorem isHereditarilyLt_iff {B : Type v} {μ : Cardinal.{u}} {x : BVSet.{u, v} B} :
    IsHereditarilyLt μ x ↔ #x.dom < μ ∧ ∀ i : x.dom, IsHereditarilyLt μ (x.elem i) := by
  cases x
  exact isHereditarilyLt_mk_iff

/-- A hereditarily `< μ`-indexed name has top-level index domain of cardinality `< μ`. -/
theorem IsHereditarilyLt.dom_lt {B : Type v} {μ : Cardinal.{u}} {x : BVSet.{u, v} B}
    (hx : IsHereditarilyLt μ x) : #x.dom < μ :=
  (isHereditarilyLt_iff.mp hx).1

/-- Every immediate constituent of a hereditarily `< μ`-indexed name is hereditarily
`< μ`-indexed. -/
theorem IsHereditarilyLt.elem {B : Type v} {μ : Cardinal.{u}} {x : BVSet.{u, v} B}
    (hx : IsHereditarilyLt μ x) (i : x.dom) : IsHereditarilyLt μ (x.elem i) :=
  (isHereditarilyLt_iff.mp hx).2 i

/-- Monotonicity of `IsHereditarilyLt` in the cardinal bound `μ`. -/
theorem IsHereditarilyLt.mono {B : Type v} {μ ν : Cardinal.{u}} {x : BVSet.{u, v} B}
    (hx : IsHereditarilyLt μ x) (hμν : μ ≤ ν) : IsHereditarilyLt ν x := by
  induction hx with
  | mk hα f w _ ih => exact .mk (hα.trans_le hμν) f w ih

/-- The Boolean empty set `empty` is hereditarily `< μ`-indexed if and only if `0 < μ`. -/
@[simp]
theorem isHereditarilyLt_empty_iff {B : Type v} {μ : Cardinal.{u}} :
    IsHereditarilyLt μ (empty : BVSet.{u, v} B) ↔ 0 < μ := by
  rw [empty_def, isHereditarilyLt_mk_iff, Cardinal.mk_eq_zero_iff.mpr inferInstance]
  exact ⟨fun h ↦ h.1, fun hμ ↦ ⟨hμ, fun i ↦ i.elim⟩⟩

/-- When `0 < μ`, the Boolean empty set `empty` is hereditarily `< μ`-indexed. -/
theorem isHereditarilyLt_empty {B : Type v} {μ : Cardinal.{u}} (hμ : 0 < μ) :
    IsHereditarilyLt μ (empty : BVSet.{u, v} B) :=
  isHereditarilyLt_empty_iff.mpr hμ

/-- Check names of von Neumann ordinals `o.toPSet` are hereditarily `< μ`-indexed whenever
`o.card < μ` (since every `a < o` satisfies `a.card ≤ o.card < μ`). -/
theorem isHereditarilyLt_check_toPSet {B : Type v} [Top B] {μ : Cardinal.{u}}
    {o : Ordinal.{u}} (ho : o.card < μ) :
    IsHereditarilyLt μ (check (B := B) o.toPSet) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rw [Ordinal.toPSet, check_mk, isHereditarilyLt_mk_iff]
    refine ⟨(Cardinal.mk_toType o).symm ▸ ho, fun a ↦ ?_⟩
    exact ih a.toOrd.1 a.toOrd.prop ((Ordinal.card_le_card a.toOrd.prop.le).trans_lt ho)

/-- Check names of von Neumann ordinals `o.toPSet` with `o < μ.ord` are hereditarily
`< μ`-indexed. -/
theorem isHereditarilyLt_check_toPSet_of_lt_ord {B : Type v} [Top B] {μ : Cardinal.{u}}
    {o : Ordinal.{u}} (ho : o < μ.ord) :
    IsHereditarilyLt μ (check (B := B) o.toPSet) :=
  isHereditarilyLt_check_toPSet (Cardinal.lt_ord.mp ho)

end BVSet

end Forcing

namespace InfinitaryLogic

open _root_.Forcing _root_.InfinitaryLogic

/-! ### The membership signature $\{\in\}$ -/

/-- The membership relational $\omega$-signature $\{\in\}$ having a single binary relation symbol
`PUnit.unit` (arity `ULift (Fin 2)`) and no constant symbols (`PEmpty`). -/
@[expose] def memSig : RelSignature.{u} where
  Rel := PUnit
  arity _ := ULift.{u} (Fin 2)
  Const := PEmpty

/-- Definitional unfolding of `memSig`. -/
theorem memSig_def :
    memSig.{u} = ⟨PUnit, fun _ ↦ ULift.{u} (Fin 2), PEmpty⟩ :=
  rfl

/-- The relation symbol type of `memSig` is `PUnit`. -/
@[simp, grind =]
theorem memSig_rel : memSig.{u}.Rel = PUnit := rfl

/-- Every relation symbol of `memSig` has arity `ULift (Fin 2)`. -/
@[simp, grind =]
theorem memSig_arity (R : memSig.{u}.Rel) : memSig.{u}.arity R = ULift.{u} (Fin 2) := rfl

/-- The constant symbol type of `memSig` is `PEmpty`. -/
@[simp, grind =]
theorem memSig_const : memSig.{u}.Const = PEmpty := rfl

/-- The membership signature `memSig` is a relational $\omega$-signature. -/
theorem isOmegaSig_memSig : memSig.{u}.IsOmegaSig :=
  fun _ ↦ Equiv.ulift.finite_iff.mpr inferInstance

/-- The atomic membership sentence `c₁ ∈ c₂` over `memSig.withConstants C`. -/
@[expose] def memSentence {C : Type u} (c₁ c₂ : C) : InfSentence (memSig.{u}.withConstants C) :=
  InfFormula.rel (PUnit.unit : (memSig.{u}.withConstants C).Rel) fun i ↦
    if i.down = 0 then .const (Sum.inr c₁) else .const (Sum.inr c₂)

/-- Definitional unfolding of `memSentence`. -/
theorem memSentence_def {C : Type u} (c₁ c₂ : C) :
    memSentence c₁ c₂ =
      InfFormula.rel (PUnit.unit : (memSig.{u}.withConstants C).Rel)
        (fun i : ULift.{u} (Fin 2) ↦
          if i.down = 0 then .const (Sum.inr c₁) else .const (Sum.inr c₂)) :=
  rfl

/-- Every atomic membership sentence `memSentence c₁ c₂` belongs to `L_{κ, λ}`. -/
@[simp]
theorem isInL_memSentence {κ lam : Cardinal.{u}} {C : Type u} (c₁ c₂ : C) :
    (memSentence c₁ c₂).IsInL κ lam :=
  trivial

/-! ### Hereditarily bounded $B$-names, restricted model, and canonical generic filter name -/

/-- The type $V^{\mathsf{B}} \cap H_{\kappa^+}$ of $B$-names hereditarily indexed by sets of
cardinality `< Order.succ κ`. -/
abbrev hereditaryNames (B : Type u) (κ : Cardinal.{u}) : Type (u + 1) :=
  {x : BVSet.{u, u} B // Forcing.BVSet.IsHereditarilyLt (Order.succ κ) x}

/-- The Boolean-valued `memSig`-structure on `hereditaryNames B κ` interpreting equality as
`BVSet.bvEq` and membership as `BVSet.bvMem`. -/
@[expose] noncomputable def bvSetRestrictedModel (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) : BVStructure memSig.{u + 1} B (hereditaryNames B κ) where
  nonempty := ⟨⟨BVSet.empty,
    Forcing.BVSet.isHereditarilyLt_empty (lt_of_le_of_lt zero_le (Order.lt_succ κ))⟩⟩
  eqVal x y := BVSet.bvEq x.1 y.1
  eqVal_refl x := BVSet.bvEq_refl x.1
  eqVal_symm x y := BVSet.bvEq_symm x.1 y.1
  eqVal_trans x y z := BVSet.bvEq_trans x.1 y.1 z.1
  relVal _ xs := BVSet.bvMem (xs (ULift.up 0)).1 (xs (ULift.up 1)).1
  relVal_congr _ x y := by
    let d : B := ⨅ i : memSig.{u + 1}.arity PUnit.unit, BVSet.bvEq (x i).1 (y i).1
    have h0 : d ≤ BVSet.bvEq (x (ULift.up 0)).1 (y (ULift.up 0)).1 :=
      iInf_le _ (ULift.up 0)
    have h1 : d ≤ BVSet.bvEq (x (ULift.up 1)).1 (y (ULift.up 1)).1 :=
      iInf_le _ (ULift.up 1)
    have hleft : d ⊓ BVSet.bvMem (x (ULift.up 0)).1 (x (ULift.up 1)).1 ≤
        BVSet.bvMem (y (ULift.up 0)).1 (x (ULift.up 1)).1 :=
      (inf_le_inf_right _ h0).trans (BVSet.bvMem_congr_left _ _ _)
    have hstep : d ⊓ BVSet.bvMem (x (ULift.up 0)).1 (x (ULift.up 1)).1 ≤
        BVSet.bvEq (x (ULift.up 1)).1 (y (ULift.up 1)).1 ⊓
          BVSet.bvMem (y (ULift.up 0)).1 (x (ULift.up 1)).1 :=
      le_inf (inf_le_left.trans h1) hleft
    exact hstep.trans (BVSet.bvMem_congr_right _ _ _)
  constVal := PEmpty.elim

/-- Equality valuation in `bvSetRestrictedModel B κ` agrees with `BVSet.bvEq`. -/
@[simp, grind =]
theorem bvSetRestrictedModel_eqVal (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (x y : hereditaryNames B κ) :
    (bvSetRestrictedModel B κ).eqVal x y = BVSet.bvEq x.1 y.1 :=
  rfl

/-- Membership valuation in `bvSetRestrictedModel B κ` agrees with `BVSet.bvMem`. -/
@[simp, grind =]
theorem bvSetRestrictedModel_relVal (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (R : memSig.{u + 1}.Rel)
    (xs : memSig.{u + 1}.arity R → hereditaryNames B κ) :
    (bvSetRestrictedModel B κ).relVal R xs =
      BVSet.bvMem (xs (ULift.up 0)).1 (xs (ULift.up 1)).1 :=
  rfl

/-- Any constant symbol of `memSig` is eliminated vacantly in `bvSetRestrictedModel`. -/
theorem bvSetRestrictedModel_constVal (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (c : memSig.{u + 1}.Const) :
    (bvSetRestrictedModel B κ).constVal c = c.elim :=
  c.elim

/-- Evaluating the atomic membership sentence `memSentence x y` in `bvSetRestrictedModel B κ`
recovers `BVSet.bvMem x.1 y.1`. -/
@[simp, grind =]
theorem evalSentence_memSentence (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (x y : hereditaryNames B κ) :
    ((bvSetRestrictedModel B κ).expandConstants id).evalSentence (memSentence x y) =
      BVSet.bvMem x.1 y.1 :=
  (BVStructure.evalSentence_rel ((bvSetRestrictedModel B κ).expandConstants id)
    (PUnit.unit : (memSig.{u + 1}.withConstants (hereditaryNames B κ)).Rel)
    (fun i : ULift.{u + 1} (Fin 2) ↦
      if i.down = 0 then .const (Sum.inr x) else .const (Sum.inr y))).trans rfl

/-- Canonical bijection from `B` to `(#B).ord.ToType`. -/
@[expose] noncomputable def ordEquiv (B : Type u) : B ≃ (#B).ord.ToType :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord]))

/-- Canonical ordinal index `< (#B).ord` assigned to each element `b : B`. -/
@[expose] noncomputable def ordOfElem (B : Type u) (b : B) : Ordinal.{u} :=
  (ordEquiv B b).toOrd.1

/-- Every ordinal index `ordOfElem B b` lies strictly below `(#B).ord`. -/
theorem ordOfElem_lt_ord {B : Type u} (b : B) : ordOfElem B b < (#B).ord :=
  (ordEquiv B b).toOrd.2

/-- The ordinal indexing `ordOfElem B` is injective. -/
theorem ordOfElem_injective (B : Type u) : Function.Injective (ordOfElem B) := by
  intro b₁ b₂ h
  exact (ordEquiv B).injective (Ordinal.ToType.mk.symm.injective (Subtype.ext h))

/-- Canonical check name $\check{\alpha}_b \in V^{\mathsf{B}}$ associated to an element `b : B`
via a fixed ordinal enumeration `B ≃ (#B).ord.ToType`. -/
@[expose] noncomputable def checkName {B : Type u} [Top B] (b : B) :
    BVSet.{u, u} B :=
  BVSet.check (ordOfElem B b).toPSet

/-- Definitional unfolding of `checkName`. -/
theorem checkName_def {B : Type u} [Top B] (b : B) :
    checkName b = BVSet.check (ordOfElem B b).toPSet :=
  rfl

/-- Distinct elements of `B` receive orthogonal check names (`bvEq = ⊥`). -/
theorem bvEq_checkName_of_ne {B : Type u} [CompleteBooleanAlgebra B] {b₁ b₂ : B}
    (hne : b₁ ≠ b₂) : BVSet.bvEq (checkName b₁) (checkName b₂) = ⊥ := by
  apply BVSet.bvEq_check_of_not_equiv
  intro heq
  have hzf : (ordOfElem B b₁).toZFSet = (ordOfElem B b₂).toZFSet := by
    rw [← Ordinal.mk_toPSet, ← Ordinal.mk_toPSet, ZFSet.eq]
    exact heq
  exact hne (ordOfElem_injective B (Ordinal.toZFSet_injective hzf))

/-- Whenever `#B ≤ κ`, every `checkName b` belongs to the hereditarily `< Order.succ κ`
names. -/
theorem isHereditarilyLt_checkName {B : Type u} [Top B] (κ : Cardinal.{u}) (hκ : #B ≤ κ)
    (b : B) : Forcing.BVSet.IsHereditarilyLt (Order.succ κ) (checkName b) := by
  have hlt : (ordOfElem B b).card < Order.succ κ :=
    lt_trans (lt_of_lt_of_le (Cardinal.lt_ord.mp (ordOfElem_lt_ord b)) hκ) (Order.lt_succ κ)
  exact Forcing.BVSet.isHereditarilyLt_check_toPSet hlt

/-- The canonical check name `checkName b` packaged as an element of `hereditaryNames B κ`. -/
@[expose] noncomputable def checkHereditaryName {B : Type u} [Top B] (κ : Cardinal.{u})
    (hκ : #B ≤ κ) (b : B) : hereditaryNames B κ :=
  ⟨checkName b, isHereditarilyLt_checkName κ hκ b⟩

/-- Underlying `BVSet` of `checkHereditaryName κ hκ b`. -/
@[simp, grind =]
theorem coe_checkHereditaryName {B : Type u} [Top B] (κ : Cardinal.{u}) (hκ : #B ≤ κ)
    (b : B) : (checkHereditaryName κ hκ b).1 = checkName b :=
  rfl

/-- The canonical $B$-name $\dot{G} = \{(\check{\alpha}_b, b) : b \in B\}$ for a generic
filter on `B`, belonging to `hereditaryNames B κ` whenever `#B ≤ κ`. -/
@[expose] noncomputable def dotGenericFilter (B : Type u) [Top B]
    (κ : Cardinal.{u}) (hκ : #B ≤ κ) : hereditaryNames B κ :=
  ⟨BVSet.mk B (fun b ↦ checkName b) (fun b ↦ b),
    Forcing.BVSet.isHereditarilyLt_mk_iff.mpr
      ⟨hκ.trans_lt (Order.lt_succ κ), fun b ↦ isHereditarilyLt_checkName κ hκ b⟩⟩

/-- Underlying `BVSet` of `dotGenericFilter B κ hκ`. -/
theorem dotGenericFilter_val (B : Type u) [Top B]
    (κ : Cardinal.{u}) (hκ : #B ≤ κ) :
    (dotGenericFilter B κ hκ).1 = BVSet.mk B checkName id :=
  rfl

/-- For every `b : B`, the Boolean truth value $\llbracket \check{\alpha}_b \in \dot{G}
\rrbracket_{\mathsf{B}}$ equals `b`. -/
@[simp, grind =]
theorem bvMem_checkName_dotGenericFilter (B : Type u) [CompleteBooleanAlgebra B]
    (κ : Cardinal.{u}) (hκ : #B ≤ κ) (b : B) :
    BVSet.bvMem (checkName b) (dotGenericFilter B κ hκ).1 = b := by
  classical
  rw [dotGenericFilter_val, BVSet.bvMem_mk]
  refine le_antisymm (iSup_le fun c ↦ ?_) (le_iSup_of_le b ?_)
  · by_cases hbc : b = c
    · subst hbc; exact inf_le_left
    · rw [bvEq_checkName_of_ne hbc, inf_bot_eq]; exact bot_le
  · rw [BVSet.bvEq_refl, inf_top_eq]
    rfl

/-- For every `b : B`, evaluating the atomic membership sentence
`memSentence (checkHereditaryName κ hκ b) (dotGenericFilter B κ hκ)` in
`bvSetRestrictedModel B κ` recovers `b`. -/
theorem evalSentence_memSentence_checkHereditaryName_dotGenericFilter
    (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) (hκ : #B ≤ κ) (b : B) :
    ((bvSetRestrictedModel B κ).expandConstants id).evalSentence
      (memSentence (checkHereditaryName κ hκ b) (dotGenericFilter B κ hκ)) = b := by
  rw [evalSentence_memSentence, coe_checkHereditaryName, bvMem_checkName_dotGenericFilter]

/-! ### Concrete nontrivial witness on `Set Bool` -/

section Witnesses

/-- Concrete nontrivial witness on `Set Bool`: in `bvSetRestrictedModel (Set Bool) ℵ₀`, there
exist atomic membership sentences (witnessed by `{true}` and `{false}` in `dotGenericFilter`)
attaining disjoint intermediate Boolean truth values strictly between `⊥` and `⊤`. -/
theorem exists_intermediate_memSentence_setBool :
    ∃ φ₁ φ₂ : InfSentence
        (memSig.{1}.withConstants (hereditaryNames (Set Bool) Cardinal.aleph0)),
      let ℳ := (bvSetRestrictedModel (Set Bool) Cardinal.aleph0).expandConstants id
      ⊥ < ℳ.evalSentence φ₁ ∧ ℳ.evalSentence φ₁ < ⊤ ∧
      ⊥ < ℳ.evalSentence φ₂ ∧ ℳ.evalSentence φ₂ < ⊤ ∧
      ℳ.evalSentence φ₁ ⊓ ℳ.evalSentence φ₂ = ⊥ := by
  let hκ : #(Set Bool) ≤ Cardinal.aleph0 :=
    (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite (Set Bool))).le
  refine ⟨memSentence (checkHereditaryName Cardinal.aleph0 hκ {true})
      (dotGenericFilter (Set Bool) Cardinal.aleph0 hκ),
    memSentence (checkHereditaryName Cardinal.aleph0 hκ {false})
      (dotGenericFilter (Set Bool) Cardinal.aleph0 hκ), ?_⟩
  dsimp only
  rw [evalSentence_memSentence_checkHereditaryName_dotGenericFilter,
    evalSentence_memSentence_checkHereditaryName_dotGenericFilter]
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_,
    bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · intro h; exact (h ▸ Set.mem_singleton true : true ∈ (⊥ : Set Bool))
  · intro h; exact Bool.false_ne_true (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ false))
  · intro h; exact (h ▸ Set.mem_singleton false : false ∈ (⊥ : Set Bool))
  · intro h; exact Bool.false_ne_true (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ true)).symm
  · exact (Set.disjoint_singleton.mpr Bool.false_ne_true.symm).eq_bot

end Witnesses

end InfinitaryLogic

end PaperLib
