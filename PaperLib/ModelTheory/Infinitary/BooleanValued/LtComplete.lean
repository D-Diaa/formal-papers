/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Semantics
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Data.Finset.Lattice.Fold

/-!
# `< λ`-Complete Boolean Algebras, Regular-Open Completions, and Weak Boolean-Valued Models

This module formalizes `< λ`-complete Boolean algebras, the canonical dense embedding `toRO` of a
Boolean algebra `B` into `Forcing.RegularOpenAlgebra (BPos B)`, and `< λ`-complete Boolean-valued
structures (`WeakBVStructure`) together with their $\mathrm{RO}(B^+)$-valued evaluation,
substitution invariance, fullness, Tarski and Boolean-valued filter quotients, and Łoś's theorem,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InfinitaryLogic.IsLtCompleteBA`, `InfinitaryLogic.IsLtCompleteBA.glInf`,
  `InfinitaryLogic.IsLtCompleteBA.glSup`: `< λ`-complete Boolean algebras and chosen `< λ`-infima
  and `< λ`-suprema.
* `InfinitaryLogic.BPos`, `InfinitaryLogic.bPosLowerSet`, `InfinitaryLogic.toRO`: the positive
  poset `B⁺ = {b : B // b ≠ ⊥}` and the canonical dense embedding `toRO B : B → RO(B⁺)`.
* `InfinitaryLogic.WeakBVStructure`, `InfinitaryLogic.WeakBVStructure.ofBVStructure`,
  `InfinitaryLogic.WeakBVStructure.toROBV`, `InfinitaryLogic.WeakBVStructure.evalTerm`,
  `InfinitaryLogic.WeakBVStructure.eval`, `InfinitaryLogic.WeakBVStructure.evalSentence`,
  `InfinitaryLogic.WeakBVStructure.IsWellBehavedFor`, `InfinitaryLogic.WeakBVStructure.evalB`,
  `InfinitaryLogic.WeakBVStructure.IsFullFor`: weak `B`-valued structures over `< λ`-complete
  Boolean algebras, $\mathrm{RO}(B^+)$-valued evaluation, well-behavedness, and fullness.
* `InfinitaryLogic.IsLtCompleteBAFilter`, `InfinitaryLogic.WeakBVStructure.filterSetoid`,
  `InfinitaryLogic.WeakBVStructure.QuotientCarrier`, `InfinitaryLogic.WeakBVStructure.quotient`:
  `< μ`-complete filters on Boolean algebras and Tarski quotients of weak Boolean-valued models.
* `Order.Ideal.IsLtCompleteIdeal`, `Order.PFilter.mkDualBooleanQuotient`,
  `InfinitaryLogic.BVStructure.quotientBV`: `< λ`-complete ideals, dual filter quotient maps, and
  Boolean-valued quotient structures `ℳ / F` valued in `F.dual.BooleanQuotient`.
* `InfinitaryLogic.finCofinNatSubalgebra`, `InfinitaryLogic.finCofinSubalgebraNat`: the
  finite-cofinite Boolean subalgebra of `Set (ULift ℕ)` and `Set ℕ`.

## Main results

* `InfinitaryLogic.isLtCompleteBA_iff`, `InfinitaryLogic.IsLtCompleteBA.exists_isLUB`,
  `InfinitaryLogic.instIsLtCompleteBAOfCompleteBooleanAlgebra`,
  `InfinitaryLogic.instIsLtCompleteBAAleph0`: LUB/GLB duality, completeness, and `< ℵ₀`-completeness
  of arbitrary Boolean algebras.
* `InfinitaryLogic.instIsSeparativeBPos`, `InfinitaryLogic.isRegular_bPosLowerSet`,
  `InfinitaryLogic.toRO_isDenseEmbedding`, `InfinitaryLogic.isLUB_map_toRO`,
  `InfinitaryLogic.isGLB_map_toRO`: separativity of `BPos B` and dense completion preserving all
  existing suprema and infima.
* `InfinitaryLogic.WeakBVStructure.eval_eq_congr_le`,
  `InfinitaryLogic.WeakBVStructure.isFullFor_of_exists_witness`,
  `InfinitaryLogic.WeakBVStructure.los_iff`: infinitary substitution invariance, automatic
  well-behavedness from existential witnessing, and Łoś's theorem for weak models.
* `Order.Ideal.instIsLtCompleteBABooleanQuotient`,
  `InfinitaryLogic.BVStructure.quotientBV_eval_eq`,
  `InfinitaryLogic.BVStructure.quotientBV_isFullFor`: `< λ`-completeness of Boolean quotients,
  evaluation transfer, and preservation of fullness under `< max κ λ`-complete filters.
* `InfinitaryLogic.not_isLtCompleteBA_finCofinNat_aleph_one`,
  `InfinitaryLogic.not_isLtCompleteBA_finCofinSubalgebraNat_aleph_one`: separation witnesses
  showing the finite-cofinite subalgebra of `ℕ` is not `< ℵ₁`-complete.

## References

* Roman Sikorski, *Boolean Algebras*, 3rd ed., Springer-Verlag, 1969,
  doi:10.1007/978-3-642-85820-8.
* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, Oxford University
  Press, 2005, doi:10.1093/acprof:oso/9780198568520.001.0001.
* Helena Rasiowa and Roman Sikorski, *The Mathematics of Metamathematics*, Państwowe Wydawnictwo
  Naukowe, 1963.
* Steven Givant and Paul Halmos, *Introduction to Boolean Algebras*, Undergraduate Texts in
  Mathematics, Springer, 2008, doi:10.1007/978-0-387-68436-9.

## Tags

Boolean-valued model, infinitary logic, incomplete Boolean algebra, regular-open completion,
Łoś theorem, Boolean quotient
-/

public section

universe u v w

open scoped Cardinal symmDiff

private lemma isLUB_compl_of_isGLB {B ι : Type*} [BooleanAlgebra B] {f : ι → B} {b : B}
    (hb : IsGLB (Set.range fun i ↦ (f i)ᶜ) b) : IsLUB (Set.range f) bᶜ :=
  ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ le_compl_iff_le_compl.mp (hb.1 ⟨i, rfl⟩),
    fun _ hu ↦ compl_le_iff_compl_le.mp (hb.2 fun _ ⟨i, hi⟩ ↦ hi ▸ compl_le_compl (hu ⟨i, rfl⟩))⟩

private lemma isGLB_compl_of_isLUB {B ι : Type*} [BooleanAlgebra B] {f : ι → B} {b : B}
    (hb : IsLUB (Set.range f) b) : IsGLB (Set.range fun i ↦ (f i)ᶜ) bᶜ :=
  ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ compl_le_compl (hb.1 ⟨i, rfl⟩),
    fun _ hx ↦ le_compl_iff_le_compl.mpr <| hb.2 fun _ ⟨i, hi⟩ ↦
      hi ▸ le_compl_iff_le_compl.mp (hx ⟨i, rfl⟩)⟩

private lemma isGLB_range_finset_inf {B I : Type*} [BooleanAlgebra B] [Fintype I] (f : I → B) :
    IsGLB (Set.range f) (Finset.univ.inf f) :=
  ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ Finset.inf_le (Finset.mem_univ i),
    fun _ hx ↦ Finset.le_inf fun i _ ↦ hx ⟨i, rfl⟩⟩

private lemma sum_elim_mk_out {M : Type w} (s : Setoid M) {W B_ : Type u} (σ : W → M)
    (f : B_ → Quotient s) :
    Sum.elim (fun v ↦ Quotient.mk s (σ v)) f =
      fun x ↦ Quotient.mk s (Sum.elim σ (fun b ↦ Quotient.out (f b)) x) :=
  funext fun x ↦ by cases x with | inl _ => rfl | inr b => simp [Quotient.out_eq]

private lemma sum_elim_mk_mk {M : Type w} (s : Setoid M) {W B_ : Type u} (σ : W → M)
    (g : B_ → M) :
    Sum.elim (fun v ↦ Quotient.mk s (σ v)) (fun b ↦ Quotient.mk s (g b)) =
      fun x ↦ Quotient.mk s (Sum.elim σ g x) :=
  funext fun x ↦ by cases x <;> rfl

namespace InfinitaryLogic

/-! ### `< λ`-complete Boolean algebras -/

section IsLtCompleteBA

/-- A Boolean algebra `B` is **`< lam`-complete** (`lam : Cardinal.{u}`) if every `Type u`-indexed
family `f : I → B` of cardinality `#I < lam` admits a greatest lower bound in `B`. -/
class IsLtCompleteBA (B : Type v) [BooleanAlgebra B] (lam : Cardinal.{u}) : Prop where
  /-- Every family indexed by `I : Type u` with `#I < lam` has a greatest lower bound in `B`. -/
  exists_isGLB : ∀ {I : Type u}, #I < lam → ∀ f : I → B, ∃ b : B, IsGLB (Set.range f) b

/-- Unfolding characterization of `IsLtCompleteBA` via `exists_isGLB`. -/
theorem isLtCompleteBA_def (B : Type v) [BooleanAlgebra B] (lam : Cardinal.{u}) :
    IsLtCompleteBA B lam ↔ ∀ (I : Type u), #I < lam → ∀ f : I → B, ∃ b : B, IsGLB (Set.range f) b :=
  ⟨fun h _ hI f ↦ h.exists_isGLB hI f, fun h ↦ ⟨fun hI f ↦ h _ hI f⟩⟩

/-- Symmetric characterization of `IsLtCompleteBA` via both GLBs and LUBs for `< lam`-sized
families. -/
theorem isLtCompleteBA_iff {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}} :
    IsLtCompleteBA B lam ↔
      (∀ (I : Type u), #I < lam → ∀ f : I → B, ∃ b : B, IsGLB (Set.range f) b) ∧
      (∀ (I : Type u), #I < lam → ∀ f : I → B, ∃ b : B, IsLUB (Set.range f) b) := by
  refine ⟨fun h ↦ ⟨fun _ hI f ↦ h.exists_isGLB hI f, fun I hI f ↦ ?_⟩,
    fun h ↦ ⟨fun hI f ↦ h.1 _ hI f⟩⟩
  obtain ⟨c, hc⟩ := h.exists_isGLB hI (fun i ↦ (f i)ᶜ)
  exact ⟨cᶜ, isLUB_compl_of_isGLB hc⟩

/-- Every complete Boolean algebra is `< lam`-complete for every cardinal `lam`. -/
instance instIsLtCompleteBAOfCompleteBooleanAlgebra (B : Type v) [CompleteBooleanAlgebra B]
    (lam : Cardinal.{u}) : IsLtCompleteBA B lam where
  exists_isGLB _ f := ⟨⨅ i, f i, isGLB_iInf⟩

namespace IsLtCompleteBA

variable {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}

/-- In a `< lam`-complete Boolean algebra, every `< lam`-sized family admits a least upper bound. -/
theorem exists_isLUB [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) :
    ∃ b : B, IsLUB (Set.range f) b := (isLtCompleteBA_iff.mp ‹IsLtCompleteBA B lam›).2 I hI f

/-- Monotonicity of `IsLtCompleteBA` in the cardinal bound. -/
theorem mono {lam₁ lam₂ : Cardinal.{u}} (h : IsLtCompleteBA B lam₂) (hle : lam₁ ≤ lam₂) :
    IsLtCompleteBA B lam₁ := ⟨fun hI f ↦ h.exists_isGLB (hI.trans_le hle) f⟩

/-- Chosen greatest lower bound in `B` of a family `f : I → B` with `#I < lam`. -/
@[expose] noncomputable def glInf [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam)
    (f : I → B) : B :=
  (exists_isGLB hI f).choose

/-- Chosen least upper bound in `B` of a family `f : I → B` with `#I < lam`. -/
@[expose] noncomputable def glSup [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam)
    (f : I → B) : B :=
  (exists_isLUB hI f).choose

/-- `glInf hI f` is the greatest lower bound of `Set.range f` in `B`. -/
theorem isGLB_glInf [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) :
    IsGLB (Set.range f) (glInf hI f) := (exists_isGLB hI f).choose_spec

/-- `glSup hI f` is the least upper bound of `Set.range f` in `B`. -/
theorem isLUB_glSup [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) :
    IsLUB (Set.range f) (glSup hI f) := (exists_isLUB hI f).choose_spec

/-- `glInf hI f` is a lower bound for each `f i`. -/
theorem glInf_le [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) (i : I) :
    glInf hI f ≤ f i := (isGLB_glInf hI f).1 ⟨i, rfl⟩

/-- Any common lower bound of `f` lies below `glInf hI f`. -/
theorem le_glInf [IsLtCompleteBA B lam] {I : Type u} {hI : #I < lam} {f : I → B} {x : B}
    (hx : ∀ i, x ≤ f i) : x ≤ glInf hI f := (isGLB_glInf hI f).2 fun _ ⟨i, hi⟩ ↦ hi ▸ hx i

/-- `glSup hI f` is an upper bound for each `f i`. -/
theorem le_glSup [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) (i : I) :
    f i ≤ glSup hI f := (isLUB_glSup hI f).1 ⟨i, rfl⟩

/-- `glSup hI f` lies below any common upper bound of `f`. -/
theorem glSup_le [IsLtCompleteBA B lam] {I : Type u} {hI : #I < lam} {f : I → B} {x : B}
    (hx : ∀ i, f i ≤ x) : glSup hI f ≤ x := (isLUB_glSup hI f).2 fun _ ⟨i, hi⟩ ↦ hi ▸ hx i

/-- De Morgan law for `glInf`: `(glInf hI f)ᶜ = glSup hI (fun i ↦ (f i)ᶜ)`. -/
@[simp] theorem compl_glInf [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) :
    (glInf hI f)ᶜ = glSup hI (fun i ↦ (f i)ᶜ) :=
  le_antisymm (compl_le_iff_compl_le.mpr <| le_glInf fun i ↦
      compl_le_iff_compl_le.mp (le_glSup hI (fun j ↦ (f j)ᶜ) i))
    (glSup_le fun i ↦ compl_le_compl (glInf_le hI f i))

/-- De Morgan law for `glSup`: `(glSup hI f)ᶜ = glInf hI (fun i ↦ (f i)ᶜ)`. -/
@[simp] theorem compl_glSup [IsLtCompleteBA B lam] {I : Type u} (hI : #I < lam) (f : I → B) :
    (glSup hI f)ᶜ = glInf hI (fun i ↦ (f i)ᶜ) :=
  le_antisymm (le_glInf fun i ↦ compl_le_compl (le_glSup hI f i))
    (le_compl_iff_le_compl.mpr <| glSup_le fun i ↦
      le_compl_iff_le_compl.mp (glInf_le hI (fun j ↦ (f j)ᶜ) i))

end IsLtCompleteBA

/-- Positive witness: every Boolean algebra `B` is `< ℵ₀`-complete. -/
instance instIsLtCompleteBAAleph0 (B : Type v) [BooleanAlgebra B] :
    IsLtCompleteBA B Cardinal.aleph0 where
  exists_isGLB {I} hI f := by
    classical
    have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    cases nonempty_fintype I
    exact ⟨Finset.univ.inf f, isGLB_range_finset_inf f⟩

end IsLtCompleteBA

/-! ### Positive poset `BPos B` and canonical dense embedding `toRO` into `RO(B⁺)` -/

section ToRO

/-- The forcing poset `B⁺ = {b : B // b ≠ ⊥}` of non-bottom elements of a Boolean algebra `B`. -/
abbrev BPos (B : Type v) [BooleanAlgebra B] : Type v := {b : B // b ≠ ⊥}

/-- For any Boolean algebra `B`, the positive poset `BPos B` is separative. -/
scoped instance instIsSeparativeBPos (B : Type v) [BooleanAlgebra B] :
    Forcing.IsSeparative (BPos B) where
  exists_incompat_of_not_le {p q} hnot := by
    have hne : q.1 \ p.1 ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
    refine ⟨⟨q.1 \ p.1, hne⟩, sdiff_le, ?_⟩
    rw [Forcing.compat_iff]
    rintro ⟨r, hrq, hrp⟩
    exact r.2 (le_bot_iff.mp
      ((le_inf hrq hrp).trans_eq (disjoint_iff.mp disjoint_sdiff_self_left)))

section BPosAPI

variable {B : Type v} [BooleanAlgebra B]

/-- Downward-closed open subset `{p : BPos B | p.1 ≤ b}` of `BPos B` determined by `b : B`. -/
@[expose] def bPosLowerSet (b : B) : LowerSet (BPos B) :=
  ⟨{p : BPos B | p.1 ≤ b}, fun {_ _} hqp hp ↦ (Subtype.coe_le_coe.mpr hqp).trans hp⟩

/-- Membership characterization for `bPosLowerSet`. -/
@[simp, grind =] theorem mem_bPosLowerSet_iff {b : B} {p : BPos B} :
    p ∈ bPosLowerSet b ↔ p.1 ≤ b := Iff.rfl

/-- `bPosLowerSet ⊥` is the empty lower set `⊥`. -/
@[simp] theorem bPosLowerSet_bot : bPosLowerSet (⊥ : B) = ⊥ :=
  SetLike.ext fun p ↦ ⟨fun h ↦ False.elim (p.2 (le_bot_iff.mp h)), False.elim⟩

/-- `bPosLowerSet ⊤` is the full lower set `⊤`. -/
@[simp] theorem bPosLowerSet_top : bPosLowerSet (⊤ : B) = ⊤ :=
  SetLike.ext fun _ ↦ ⟨fun _ ↦ LowerSet.mem_top, fun _ ↦ le_top⟩

/-- `bPosLowerSet` preserves binary infima. -/
@[simp] theorem bPosLowerSet_inf (a b : B) :
    bPosLowerSet (a ⊓ b) = bPosLowerSet a ⊓ bPosLowerSet b := SetLike.ext fun _ ↦ le_inf_iff

/-- `bPosLowerSet` commutes with Boolean complementation and Heyting pseudocomplementation. -/
@[simp] theorem bPosLowerSet_compl (b : B) : bPosLowerSet bᶜ = (bPosLowerSet b)ᶜ := by
  refine SetLike.ext fun p ↦ ?_
  rw [mem_bPosLowerSet_iff, LowerSet.mem_compl_iff_forall]
  refine ⟨fun h q hqp hqb ↦ q.2 (le_bot_iff.mp
    ((le_inf hqb ((Subtype.coe_le_coe.mpr hqp).trans h)).trans_eq inf_compl_eq_bot)), fun h ↦ ?_⟩
  by_contra hnot
  have hne : p.1 ⊓ b ≠ ⊥ := fun hb ↦ hnot (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hb))
  exact @h ⟨p.1 ⊓ b, hne⟩ (Subtype.mk_le_mk.mpr inf_le_left) inf_le_right

/-- Every `{p : BPos B | p.1 ≤ b}` is already Heyting-regular in `LowerSet (BPos B)`. -/
theorem isRegular_bPosLowerSet (b : B) : Heyting.IsRegular (bPosLowerSet b) := by
  change (bPosLowerSet b)ᶜᶜ = bPosLowerSet b
  rw [← bPosLowerSet_compl, ← bPosLowerSet_compl, compl_compl]

/-- For a positive element `p : BPos B`, `bPosLowerSet p.1` is the principal lower set `Iic p`. -/
theorem bPosLowerSet_coe (p : BPos B) : bPosLowerSet p.1 = LowerSet.Iic p :=
  SetLike.ext fun _ ↦ Iff.rfl

end BPosAPI

/-- Canonical bounded lattice homomorphism `toRO B : B → RO(B⁺)` sending `b` to
`Heyting.Regular.toRegular (bPosLowerSet b)`. -/
@[expose] def toRO (B : Type v) [BooleanAlgebra B] :
    BoundedLatticeHom B (Forcing.RegularOpenAlgebra (BPos B)) where
  toFun b := Heyting.Regular.toRegular (bPosLowerSet b)
  map_top' := by rw [bPosLowerSet_top, Heyting.Regular.toRegular_top]
  map_bot' := by rw [bPosLowerSet_bot, Heyting.Regular.toRegular_bot]
  map_inf' a b := by rw [bPosLowerSet_inf, Heyting.Regular.toRegular_inf]
  map_sup' a b := by
    apply Heyting.Regular.coe_injective
    have hl : ((Heyting.Regular.toRegular (bPosLowerSet (a ⊔ b)) :
        Forcing.RegularOpenAlgebra (BPos B)) : LowerSet (BPos B)) = bPosLowerSet (a ⊔ b) :=
      (Heyting.Regular.coe_toRegular _).trans (isRegular_bPosLowerSet (a ⊔ b)).eq
    have hr : ((Heyting.Regular.toRegular (bPosLowerSet a) ⊔
          Heyting.Regular.toRegular (bPosLowerSet b) :
        Forcing.RegularOpenAlgebra (BPos B)) : LowerSet (BPos B)) =
        (bPosLowerSet a ⊔ bPosLowerSet b)ᶜᶜ := by
      rw [Heyting.Regular.coe_sup, Heyting.Regular.coe_toRegular, Heyting.Regular.coe_toRegular,
        (isRegular_bPosLowerSet a).eq, (isRegular_bPosLowerSet b).eq]
    rw [hl, hr, compl_sup, ← bPosLowerSet_compl, ← bPosLowerSet_compl,
      ← bPosLowerSet_inf, ← compl_sup, ← bPosLowerSet_compl, compl_compl]

section ToROAPI

variable {B : Type v} [BooleanAlgebra B]

/-- Evaluation formula for `toRO B`. -/
theorem toRO_apply (b : B) : toRO B b = Heyting.Regular.toRegular (bPosLowerSet b) := rfl

/-- Underlying lower set of `toRO B b`. -/
@[simp, grind =] theorem coe_toRO (b : B) :
    ((toRO B b : Forcing.RegularOpenAlgebra (BPos B)) : LowerSet (BPos B)) = bPosLowerSet b :=
  (Heyting.Regular.coe_toRegular _).trans (isRegular_bPosLowerSet b).eq

/-- Membership in the underlying lower set of `toRO B b`. -/
@[grind =] theorem mem_toRO_iff {b : B} {p : BPos B} :
    p ∈ ((toRO B b : Forcing.RegularOpenAlgebra (BPos B)) : LowerSet (BPos B)) ↔ p.1 ≤ b := by
  rw [coe_toRO, mem_bPosLowerSet_iff]

/-- On `p : BPos B`, `toRO B p.1` coincides with `Forcing.toRegularOpen p`. -/
@[simp] theorem toRO_coe_bPos (p : BPos B) : toRO B p.1 = Forcing.toRegularOpen p := by
  rw [toRO_apply, bPosLowerSet_coe, Forcing.toRegularOpen_apply]

/-- `toRO B` commutes with Boolean complementation. -/
@[grind =] theorem toRO_compl (b : B) : toRO B bᶜ = (toRO B b)ᶜ := map_compl' (toRO B) b

/-- `toRO B` both preserves and reflects the partial order. -/
@[simp, grind =] theorem toRO_le_iff {a b : B} : toRO B a ≤ toRO B b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono (toRO B) h⟩
  by_contra hnot
  have hne : a \ b ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
  have hpa : (⟨a \ b, hne⟩ : BPos B) ∈
      ((toRO B a : Forcing.RegularOpenAlgebra (BPos B)) : LowerSet (BPos B)) :=
    mem_toRO_iff.mpr sdiff_le
  exact hne (le_bot_iff.mp
    ((le_inf le_rfl (mem_toRO_iff.mp (h hpa))).trans_eq (disjoint_iff.mp disjoint_sdiff_self_left)))

/-- The canonical homomorphism `toRO B` is injective. -/
theorem toRO_injective : Function.Injective (toRO B) :=
  fun _ _ h ↦ le_antisymm (toRO_le_iff.mp h.le) (toRO_le_iff.mp h.ge)

/-- Equality criterion along `toRO B`. -/
@[simp] theorem toRO_eq_iff {a b : B} : toRO B a = toRO B b ↔ a = b := toRO_injective.eq_iff

/-- `toRO B` is join-dense in `Forcing.RegularOpenAlgebra (BPos B)`. -/
theorem toRO_isJoinDense : (toRO B).IsJoinDense := fun _ hu ↦
  let ⟨p, hp⟩ := Forcing.exists_toRegularOpen_le hu; ⟨p.1, p.2, (toRO_coe_bPos p).trans_le hp⟩

/-- **Canonical Dense Completion**: `toRO B : B → RO(B⁺)` is a dense embedding. -/
theorem toRO_isDenseEmbedding : (toRO B).IsDenseEmbedding := ⟨toRO_injective, toRO_isJoinDense⟩

/-- **Supremum Preservation of `toRO`**: `toRO B` preserves all existing suprema (`IsLUB`). -/
theorem isLUB_map_toRO {S : Set B} {b : B} (hb : IsLUB S b) :
    IsLUB (toRO B '' S) (toRO B b) := by
  refine ⟨fun _ ⟨s, hs, h⟩ ↦ h ▸ toRO_le_iff.mpr (hb.1 hs), fun u hu ↦ ?_⟩
  rw [← Heyting.Regular.coe_le_coe, coe_toRO]
  intro p hp
  have hp_le : p.1 ≤ b := hp
  change p ∈ (u : LowerSet (BPos B))
  rw [← Forcing.toRegularOpen_le_iff_mem]
  by_contra hnot
  have hne : toRO B p.1 ⊓ uᶜ ≠ ⊥ := (toRO_coe_bPos p).symm ▸
    fun hbot ↦ hnot (disjoint_compl_right_iff.mp (disjoint_iff.mpr hbot))
  obtain ⟨a, ha_ne, ha_le⟩ := toRO_isJoinDense _ hne
  have hap : a ≤ p.1 := toRO_le_iff.mp (ha_le.trans inf_le_left)
  have hau : u ≤ (toRO B a)ᶜ := le_compl_iff_le_compl.mp (ha_le.trans inf_le_right)
  have hba : b ≤ aᶜ := hb.2 fun s hs ↦
    toRO_le_iff.mp ((toRO_compl a).symm ▸ (hu ⟨s, hs, rfl⟩).trans hau)
  exact ha_ne (le_bot_iff.mp ((le_inf le_rfl (hap.trans (hp_le.trans hba))).trans_eq
    inf_compl_eq_bot))

/-- **Infimum Preservation of `toRO`**: `toRO B` preserves all existing infima (`IsGLB`). -/
theorem isGLB_map_toRO {S : Set B} {b : B} (hb : IsGLB S b) :
    IsGLB (toRO B '' S) (toRO B b) := by
  refine ⟨fun _ ⟨s, hs, h⟩ ↦ h ▸ toRO_le_iff.mpr (hb.1 hs), fun u hu ↦ ?_⟩
  rw [← Heyting.Regular.coe_le_coe, coe_toRO]
  exact fun _ hp ↦ hb.2 fun s hs ↦ mem_toRO_iff.mp (hu ⟨s, hs, rfl⟩ hp)

/-- `toRO B` preserves any indexed supremum whose `IsLUB` exists in `B`. -/
theorem iSup_toRO_eq_of_isLUB {ι : Sort*} {f : ι → B} {b : B}
    (hb : IsLUB (Set.range f) b) : (⨆ i, toRO B (f i)) = toRO B b := by
  have himg : toRO B '' Set.range f = Set.range (fun i ↦ toRO B (f i)) :=
    (Set.range_comp (toRO B) f).symm
  exact ((isLUB_map_toRO hb).sSup_eq.symm.trans (by rw [himg, sSup_range])).symm

/-- `toRO B` preserves any indexed infimum whose `IsGLB` exists in `B`. -/
theorem iInf_toRO_eq_of_isGLB {ι : Sort*} {f : ι → B} {b : B}
    (hb : IsGLB (Set.range f) b) : (⨅ i, toRO B (f i)) = toRO B b := by
  have himg : toRO B '' Set.range f = Set.range (fun i ↦ toRO B (f i)) :=
    (Set.range_comp (toRO B) f).symm
  exact ((isGLB_map_toRO hb).sInf_eq.symm.trans (by rw [himg, sInf_range])).symm

/-- `toRO B` preserves chosen `< lam`-infima `glInf`. -/
@[simp] theorem toRO_glInf {lam : Cardinal.{u}} [IsLtCompleteBA B lam] {I : Type u}
    (hI : #I < lam) (f : I → B) : toRO B (IsLtCompleteBA.glInf hI f) = ⨅ i, toRO B (f i) :=
  (iInf_toRO_eq_of_isGLB (IsLtCompleteBA.isGLB_glInf hI f)).symm

/-- `toRO B` preserves chosen `< lam`-suprema `glSup`. -/
@[simp] theorem toRO_glSup {lam : Cardinal.{u}} [IsLtCompleteBA B lam] {I : Type u}
    (hI : #I < lam) (f : I → B) : toRO B (IsLtCompleteBA.glSup hI f) = ⨆ i, toRO B (f i) :=
  (iSup_toRO_eq_of_isLUB (IsLtCompleteBA.isLUB_glSup hI f)).symm

end ToROAPI

end ToRO

/-! ### Weak Boolean-valued structures over `< λ`-complete Boolean algebras -/

/-- A **`B`-valued model** (`WeakBVStructure`) for a relational signature `L` over a
`< lam`-complete Boolean algebra `B`. -/
structure WeakBVStructure (L : RelSignature.{u}) (B : Type v) [BooleanAlgebra B]
    (lam : Cardinal.{u}) [IsLtCompleteBA B lam] (M : Type w) where
  /-- The underlying carrier is nonempty. -/
  nonempty : Nonempty M
  /-- Boolean truth value of equality $\llbracket x = y \rrbracket_{\mathsf{B}} \in B$. -/
  eqVal : M → M → B
  /-- Reflexivity: $\llbracket x = x \rrbracket = \top$. -/
  eqVal_refl : ∀ x : M, eqVal x x = ⊤
  /-- Symmetry: $\llbracket x = y \rrbracket = \llbracket y = x \rrbracket$. -/
  eqVal_symm : ∀ x y : M, eqVal x y = eqVal y x
  /-- Transitivity: $\llbracket x = y \rrbracket \wedge \llbracket y = z \rrbracket \le
  \llbracket x = z \rrbracket$. -/
  eqVal_trans : ∀ x y z : M, eqVal x y ⊓ eqVal y z ≤ eqVal x z
  /-- Boolean truth value of each relation symbol $R \in L$. -/
  relVal : (R : L.Rel) → (L.arity R → M) → B
  /-- Substitution invariance along any existing GLB `b` of coordinatewise equalities. -/
  relVal_congr : ∀ (R : L.Rel) (x y : L.arity R → M) (b : B),
    IsGLB (Set.range fun i ↦ eqVal (x i) (y i)) b → b ⊓ relVal R x ≤ relVal R y
  /-- Interpretation of each constant symbol $c \in L$. -/
  constVal : L.Const → M

namespace WeakBVStructure

section Basic

variable {L : RelSignature.{u}} {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}
  [IsLtCompleteBA B lam] {M : Type w}

/-- View any `BVStructure` over a complete Boolean algebra `C` as a `WeakBVStructure`. -/
@[expose] def ofBVStructure {C : Type v} [CompleteBooleanAlgebra C] (lam : Cardinal.{u})
    (ℳ : BVStructure L C M) : WeakBVStructure L C lam M :=
  ⟨ℳ.nonempty, ℳ.eqVal, ℳ.eqVal_refl, ℳ.eqVal_symm, ℳ.eqVal_trans, ℳ.relVal,
    fun R x y _ hb ↦ (hb.unique isGLB_iInf) ▸ ℳ.relVal_congr R x y, ℳ.constVal⟩

/-- Equality truth values of `ofBVStructure lam ℳ` agree with `ℳ.eqVal`. -/
@[simp, grind =] theorem ofBVStructure_eqVal {C : Type v} [CompleteBooleanAlgebra C]
    (lam : Cardinal.{u}) (ℳ : BVStructure L C M) (x y : M) :
    (ofBVStructure lam ℳ).eqVal x y = ℳ.eqVal x y := rfl

/-- Relation truth values of `ofBVStructure lam ℳ` agree with `ℳ.relVal`. -/
@[simp, grind =] theorem ofBVStructure_relVal {C : Type v} [CompleteBooleanAlgebra C]
    (lam : Cardinal.{u}) (ℳ : BVStructure L C M) (R : L.Rel) (xs : L.arity R → M) :
    (ofBVStructure lam ℳ).relVal R xs = ℳ.relVal R xs := rfl

/-- Constant interpretations of `ofBVStructure lam ℳ` agree with `ℳ.constVal`. -/
@[simp, grind =] theorem ofBVStructure_constVal {C : Type v} [CompleteBooleanAlgebra C]
    (lam : Cardinal.{u}) (ℳ : BVStructure L C M) (c : L.Const) :
    (ofBVStructure lam ℳ).constVal c = ℳ.constVal c := rfl

/-- Relation congruence directly via `IsLtCompleteBA.glInf (hL R)` for a `lam`-signature. -/
theorem relVal_congr_glInf (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    (R : L.Rel) (x y : L.arity R → M) :
    IsLtCompleteBA.glInf (hL R) (fun i ↦ ℳ.eqVal (x i) (y i)) ⊓ ℳ.relVal R x ≤ ℳ.relVal R y :=
  ℳ.relVal_congr R x y _ (IsLtCompleteBA.isGLB_glInf (hL R) _)

/-- Canonical promotion of a `WeakBVStructure` for a relational `lam`-signature `L` to a
`BVStructure` over `Forcing.RegularOpenAlgebra (BPos B)` via `toRO B`. -/
@[expose] def toROBV (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam) :
    BVStructure L (Forcing.RegularOpenAlgebra (BPos B)) M where
  nonempty := ℳ.nonempty
  eqVal x y := toRO B (ℳ.eqVal x y)
  eqVal_refl x := by rw [ℳ.eqVal_refl, map_top]
  eqVal_symm x y := by rw [ℳ.eqVal_symm]
  eqVal_trans x y z := (map_inf (toRO B) _ _).symm.trans_le
    (OrderHomClass.mono (toRO B) (ℳ.eqVal_trans x y z))
  relVal R xs := toRO B (ℳ.relVal R xs)
  relVal_congr R x y := by
    rw [← toRO_glInf (hL R) (fun i ↦ ℳ.eqVal (x i) (y i)), ← map_inf]
    exact OrderHomClass.mono (toRO B) (ℳ.relVal_congr_glInf hL R x y)
  constVal := ℳ.constVal

/-- Equality truth values of `ℳ.toROBV hL` are `toRO B (ℳ.eqVal x y)`. -/
@[simp, grind =] theorem toROBV_eqVal (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    (x y : M) : (ℳ.toROBV hL).eqVal x y = toRO B (ℳ.eqVal x y) := rfl

/-- Relation truth values of `ℳ.toROBV hL` are `toRO B (ℳ.relVal R xs)`. -/
@[simp, grind =] theorem toROBV_relVal (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    (R : L.Rel) (xs : L.arity R → M) : (ℳ.toROBV hL).relVal R xs = toRO B (ℳ.relVal R xs) := rfl

/-- Constant interpretations of `ℳ.toROBV hL` agree with `ℳ.constVal`. -/
@[simp, grind =] theorem toROBV_constVal (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    (c : L.Const) : (ℳ.toROBV hL).constVal c = ℳ.constVal c := rfl

/-- Term evaluation in a `WeakBVStructure` under assignment `ρ : V → M`. -/
@[expose] def evalTerm (ℳ : WeakBVStructure L B lam M) {V : Type u} (ρ : V → M) :
    InfTerm L V → M
  | .var v => ρ v
  | .const c => ℳ.constVal c

/-- Term evaluation at a variable `.var v`. -/
@[simp, grind =] theorem evalTerm_var (ℳ : WeakBVStructure L B lam M) {V : Type u} (ρ : V → M)
    (v : V) : ℳ.evalTerm ρ (.var v) = ρ v := rfl

/-- Term evaluation at a constant `.const c`. -/
@[simp, grind =] theorem evalTerm_const (ℳ : WeakBVStructure L B lam M) {V : Type u} (ρ : V → M)
    (c : L.Const) : ℳ.evalTerm ρ (.const c) = ℳ.constVal c := rfl

/-- Term evaluation in `ℳ.toROBV hL` agrees with `ℳ.evalTerm`. -/
@[simp] theorem toROBV_evalTerm (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    {V : Type u} (ρ : V → M) (t : InfTerm L V) : (ℳ.toROBV hL).evalTerm ρ t = ℳ.evalTerm ρ t := by
  cases t <;> rfl

/-- The $\mathrm{RO}(B^+)$-valued truth value of an $\mathrm{L}_{\infty\infty}$-formula `φ` in a
`WeakBVStructure` `ℳ`. -/
@[expose] noncomputable def eval (ℳ : WeakBVStructure L B lam M) :
    ∀ {V : Type u}, InfFormula L V → (V → M) → Forcing.RegularOpenAlgebra (BPos B)
  | _, .equal t₁ t₂, ρ => toRO B (ℳ.eqVal (ℳ.evalTerm ρ t₁) (ℳ.evalTerm ρ t₂))
  | _, .rel R ts, ρ => toRO B (ℳ.relVal R (fun a ↦ ℳ.evalTerm ρ (ts a)))
  | _, .neg φ, ρ => (ℳ.eval φ ρ)ᶜ
  | _, .conj _ φs, ρ => ⨅ i, ℳ.eval (φs i) ρ
  | _, .disj _ φs, ρ => ⨆ i, ℳ.eval (φs i) ρ
  | _, .all B_ φ, ρ => ⨅ f : B_ → M, ℳ.eval φ (Sum.elim ρ f)
  | _, .ex B_ φ, ρ => ⨆ f : B_ → M, ℳ.eval φ (Sum.elim ρ f)

/-- The $\mathrm{RO}(B^+)$-valued truth value of an $\mathrm{L}_{\infty\infty}$-sentence in `ℳ`. -/
@[expose] noncomputable def evalSentence (ℳ : WeakBVStructure L B lam M) (φ : InfSentence L) :
    Forcing.RegularOpenAlgebra (BPos B) := ℳ.eval φ PEmpty.elim

/-- Definitional characterization of `evalSentence` via `PEmpty.elim`. -/
theorem evalSentence_def (ℳ : WeakBVStructure L B lam M) (φ : InfSentence L) :
    ℳ.evalSentence φ = ℳ.eval φ PEmpty.elim := rfl

/-- Truth value of an equality formula in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_equal (ℳ : WeakBVStructure L B lam M) {V : Type u}
    (t₁ t₂ : InfTerm L V) (ρ : V → M) :
    ℳ.eval (.equal t₁ t₂) ρ = toRO B (ℳ.eqVal (ℳ.evalTerm ρ t₁) (ℳ.evalTerm ρ t₂)) := rfl

/-- Truth value of a relational atomic formula in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_rel (ℳ : WeakBVStructure L B lam M) {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) (ρ : V → M) :
    ℳ.eval (.rel R ts) ρ = toRO B (ℳ.relVal R (fun a ↦ ℳ.evalTerm ρ (ts a))) := rfl

/-- Truth value of a negated formula in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_neg (ℳ : WeakBVStructure L B lam M) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) : ℳ.eval φ.neg ρ = (ℳ.eval φ ρ)ᶜ := rfl

/-- Truth value of an infinitary conjunction in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_conj (ℳ : WeakBVStructure L B lam M) {V I : Type u}
    (φs : I → InfFormula L V) (ρ : V → M) : ℳ.eval (.conj I φs) ρ = ⨅ i, ℳ.eval (φs i) ρ := rfl

/-- Truth value of an infinitary disjunction in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_disj (ℳ : WeakBVStructure L B lam M) {V I : Type u}
    (φs : I → InfFormula L V) (ρ : V → M) : ℳ.eval (.disj I φs) ρ = ⨆ i, ℳ.eval (φs i) ρ := rfl

/-- Truth value of a block universal quantification in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_all (ℳ : WeakBVStructure L B lam M) {V B_ : Type u}
    (φ : InfFormula L (V ⊕ B_)) (ρ : V → M) :
    ℳ.eval (.all B_ φ) ρ = ⨅ f : B_ → M, ℳ.eval φ (Sum.elim ρ f) := rfl

/-- Truth value of a block existential quantification in `WeakBVStructure.eval`. -/
@[simp, grind =] theorem eval_ex (ℳ : WeakBVStructure L B lam M) {V B_ : Type u}
    (φ : InfFormula L (V ⊕ B_)) (ρ : V → M) :
    ℳ.eval (.ex B_ φ) ρ = ⨆ f : B_ → M, ℳ.eval φ (Sum.elim ρ f) := rfl

/-- Formula evaluation in `ℳ.toROBV hL` coincides with `ℳ.eval`. -/
@[simp] theorem toROBV_eval (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) : (ℳ.toROBV hL).eval φ ρ = ℳ.eval φ ρ := by
  induction φ <;> simp [*]

/-- Sentence evaluation in `ℳ.toROBV hL` coincides with `ℳ.evalSentence`. -/
@[simp] theorem toROBV_evalSentence (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam)
    (φ : InfSentence L) : (ℳ.toROBV hL).evalSentence φ = ℳ.evalSentence φ :=
  ℳ.toROBV_eval hL φ PEmpty.elim

/-- On a complete Boolean algebra `C`, `toRO C` commutes with `BVStructure.eval`. -/
@[simp] theorem eval_ofBVStructure {C : Type v} [CompleteBooleanAlgebra C] (lam : Cardinal.{u})
    (ℳ : BVStructure L C M) {V : Type u} (φ : InfFormula L V) (ρ : V → M) :
    (ofBVStructure lam ℳ).eval φ ρ = toRO C (ℳ.eval φ ρ) := by
  have ht : ∀ {W : Type u} (σ : W → M) (t : InfTerm L W),
      (ofBVStructure lam ℳ).evalTerm σ t = ℳ.evalTerm σ t := fun _ t ↦ by cases t <;> rfl
  induction φ with
  | equal _ _ | rel _ _ => simp [ht]
  | neg _ ih => simp [ih]
  | conj _ _ ih =>
    rw [eval_conj, BVStructure.eval_conj, ← iInf_toRO_eq_of_isGLB isGLB_iInf]
    exact iInf_congr fun i ↦ ih i ρ
  | disj _ _ ih =>
    rw [eval_disj, BVStructure.eval_disj, ← iSup_toRO_eq_of_isLUB isLUB_iSup]
    exact iSup_congr fun i ↦ ih i ρ
  | all _ _ ih =>
    rw [eval_all, BVStructure.eval_all, ← iInf_toRO_eq_of_isGLB isGLB_iInf]
    exact iInf_congr fun f ↦ ih (Sum.elim ρ f)
  | ex _ _ ih =>
    rw [eval_ex, BVStructure.eval_ex, ← iSup_toRO_eq_of_isLUB isLUB_iSup]
    exact iSup_congr fun f ↦ ih (Sum.elim ρ f)

/-- **Infinitary Substitution Invariance in `< λ`-Complete Generality**: for any relational
`lam`-signature `L`, `ℳ : WeakBVStructure L B lam M`, `φ`, and `ρ, σ : V → M`,
$(\bigwedge_v \llbracket \rho(v) = \sigma(v) \rrbracket_{\mathrm{RO}(B^+)}) \wedge
\llbracket \phi[\rho] \rrbracket_{\mathrm{RO}(B^+)} \le
\llbracket \phi[\sigma] \rrbracket_{\mathrm{RO}(B^+)}$. -/
theorem eval_eq_congr_le (ℳ : WeakBVStructure L B lam M) (hL : L.IsLambdaSig lam) {V : Type u}
    (φ : InfFormula L V) (ρ σ : V → M) :
    (⨅ v : V, toRO B (ℳ.eqVal (ρ v) (σ v))) ⊓ ℳ.eval φ ρ ≤ ℳ.eval φ σ := by
  simpa only [toROBV_eval, toROBV_eqVal] using (ℳ.toROBV hL).eval_eq_congr_le φ ρ σ

/-! ### Well-behavedness and fullness for $\mathrm{L}_{\kappa\lambda'}$ -/

/-- A `B`-valued model `ℳ` is **well-behaved for $\mathrm{L}_{\kappa\lambda'}$** if every
$\mathrm{L}_{\kappa\lambda'}$-formula takes values in `Set.range (toRO B)`. -/
@[expose] def IsWellBehavedFor (ℳ : WeakBVStructure L B lam M) (κ lam' : Cardinal.{u}) : Prop :=
  ∀ {V : Type u} {φ : InfFormula L V}, φ.IsInL κ lam' → ∀ ρ : V → M,
    ℳ.eval φ ρ ∈ Set.range (toRO B)

/-- Unfolding characterization of `IsWellBehavedFor`. -/
theorem isWellBehavedFor_def (ℳ : WeakBVStructure L B lam M) (κ lam' : Cardinal.{u}) :
    ℳ.IsWellBehavedFor κ lam' ↔
      ∀ {V : Type u} {φ : InfFormula L V}, φ.IsInL κ lam' → ∀ ρ : V → M,
        ∃ b : B, toRO B b = ℳ.eval φ ρ := Iff.rfl

/-- Every complete-Boolean-algebra `BVStructure` viewed as a `WeakBVStructure` is well-behaved
for all `κ` and `lam'`. -/
theorem isWellBehavedFor_ofBVStructure {C : Type v} [CompleteBooleanAlgebra C]
    (lam κ lam' : Cardinal.{u}) (ℳ : BVStructure L C M) :
    (ofBVStructure lam ℳ).IsWellBehavedFor κ lam' :=
  fun _ ρ ↦ ⟨ℳ.eval _ ρ, (eval_ofBVStructure lam ℳ _ ρ).symm⟩

/-- Unique value `⟦φ[ρ]⟧_B : B` of `φ ∈ L_{κ, lam'}` in a well-behaved `WeakBVStructure`. -/
@[expose] noncomputable def evalB {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V : Type u} {φ : InfFormula L V}
    (hφ : φ.IsInL κ lam') (ρ : V → M) : B := (hwb hφ ρ).choose

/-- Embedding `evalB` via `toRO B` recovers `ℳ.eval`. -/
@[simp, grind =] theorem toRO_evalB {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V : Type u} {φ : InfFormula L V}
    (hφ : φ.IsInL κ lam') (ρ : V → M) : toRO B (ℳ.evalB hwb hφ ρ) = ℳ.eval φ ρ :=
  (hwb hφ ρ).choose_spec

/-- `evalB` on an equality formula agrees with `ℳ.eqVal`. -/
@[simp] theorem evalB_equal {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V : Type u} (t₁ t₂ : InfTerm L V) (ρ : V → M) :
    ℳ.evalB hwb (InfFormula.isInL_equal t₁ t₂) ρ =
      ℳ.eqVal (ℳ.evalTerm ρ t₁) (ℳ.evalTerm ρ t₂) := toRO_injective (ℳ.toRO_evalB hwb _ ρ)

/-- `evalB` on a relational atomic formula agrees with `ℳ.relVal`. -/
@[simp] theorem evalB_rel {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) (ρ : V → M) :
    ℳ.evalB hwb (InfFormula.isInL_rel R ts) ρ =
      ℳ.relVal R (fun a ↦ ℳ.evalTerm ρ (ts a)) := toRO_injective (ℳ.toRO_evalB hwb _ ρ)

/-- `evalB` commutes with negation on well-behaved formulas. -/
theorem evalB_neg_eq {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V : Type u} {φ : InfFormula L V}
    (hφ : φ.IsInL κ lam') (ρ : V → M) :
    ℳ.evalB hwb ((InfFormula.isInL_neg_iff φ).mpr hφ) ρ = (ℳ.evalB hwb hφ ρ)ᶜ :=
  toRO_injective (by rw [toRO_evalB, eval_neg, toRO_compl, toRO_evalB])

/-- `evalB` of a conjunction is the GLB of the `evalB` values of its conjuncts in `B`. -/
theorem isGLB_evalB_conj {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V I : Type u} {φs : I → InfFormula L V}
    (hφ : (InfFormula.conj I φs).IsInL κ lam') (ρ : V → M) :
    IsGLB (Set.range fun i ↦ ℳ.evalB hwb (hφ.2 i) ρ) (ℳ.evalB hwb hφ ρ) := by
  refine ⟨?_, fun _ hx ↦ toRO_le_iff.mp <| (toRO_evalB hwb hφ ρ).symm ▸
    le_iInf fun i ↦ (toRO_evalB hwb (hφ.2 i) ρ) ▸ toRO_le_iff.mpr (hx ⟨i, rfl⟩)⟩
  rintro _ ⟨i, rfl⟩
  rw [← toRO_le_iff, toRO_evalB, toRO_evalB, eval_conj]
  exact iInf_le (fun j ↦ ℳ.eval (φs j) ρ) i

/-- `evalB` of a disjunction is the LUB of the `evalB` values of its disjuncts in `B`. -/
theorem isLUB_evalB_disj {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (hwb : ℳ.IsWellBehavedFor κ lam') {V I : Type u} {φs : I → InfFormula L V}
    (hφ : (InfFormula.disj I φs).IsInL κ lam') (ρ : V → M) :
    IsLUB (Set.range fun i ↦ ℳ.evalB hwb (hφ.2 i) ρ) (ℳ.evalB hwb hφ ρ) := by
  refine ⟨?_, fun _ hx ↦ toRO_le_iff.mp <| (toRO_evalB hwb hφ ρ).symm ▸
    iSup_le fun i ↦ (toRO_evalB hwb (hφ.2 i) ρ) ▸ toRO_le_iff.mpr (hx ⟨i, rfl⟩)⟩
  rintro _ ⟨i, rfl⟩
  rw [← toRO_le_iff, toRO_evalB, toRO_evalB, eval_disj]
  exact le_iSup (fun j ↦ ℳ.eval (φs j) ρ) i

/-- A `WeakBVStructure` `ℳ` is **full for $\mathrm{L}_{\kappa\lambda'}$** if it is well-behaved for
$\mathrm{L}_{\kappa\lambda'}$ and every $\mathrm{L}_{\kappa\lambda'}$ existential formula attains
its truth value at a witnessing tuple in `M^B_`. -/
@[expose] def IsFullFor (ℳ : WeakBVStructure L B lam M) (κ lam' : Cardinal.{u}) : Prop :=
  ℳ.IsWellBehavedFor κ lam' ∧
    ∀ {V B_ : Type u} (φ : InfFormula L (V ⊕ B_)),
      (InfFormula.ex B_ φ).IsInL κ lam' → ∀ ρ : V → M,
        ∃ g : B_ → M, ℳ.eval (.ex B_ φ) ρ = ℳ.eval φ (Sum.elim ρ g)

/-- Definitional unfolding of `IsFullFor`. -/
theorem isFullFor_def (ℳ : WeakBVStructure L B lam M) (κ lam' : Cardinal.{u}) :
    ℳ.IsFullFor κ lam' =
      (ℳ.IsWellBehavedFor κ lam' ∧
        ∀ {V B_ : Type u} (φ : InfFormula L (V ⊕ B_)),
          (InfFormula.ex B_ φ).IsInL κ lam' → ∀ ρ : V → M,
            ∃ g : B_ → M, ℳ.eval (.ex B_ φ) ρ = ℳ.eval φ (Sum.elim ρ g)) := rfl

/-- Fullness for $\mathrm{L}_{\kappa\lambda'}$ entails well-behavedness for
$\mathrm{L}_{\kappa\lambda'}$. -/
theorem IsFullFor.isWellBehavedFor {ℳ : WeakBVStructure L B lam M} {κ lam' : Cardinal.{u}}
    (h : ℳ.IsFullFor κ lam') : ℳ.IsWellBehavedFor κ lam' := h.1

/-- If `B` is `< κ`-complete, existential witness attainment on $\mathrm{L}_{\kappa\lambda'}$
automatically implies `IsWellBehavedFor κ lam'` (and hence `IsFullFor κ lam'`). -/
theorem isFullFor_of_exists_witness {κ lam' : Cardinal.{u}} [IsLtCompleteBA B κ]
    {ℳ : WeakBVStructure L B lam M}
    (hex : ∀ {V B_ : Type u} (φ : InfFormula L (V ⊕ B_)),
      (InfFormula.ex B_ φ).IsInL κ lam' → ∀ ρ : V → M,
        ∃ g : B_ → M, ℳ.eval (.ex B_ φ) ρ = ℳ.eval φ (Sum.elim ρ g)) :
    ℳ.IsFullFor κ lam' := by
  have hwb : ∀ (α : Ordinal.{u}), ∀ {V : Type u} (φ : InfFormula L V),
      φ.structRank = α → φ.IsInL κ lam' → ∀ ρ : V → M, ℳ.eval φ ρ ∈ Set.range (toRO B) :=
    fun α ↦ WellFoundedLT.induction (motive := fun α ↦ ∀ {V : Type u} (φ : InfFormula L V),
      φ.structRank = α → φ.IsInL κ lam' → ∀ ρ : V → M, ℳ.eval φ ρ ∈ Set.range (toRO B)) α
      fun α ih {V} φ hα hφ ρ ↦ by
        subst hα
        induction φ with
        | equal _ _ | rel _ _ => exact ⟨_, rfl⟩
        | neg _ ihψ =>
          obtain ⟨b, hb⟩ := ihψ hφ ρ (fun β hβ {_} χ hχ ↦ ih β (by simpa using hβ) χ hχ)
          exact ⟨bᶜ, by rw [eval_neg, ← hb, toRO_compl]⟩
        | conj I φs _ =>
          choose b hb using fun i ↦ ih _ (InfFormula.structRank_lt_conj I φs i) _ rfl (hφ.2 i) ρ
          exact ⟨IsLtCompleteBA.glInf hφ.1 b, (toRO_glInf hφ.1 b).trans (iInf_congr hb)⟩
        | disj I φs _ =>
          choose b hb using fun i ↦ ih _ (InfFormula.structRank_lt_disj I φs i) _ rfl (hφ.2 i) ρ
          exact ⟨IsLtCompleteBA.glSup hφ.1 b, (toRO_glSup hφ.1 b).trans (iSup_congr hb)⟩
        | all B_ ψ _ =>
          obtain ⟨g, hg⟩ := hex ψ.neg ⟨hφ.1, hφ.2⟩ ρ
          obtain ⟨c, hc⟩ := ih _ (by rw [InfFormula.structRank_all]; exact Order.lt_succ _)
            ψ rfl hφ.2 (Sum.elim ρ g)
          have hc_eq : (ℳ.eval (.all B_ ψ) ρ)ᶜ = ℳ.eval (.ex B_ ψ.neg) ρ := by
            simp only [eval_all, eval_ex, eval_neg, compl_iInf]
          exact ⟨c, by
            rw [← compl_compl (ℳ.eval (.all B_ ψ) ρ), hc_eq, hg, eval_neg, ← hc, compl_compl]⟩
        | ex B_ ψ _ =>
          obtain ⟨g, hg⟩ := hex ψ hφ ρ
          obtain ⟨c, hc⟩ := ih _ (by rw [InfFormula.structRank_ex]; exact Order.lt_succ _)
            ψ rfl hφ.2 (Sum.elim ρ g)
          exact ⟨c, hc.trans hg.symm⟩
  exact ⟨fun hφ ρ ↦ hwb _ _ rfl hφ ρ, hex⟩

/-- For a complete-Boolean-algebra `BVStructure`, `WeakBVStructure.IsFullFor` coincides with
`BVStructure.IsFullFor`. -/
theorem isFullFor_ofBVStructure_iff {C : Type v} [CompleteBooleanAlgebra C]
    (lam κ lam' : Cardinal.{u}) (ℳ : BVStructure L C M) :
    (ofBVStructure lam ℳ).IsFullFor κ lam' ↔ ℳ.IsFullFor κ lam' :=
  ⟨fun h {_ _} φ hφ ρ ↦ let ⟨g, hg⟩ := h.2 φ hφ ρ
      ⟨g, toRO_eq_iff.mp ((eval_ofBVStructure lam ℳ _ ρ).symm.trans
        (hg.trans (eval_ofBVStructure lam ℳ _ _)))⟩,
    fun h ↦ ⟨isWellBehavedFor_ofBVStructure lam κ lam' ℳ, fun {_ _} φ hφ ρ ↦
      let ⟨g, hg⟩ := h φ hφ ρ; ⟨g, by rw [eval_ofBVStructure, eval_ofBVStructure, hg]⟩⟩⟩

end Basic

end WeakBVStructure

/-! ### `< μ`-complete filters on Boolean algebras, Tarski quotients, and Łoś's Theorem -/

/-- A filter `F : Order.PFilter D` on a Boolean algebra `D` is **`< μ`-complete** if every
`< μ`-sized family in `F` admits a greatest lower bound in `D` belonging to `F`. -/
@[expose] def IsLtCompleteBAFilter {D : Type v} [BooleanAlgebra D]
    (F : Order.PFilter D) (μ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), #I < μ → ∀ (f : I → D), (∀ i, f i ∈ F) → ∃ b ∈ F, IsGLB (Set.range f) b

/-- Definitional unfolding of `IsLtCompleteBAFilter`. -/
theorem isLtCompleteBAFilter_def {D : Type v} [BooleanAlgebra D]
    (F : Order.PFilter D) (μ : Cardinal.{u}) :
    IsLtCompleteBAFilter F μ =
      ∀ (I : Type u), #I < μ → ∀ (f : I → D), (∀ i, f i ∈ F) →
        ∃ b ∈ F, IsGLB (Set.range f) b := rfl

/-- Over a `< μ`-complete Boolean algebra `D`, `< μ`-completeness of `F` is closure under
`glInf`. -/
theorem isLtCompleteBAFilter_iff_glInf {D : Type v} [BooleanAlgebra D]
    {μ : Cardinal.{u}} [IsLtCompleteBA D μ] {F : Order.PFilter D} :
    IsLtCompleteBAFilter F μ ↔
      ∀ (I : Type u) (hI : #I < μ) (f : I → D), (∀ i, f i ∈ F) →
        IsLtCompleteBA.glInf hI f ∈ F :=
  ⟨fun h I hI f hf ↦ let ⟨_, hbF, hb⟩ := h I hI f hf
      (hb.unique (IsLtCompleteBA.isGLB_glInf hI f)) ▸ hbF,
    fun h I hI f hf ↦ ⟨IsLtCompleteBA.glInf hI f, h I hI f hf, IsLtCompleteBA.isGLB_glInf hI f⟩⟩

/-- On a complete Boolean algebra `C`, `IsLtCompleteBAFilter` agrees with
`BVStructure.IsLtCompleteFilter`. -/
theorem isLtCompleteBAFilter_iff_isLtCompleteFilter {C : Type v}
    [CompleteBooleanAlgebra C] {F : Order.PFilter C} {μ : Cardinal.{u}} :
    IsLtCompleteBAFilter F μ ↔ BVStructure.IsLtCompleteFilter F μ := by
  rw [BVStructure.isLtCompleteFilter_def]
  exact ⟨fun h I hI f hf ↦ let ⟨_, hbF, hb⟩ := h I hI f hf; (hb.unique isGLB_iInf) ▸ hbF,
    fun h I hI f hf ↦ ⟨⨅ i, f i, h I hI f hf, isGLB_iInf⟩⟩

/-- Monotonicity of `IsLtCompleteBAFilter` in the cardinal bound. -/
theorem IsLtCompleteBAFilter.mono {D : Type v} [BooleanAlgebra D]
    {F : Order.PFilter D} {μ₁ μ₂ : Cardinal.{u}} (h : IsLtCompleteBAFilter F μ₂)
    (hle : μ₁ ≤ μ₂) : IsLtCompleteBAFilter F μ₁ := fun I hI ↦ h I (hI.trans_le hle)

/-- A `< μ`-complete filter contains any existing GLB of a `< μ`-sized family of its members. -/
theorem IsLtCompleteBAFilter.mem_of_isGLB {D : Type v} [BooleanAlgebra D]
    {F : Order.PFilter D} {μ : Cardinal.{u}} (hF : IsLtCompleteBAFilter F μ)
    {I : Type u} (hI : #I < μ) {f : I → D} (hf : ∀ i, f i ∈ F) {b : D}
    (hb : IsGLB (Set.range f) b) : b ∈ F :=
  let ⟨_, hb'F, hb'⟩ := hF I hI f hf; (hb.unique hb') ▸ hb'F

/-- A `< μ`-complete ultrafilter on `D` splits any existing LUB of a `< μ`-sized family. -/
theorem IsLtCompleteBAFilter.exists_mem_of_isLUB_mem {D : Type v}
    [BooleanAlgebra D] {U : Order.PFilter D} {μ : Cardinal.{u}}
    (hUcomp : IsLtCompleteBAFilter U μ) (hU : U.IsPrime) {I : Type u} (hI : #I < μ)
    {f : I → D} {b : D} (hb : IsLUB (Set.range f) b) (hbU : b ∈ U) : ∃ i : I, f i ∈ U := by
  by_contra hall
  push Not at hall
  have hc : ∀ i, (f i)ᶜ ∈ U := fun i ↦ hU.compl_mem_iff_notMem.mpr (hall i)
  exact hU.compl_mem_iff_notMem.mp
    (hUcomp.mem_of_isGLB hI hc (isGLB_compl_of_isLUB hb)) hbU

/-- Every filter on any Boolean algebra is `< ℵ₀`-complete. -/
theorem isLtCompleteBAFilter_aleph0 {D : Type v} [BooleanAlgebra D]
    (F : Order.PFilter D) : IsLtCompleteBAFilter F Cardinal.aleph0 := by
  rw [isLtCompleteBAFilter_iff_glInf]
  intro I hI f hf
  classical
  have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  cases nonempty_fintype I
  rw [(IsLtCompleteBA.isGLB_glInf hI f).unique (isGLB_range_finset_inf f)]
  refine Finset.induction_on (Finset.univ : Finset I) ?_ fun a s _ ih ↦ ?_
  · rw [Finset.inf_empty]; exact F.top_mem
  · rw [Finset.inf_insert]; exact F.inf_mem (hf a) ih

namespace WeakBVStructure

section FilterAndLos

variable {L : RelSignature.{u}} {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}
  [IsLtCompleteBA B lam] {M : Type w}

/-- Equivalence relation `x ≡_F y ↔ ⟦x = y⟧_B ∈ F` on `M` induced by a filter `F` on `B`. -/
@[expose] def filterSetoid (ℳ : WeakBVStructure L B lam M) (F : Order.PFilter B) : Setoid M :=
  ⟨fun x y ↦ ℳ.eqVal x y ∈ F,
    ⟨fun x ↦ by rw [ℳ.eqVal_refl]; exact F.top_mem, fun h ↦ by rwa [ℳ.eqVal_symm],
      fun h₁ h₂ ↦ F.mem_of_le (ℳ.eqVal_trans _ _ _) (F.inf_mem h₁ h₂)⟩⟩

/-- The quotient carrier `M / F`. -/
abbrev QuotientCarrier (ℳ : WeakBVStructure L B lam M) (F : Order.PFilter B) : Type w :=
  Quotient (ℳ.filterSetoid F)

/-- The **quotient Tarski structure** `ℳ / F` of a `WeakBVStructure` `ℳ` by a filter `F` on `B`. -/
@[expose] noncomputable def quotient (ℳ : WeakBVStructure L B lam M) (F : Order.PFilter B) :
    TarskiStructure L (ℳ.QuotientCarrier F) :=
  ⟨let ⟨m⟩ := ℳ.nonempty; ⟨Quotient.mk (ℳ.filterSetoid F) m⟩,
    fun R qs ↦ ℳ.relVal R (fun i ↦ Quotient.out (qs i)) ∈ F,
    fun c ↦ Quotient.mk (ℳ.filterSetoid F) (ℳ.constVal c)⟩

/-- Membership in `(ℳ.quotient F).relMap R` is independent of representatives when `L` is a
relational `lam`-signature and `F` is `< lam`-complete. -/
theorem quotient_relMap_mk (ℳ : WeakBVStructure L B lam M) (F : Order.PFilter B)
    (hL : L.IsLambdaSig lam) (hF : IsLtCompleteBAFilter F lam) (R : L.Rel)
    (xs : L.arity R → M) :
    (ℳ.quotient F).relMap R (fun i ↦ Quotient.mk (ℳ.filterSetoid F) (xs i)) ↔
      ℳ.relVal R xs ∈ F := by
  change ℳ.relVal R (fun i ↦ Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) ∈ F ↔ _
  have hrel : ∀ i, ℳ.eqVal (Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) (xs i) ∈ F :=
    fun i ↦ Quotient.exact (Quotient.out_eq (Quotient.mk (ℳ.filterSetoid F) (xs i)))
  have hrel' : ∀ i, ℳ.eqVal (xs i) (Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) ∈ F :=
    fun i ↦ by rw [ℳ.eqVal_symm]; exact hrel i
  exact ⟨fun h ↦ F.mem_of_le (ℳ.relVal_congr_glInf hL R _ xs)
      (F.inf_mem (isLtCompleteBAFilter_iff_glInf.mp hF _ (hL R) _ hrel) h),
    fun h ↦ F.mem_of_le (ℳ.relVal_congr_glInf hL R xs _)
      (F.inf_mem (isLtCompleteBAFilter_iff_glInf.mp hF _ (hL R) _ hrel') h)⟩

private lemma quotient_evalTerm_mk (ℳ : WeakBVStructure L B lam M) (F : Order.PFilter B)
    {V : Type u} (ρ : V → M) (t : InfTerm L V) :
    (ℳ.quotient F).evalTerm (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (ρ v)) t =
      Quotient.mk (ℳ.filterSetoid F) (ℳ.evalTerm ρ t) := by cases t <;> rfl

/-- **Łoś's Theorem in `< λ`-Complete Generality**: if `L` is a relational `lam`-signature,
`ℳ` is an $\mathrm{L}_{\kappa\lambda}$-full `WeakBVStructure` over a `< lam`-complete Boolean
algebra `B`, and `U` is a `< max κ lam`-complete ultrafilter on `B`, then
`ℳ / U ⊨ φ([ρ]_U) ↔ ⟦φ(ρ)⟧_B ∈ U` for every $\mathrm{L}_{\kappa\lambda}$-formula `φ`. -/
theorem los_iff (ℳ : WeakBVStructure L B lam M) {κ : Cardinal.{u}} (hL : L.IsLambdaSig lam)
    (hfull : ℳ.IsFullFor κ lam) {U : Order.PFilter B} (hU : U.IsPrime)
    (hUcomp : IsLtCompleteBAFilter U (max κ lam))
    {V : Type u} {φ : InfFormula L V} (hφ : φ.IsInL κ lam) (ρ : V → M) :
    (ℳ.quotient U).Realize φ (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) ↔
      ℳ.evalB hfull.isWellBehavedFor hφ ρ ∈ U := by
  let hUlam : IsLtCompleteBAFilter U lam := hUcomp.mono (le_max_right κ lam)
  let hUkap : IsLtCompleteBAFilter U κ := hUcomp.mono (le_max_left κ lam)
  induction φ with
  | equal t₁ t₂ =>
    change (ℳ.quotient U).evalTerm _ t₁ = (ℳ.quotient U).evalTerm _ t₂ ↔ _
    rw [quotient_evalTerm_mk, quotient_evalTerm_mk, evalB_equal]
    exact ⟨Quotient.exact, fun h ↦ Quotient.sound (s := ℳ.filterSetoid U) h⟩
  | rel R ts =>
    change (ℳ.quotient U).relMap R (fun a ↦ (ℳ.quotient U).evalTerm _ (ts a)) ↔ _
    simp only [quotient_evalTerm_mk, evalB_rel]
    exact ℳ.quotient_relMap_mk U hL hUlam R _
  | neg ψ ih =>
    have hψ : ψ.IsInL κ lam := (InfFormula.isInL_neg_iff ψ).mp hφ
    exact (not_congr (ih hψ ρ)).trans
      ((evalB_neg_eq hfull.isWellBehavedFor hψ ρ).symm ▸ hU.compl_mem_iff_notMem.symm)
  | conj I φs ih =>
    have hglb := ℳ.isGLB_evalB_conj hfull.isWellBehavedFor hφ ρ
    exact ⟨fun h ↦ hUkap.mem_of_isGLB hφ.1 (fun i ↦ (ih i (hφ.2 i) ρ).mp (h i)) hglb,
      fun h i ↦ (ih i (hφ.2 i) ρ).mpr (U.mem_of_le (hglb.1 ⟨i, rfl⟩) h)⟩
  | disj I φs ih =>
    have hlub := ℳ.isLUB_evalB_disj hfull.isWellBehavedFor hφ ρ
    refine ⟨fun ⟨i, hi⟩ ↦ U.mem_of_le (hlub.1 ⟨i, rfl⟩) ((ih i (hφ.2 i) ρ).mp hi), fun h ↦ ?_⟩
    obtain ⟨i, hi⟩ := hUkap.exists_mem_of_isLUB_mem hU hφ.1 hlub h
    exact ⟨i, (ih i (hφ.2 i) ρ).mpr hi⟩
  | all B_ ψ ih =>
    refine ⟨fun hall ↦ ?_, fun h f ↦ ?_⟩
    · obtain ⟨g, hg⟩ := hfull.2 ψ.neg ⟨hφ.1, hφ.2⟩ ρ
      by_contra hnot
      have hc : (ℳ.evalB hfull.isWellBehavedFor hφ ρ)ᶜ ∈ U := hU.compl_mem_iff_notMem.mpr hnot
      have heq_b : (ℳ.evalB hfull.isWellBehavedFor hφ ρ)ᶜ =
          (ℳ.evalB hfull.isWellBehavedFor hφ.2 (Sum.elim ρ g))ᶜ := toRO_injective <| by
        rw [toRO_compl, toRO_compl, toRO_evalB, toRO_evalB, eval_all, compl_iInf]
        exact hg.trans (eval_neg _ _ _)
      rw [heq_b] at hc
      have hreal := (sum_elim_mk_mk (ℳ.filterSetoid U) ρ g) ▸
        hall (fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b))
      exact hU.compl_mem_iff_notMem.mp hc ((ih hφ.2 (Sum.elim ρ g)).mp hreal)
    · have hle : ℳ.evalB hfull.isWellBehavedFor hφ ρ ≤
          ℳ.evalB hfull.isWellBehavedFor hφ.2 (Sum.elim ρ fun b ↦ Quotient.out (f b)) := by
        rw [← toRO_le_iff, toRO_evalB, toRO_evalB, eval_all]
        exact iInf_le (fun f' : B_ → M ↦ ℳ.eval ψ (Sum.elim ρ f')) _
      exact (sum_elim_mk_out (ℳ.filterSetoid U) ρ f).symm ▸ (ih hφ.2 _).mpr (U.mem_of_le hle h)
  | ex B_ ψ ih =>
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [sum_elim_mk_out (ℳ.filterSetoid U) ρ f] at hf
      have hle : ℳ.evalB hfull.isWellBehavedFor hφ.2 (Sum.elim ρ fun b ↦ Quotient.out (f b)) ≤
          ℳ.evalB hfull.isWellBehavedFor hφ ρ := by
        rw [← toRO_le_iff, toRO_evalB, toRO_evalB, eval_ex]
        exact le_iSup (fun f' : B_ → M ↦ ℳ.eval ψ (Sum.elim ρ f')) _
      exact U.mem_of_le hle ((ih hφ.2 _).mp hf)
    · obtain ⟨g, hg⟩ := hfull.2 ψ hφ ρ
      have heq_b : ℳ.evalB hfull.isWellBehavedFor hφ ρ =
          ℳ.evalB hfull.isWellBehavedFor hφ.2 (Sum.elim ρ g) :=
        toRO_injective (by rw [toRO_evalB, toRO_evalB, hg])
      rw [heq_b] at h
      exact ⟨fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b),
        (sum_elim_mk_mk (ℳ.filterSetoid U) ρ g).symm ▸ (ih hφ.2 (Sum.elim ρ g)).mpr h⟩

end FilterAndLos

end WeakBVStructure

end InfinitaryLogic

/-! ### `< λ`-complete ideals, `< λ`-complete Boolean quotients, and `BVStructure.quotientBV` -/

namespace Order.Ideal

section LtCompleteQuotient

/-- An order ideal `I : Order.Ideal B` on a Boolean algebra `B` is **`< lam`-complete** if every
`< lam`-sized family in `I` admits a least upper bound in `B` belonging to `I`. -/
class IsLtCompleteIdeal {B : Type v} [BooleanAlgebra B] (I : Order.Ideal B)
    (lam : Cardinal.{u}) : Prop where
  /-- Every `< lam`-sized family in `I` admits a least upper bound belonging to `I`. -/
  exists_isLUB_mem : ∀ {J : Type u}, #J < lam → ∀ f : J → B, (∀ j, f j ∈ I) →
    ∃ b ∈ I, IsLUB (Set.range f) b

/-- Unfolding characterization of `Order.Ideal.IsLtCompleteIdeal`. -/
theorem isLtCompleteIdeal_def {B : Type v} [BooleanAlgebra B] (I : Order.Ideal B)
    (lam : Cardinal.{u}) :
    IsLtCompleteIdeal I lam ↔
      ∀ (J : Type u), #J < lam → ∀ f : J → B, (∀ j, f j ∈ I) →
        ∃ b ∈ I, IsLUB (Set.range f) b :=
  ⟨fun h _ hJ f hf ↦ h.exists_isLUB_mem hJ f hf, fun h ↦ ⟨fun hJ f hf ↦ h _ hJ f hf⟩⟩

/-- A `< lam`-complete ideal contains any existing LUB of a `< lam`-sized family of its members. -/
theorem IsLtCompleteIdeal.mem_of_isLUB {B : Type v} [BooleanAlgebra B] {I : Order.Ideal B}
    {lam : Cardinal.{u}} {J : Type u} (hJ : #J < lam) {f : J → B} (hf : ∀ j, f j ∈ I)
    {b : B} (hb : IsLUB (Set.range f) b) [hI : IsLtCompleteIdeal I lam] : b ∈ I :=
  let ⟨_, hb'I, hb'⟩ := hI.exists_isLUB_mem hJ f hf; (hb.unique hb') ▸ hb'I

/-- Projection `I.mkBooleanQuotient` preserves `< lam`-ary greatest lower bounds when both `B` and
`I` are `< lam`-complete. -/
theorem isGLB_range_mkBooleanQuotient {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}
    [InfinitaryLogic.IsLtCompleteBA B lam] (I : Order.Ideal B) [IsLtCompleteIdeal I lam]
    {J : Type u} (hJ : #J < lam) (g : J → B) :
    IsGLB (Set.range fun j ↦ I.mkBooleanQuotient (g j))
      (I.mkBooleanQuotient (InfinitaryLogic.IsLtCompleteBA.glInf hJ g)) := by
  refine ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ OrderHomClass.mono I.mkBooleanQuotient
    (InfinitaryLogic.IsLtCompleteBA.glInf_le hJ g j), fun q hq ↦ ?_⟩
  induction q using BooleanQuotient.ind with | h x =>
  rw [mkBooleanQuotient_le_iff]
  have hj : ∀ j, x \ g j ∈ I := fun j ↦ mkBooleanQuotient_le_iff.mp (hq ⟨j, rfl⟩)
  refine IsLtCompleteIdeal.mem_of_isLUB hJ hj
    ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ sdiff_le_sdiff_left (InfinitaryLogic.IsLtCompleteBA.glInf_le hJ g j),
      fun u hu ↦ ?_⟩
  have hle_g : ∀ j, x ⊓ uᶜ ≤ g j := fun j ↦ by
    have huj : x ⊓ (g j)ᶜ ≤ u := by rw [← sdiff_eq]; exact hu ⟨j, rfl⟩
    calc x ⊓ uᶜ ≤ x ⊓ (x ⊓ (g j)ᶜ)ᶜ := inf_le_inf_left x (compl_le_compl huj)
      _ = g j ⊓ x := by rw [compl_inf, compl_compl, inf_sup_left, inf_compl_eq_bot, bot_sup_eq,
          inf_comm]
      _ ≤ g j := inf_le_left
  have hgl := InfinitaryLogic.IsLtCompleteBA.le_glInf (hI := hJ) hle_g
  rw [sdiff_eq, ← compl_compl u, le_compl_iff_disjoint_right, disjoint_iff, ← le_bot_iff]
  calc x ⊓ (InfinitaryLogic.IsLtCompleteBA.glInf hJ g)ᶜ ⊓ uᶜ
      = (x ⊓ uᶜ) ⊓ (InfinitaryLogic.IsLtCompleteBA.glInf hJ g)ᶜ := by ac_rfl
    _ ≤ _ ⊓ (InfinitaryLogic.IsLtCompleteBA.glInf hJ g)ᶜ := inf_le_inf_right _ hgl
    _ = ⊥ := inf_compl_eq_bot

/-- **Quotient `< lam`-Completeness**: if `B` is `< lam`-complete and `I : Order.Ideal B` is a
`< lam`-complete ideal, then `I.BooleanQuotient` is `< lam`-complete. -/
instance instIsLtCompleteBABooleanQuotient {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}
    [InfinitaryLogic.IsLtCompleteBA B lam] (I : Order.Ideal B) [IsLtCompleteIdeal I lam] :
    InfinitaryLogic.IsLtCompleteBA I.BooleanQuotient lam where
  exists_isGLB {_} hJ f := by
    choose g hg using fun j ↦ I.mkBooleanQuotient_surjective (f j)
    exact ⟨I.mkBooleanQuotient (InfinitaryLogic.IsLtCompleteBA.glInf hJ g),
      (funext hg) ▸ isGLB_range_mkBooleanQuotient I hJ g⟩

/-- Over a complete Boolean algebra `B`, `I.mkBooleanQuotient` preserves `< lam`-ary `iInf`
whenever `I` is `< lam`-complete. -/
theorem isGLB_range_mkBooleanQuotient_iInf {B : Type v} [CompleteBooleanAlgebra B]
    {lam : Cardinal.{u}} (I : Order.Ideal B) [IsLtCompleteIdeal I lam] {J : Type u}
    (hJ : #J < lam) (g : J → B) :
    IsGLB (Set.range fun j ↦ I.mkBooleanQuotient (g j)) (I.mkBooleanQuotient (⨅ j, g j)) :=
  ((InfinitaryLogic.IsLtCompleteBA.isGLB_glInf hJ g).unique isGLB_iInf) ▸
    isGLB_range_mkBooleanQuotient I hJ g

/-- Over a complete Boolean algebra `B`, `I.mkBooleanQuotient` preserves `< lam`-ary `iSup`
whenever `I` is `< lam`-complete. -/
theorem isLUB_range_mkBooleanQuotient_iSup {B : Type v} [CompleteBooleanAlgebra B]
    {lam : Cardinal.{u}} (I : Order.Ideal B) [IsLtCompleteIdeal I lam] {J : Type u}
    (hJ : #J < lam) (g : J → B) :
    IsLUB (Set.range fun j ↦ I.mkBooleanQuotient (g j)) (I.mkBooleanQuotient (⨆ j, g j)) := by
  have hglb := isGLB_range_mkBooleanQuotient_iInf (lam := lam) I hJ (fun j ↦ (g j)ᶜ)
  refine ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ OrderHomClass.mono I.mkBooleanQuotient (le_iSup g j), fun u hu ↦ ?_⟩
  have hc : uᶜ ≤ I.mkBooleanQuotient (⨅ j, (g j)ᶜ) := hglb.2 fun _ ⟨j, hj⟩ ↦
    hj ▸ (compl_le_compl (hu ⟨j, rfl⟩)).trans_eq (map_compl' I.mkBooleanQuotient (g j))
  rwa [← compl_iSup, map_compl' I.mkBooleanQuotient, compl_le_compl_iff_le] at hc

end LtCompleteQuotient

end Order.Ideal

namespace InfinitaryLogic

section DualQuotient

/-- If `B` is `< lam`-complete, so is its order dual `Bᵒᵈ`. -/
instance instIsLtCompleteBAOrderDual {B : Type v} [BooleanAlgebra B] {lam : Cardinal.{u}}
    [IsLtCompleteBA B lam] : IsLtCompleteBA Bᵒᵈ lam where
  exists_isGLB {_} hI f :=
    let ⟨b, hb⟩ := IsLtCompleteBA.exists_isLUB (B := B) hI (fun i ↦ OrderDual.ofDual (f i))
    ⟨OrderDual.toDual b, ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ hb.1 ⟨i, rfl⟩,
      fun _ hx ↦ hb.2 fun _ ⟨i, hi⟩ ↦ hi ▸ hx ⟨i, rfl⟩⟩⟩

/-- If `F : Order.PFilter B` is `< lam`-complete, `F.dual : Order.Ideal Bᵒᵈ` is `< lam`-complete. -/
theorem IsLtCompleteBAFilter.isLtCompleteIdeal_dual {B : Type v} [BooleanAlgebra B]
    {lam : Cardinal.{u}} {F : Order.PFilter B} (hF : IsLtCompleteBAFilter F lam) :
    Order.Ideal.IsLtCompleteIdeal F.dual lam where
  exists_isLUB_mem {_} hJ f hf :=
    let ⟨b, hbF, hb⟩ := hF _ hJ (fun j ↦ OrderDual.ofDual (f j)) hf
    ⟨OrderDual.toDual b, hbF, ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ hb.1 ⟨j, rfl⟩,
      fun _ hx ↦ hb.2 fun _ ⟨j, hj⟩ ↦ hj ▸ hx ⟨j, rfl⟩⟩⟩

end DualQuotient

end InfinitaryLogic

namespace Order.PFilter

section DualQuotient

/-- Canonical surjective bounded lattice homomorphism `π_F : B → F.dual.BooleanQuotient` sending
`b : B` to `[toDual bᶜ]_{F.dual}` (`π_F b = ⊤ ↔ b ∈ F`, `π_F a ≤ π_F b ↔ a ⇨ b ∈ F`). -/
@[expose] def mkDualBooleanQuotient {B : Type v} [BooleanAlgebra B]
    (F : Order.PFilter B) : BoundedLatticeHom B F.dual.BooleanQuotient where
  toFun b := F.dual.mkBooleanQuotient (OrderDual.toDual bᶜ)
  map_top' := by
    change F.dual.mkBooleanQuotient (OrderDual.toDual (⊤ : B)ᶜ) = ⊤
    rw [compl_top]; rfl
  map_bot' := by
    change F.dual.mkBooleanQuotient (OrderDual.toDual (⊥ : B)ᶜ) = ⊥
    rw [compl_bot]; rfl
  map_sup' a b := by rw [compl_sup, ← map_sup]; rfl
  map_inf' a b := by rw [compl_inf, ← map_inf]; rfl

/-- Characterization of elements mapped to `⊤` under `mkDualBooleanQuotient`. -/
@[simp, grind =] theorem mkDualBooleanQuotient_eq_top_iff {B : Type v}
    [BooleanAlgebra B] {F : Order.PFilter B} {x : B} : F.mkDualBooleanQuotient x = ⊤ ↔ x ∈ F := by
  change F.dual.mkBooleanQuotient (OrderDual.toDual xᶜ) = ⊤ ↔ x ∈ F
  rw [Order.Ideal.mkBooleanQuotient_eq_top_iff]
  exact (compl_compl x).symm ▸ Iff.rfl

/-- Order characterization in the dual Boolean quotient `F.dual.BooleanQuotient`. -/
theorem mkDualBooleanQuotient_le_iff {B : Type v} [BooleanAlgebra B]
    {F : Order.PFilter B} {x y : B} :
    F.mkDualBooleanQuotient x ≤ F.mkDualBooleanQuotient y ↔ x ⇨ y ∈ F := by
  change F.dual.mkBooleanQuotient (OrderDual.toDual xᶜ) ≤
    F.dual.mkBooleanQuotient (OrderDual.toDual yᶜ) ↔ x ⇨ y ∈ F
  rw [Order.Ideal.mkBooleanQuotient_le_iff]
  have hs : OrderDual.ofDual (OrderDual.toDual xᶜ \ OrderDual.toDual yᶜ) = x ⇨ y := by
    rw [sdiff_eq]
    change xᶜ ⊔ yᶜᶜ = x ⇨ y
    rw [compl_compl, himp_eq, sup_comm]
  exact hs ▸ Iff.rfl

/-- Equality characterization in the dual Boolean quotient `F.dual.BooleanQuotient`. -/
theorem mkDualBooleanQuotient_eq_iff {B : Type v} [BooleanAlgebra B]
    {F : Order.PFilter B} {x y : B} :
    F.mkDualBooleanQuotient x = F.mkDualBooleanQuotient y ↔ (x ⇨ y) ⊓ (y ⇨ x) ∈ F := by
  rw [le_antisymm_iff, F.mkDualBooleanQuotient_le_iff, F.mkDualBooleanQuotient_le_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ F.inf_mem h₁ h₂,
    fun h ↦ ⟨F.mem_of_le inf_le_left h, F.mem_of_le inf_le_right h⟩⟩

/-- Over a complete Boolean algebra `B`, `F.mkDualBooleanQuotient` preserves `< lam`-ary `iInf`
whenever `F.dual` is `< lam`-complete. -/
theorem isGLB_range_mkDualBooleanQuotient_iInf {B : Type v}
    [CompleteBooleanAlgebra B] {lam : Cardinal.{u}} (F : Order.PFilter B)
    [Order.Ideal.IsLtCompleteIdeal F.dual lam] {J : Type u} (hJ : #J < lam) (g : J → B) :
    IsGLB (Set.range fun j ↦ F.mkDualBooleanQuotient (g j))
      (F.mkDualBooleanQuotient (⨅ j, g j)) := by
  have hglb := Order.Ideal.isGLB_range_mkBooleanQuotient_iInf (B := Bᵒᵈ) (lam := lam) F.dual hJ
    (fun j ↦ OrderDual.toDual (g j)ᶜ)
  have heq : OrderDual.toDual (⨅ j, g j)ᶜ = ⨅ j, OrderDual.toDual (g j)ᶜ := by rw [compl_iInf]; rfl
  change IsGLB (Set.range fun j ↦ F.dual.mkBooleanQuotient (OrderDual.toDual (g j)ᶜ))
    (F.dual.mkBooleanQuotient (OrderDual.toDual (⨅ j, g j)ᶜ))
  rwa [heq]

/-- Over a complete Boolean algebra `B`, `F.mkDualBooleanQuotient` preserves `< lam`-ary `iSup`
whenever `F.dual` is `< lam`-complete. -/
theorem isLUB_range_mkDualBooleanQuotient_iSup {B : Type v}
    [CompleteBooleanAlgebra B] {lam : Cardinal.{u}} (F : Order.PFilter B)
    [Order.Ideal.IsLtCompleteIdeal F.dual lam] {J : Type u} (hJ : #J < lam) (g : J → B) :
    IsLUB (Set.range fun j ↦ F.mkDualBooleanQuotient (g j))
      (F.mkDualBooleanQuotient (⨆ j, g j)) := by
  have hlub := Order.Ideal.isLUB_range_mkBooleanQuotient_iSup (B := Bᵒᵈ) (lam := lam) F.dual hJ
    (fun j ↦ OrderDual.toDual (g j)ᶜ)
  have heq : OrderDual.toDual (⨆ j, g j)ᶜ = ⨆ j, OrderDual.toDual (g j)ᶜ := by rw [compl_iSup]; rfl
  change IsLUB (Set.range fun j ↦ F.dual.mkBooleanQuotient (OrderDual.toDual (g j)ᶜ))
    (F.dual.mkBooleanQuotient (OrderDual.toDual (⨆ j, g j)ᶜ))
  rwa [heq]

end DualQuotient

end Order.PFilter

namespace InfinitaryLogic

namespace BVStructure

section QuotientBV

variable {L : RelSignature.{u}} {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}

/-- If `F : Order.PFilter B` is `< lam`-complete, `F.dual : Order.Ideal Bᵒᵈ` is `< lam`-complete. -/
theorem IsLtCompleteFilter.isLtCompleteIdeal_dual {F : Order.PFilter B}
    {lam : Cardinal.{u}} (hF : IsLtCompleteFilter F lam) :
    Order.Ideal.IsLtCompleteIdeal F.dual lam :=
  (isLtCompleteBAFilter_iff_isLtCompleteFilter.mpr hF).isLtCompleteIdeal_dual

/-- Monotonicity of `BVStructure.IsLtCompleteFilter` in the cardinal bound. -/
theorem IsLtCompleteFilter.mono {F : Order.PFilter B} {lam₁ lam₂ : Cardinal.{u}}
    (hF : IsLtCompleteFilter F lam₂) (hle : lam₁ ≤ lam₂) : IsLtCompleteFilter F lam₁ :=
  fun I hI ↦ hF I (hI.trans_le hle)

/-- Congruence of equality truth values under `F.mkDualBooleanQuotient` modulo `F`. -/
theorem mkDualBooleanQuotient_eqVal_congr (ℳ : BVStructure L B M) (F : Order.PFilter B)
    {x₁ x₂ y₁ y₂ : M} (hx : ℳ.eqVal x₁ x₂ ∈ F) (hy : ℳ.eqVal y₁ y₂ ∈ F) :
    F.mkDualBooleanQuotient (ℳ.eqVal x₁ y₁) = F.mkDualBooleanQuotient (ℳ.eqVal x₂ y₂) := by
  rw [Order.PFilter.mkDualBooleanQuotient_eq_iff]
  have hdir : ∀ {a₁ a₂ b₁ b₂ : M},
      (ℳ.eqVal a₁ a₂ ⊓ ℳ.eqVal b₁ b₂) ⊓ ℳ.eqVal a₁ b₁ ≤ ℳ.eqVal a₂ b₂ := fun {a₁ a₂ b₁ b₂} ↦
    calc (ℳ.eqVal a₁ a₂ ⊓ ℳ.eqVal b₁ b₂) ⊓ ℳ.eqVal a₁ b₁
        = (ℳ.eqVal a₂ a₁ ⊓ ℳ.eqVal a₁ b₁) ⊓ ℳ.eqVal b₁ b₂ := by rw [ℳ.eqVal_symm a₁ a₂]; ac_rfl
      _ ≤ ℳ.eqVal a₂ b₁ ⊓ ℳ.eqVal b₁ b₂ := inf_le_inf_right _ (ℳ.eqVal_trans _ _ _)
      _ ≤ ℳ.eqVal a₂ b₂ := ℳ.eqVal_trans _ _ _
  have hsym : ℳ.eqVal x₂ x₁ ⊓ ℳ.eqVal y₂ y₁ = ℳ.eqVal x₁ x₂ ⊓ ℳ.eqVal y₁ y₂ := by
    rw [ℳ.eqVal_symm x₂ x₁, ℳ.eqVal_symm y₂ y₁]
  exact F.mem_of_le (le_inf (le_himp_iff.mpr hdir) (hsym ▸ le_himp_iff.mpr hdir)) (F.inf_mem hx hy)

/-- Congruence of relation truth values under `F.mkDualBooleanQuotient` modulo a `< lam`-complete
filter `F`. -/
theorem mkDualBooleanQuotient_relVal_congr (ℳ : BVStructure L B M) (F : Order.PFilter B)
    {lam : Cardinal.{u}} (hL : L.IsLambdaSig lam) (hF : IsLtCompleteFilter F lam)
    (R : L.Rel) {x y : L.arity R → M} (hxy : ∀ i, ℳ.eqVal (x i) (y i) ∈ F) :
    F.mkDualBooleanQuotient (ℳ.relVal R x) = F.mkDualBooleanQuotient (ℳ.relVal R y) := by
  rw [Order.PFilter.mkDualBooleanQuotient_eq_iff]
  have hinf₁ : (⨅ i, ℳ.eqVal (x i) (y i)) ∈ F := hF _ (hL R) _ hxy
  have hinf₂ : (⨅ i, ℳ.eqVal (y i) (x i)) ∈ F :=
    hF _ (hL R) _ fun i ↦ by rw [ℳ.eqVal_symm]; exact hxy i
  exact F.inf_mem (F.mem_of_le (le_himp_iff.mpr (ℳ.relVal_congr R x y)) hinf₁)
    (F.mem_of_le (le_himp_iff.mpr (ℳ.relVal_congr R y x)) hinf₂)

/-- **Boolean-Valued Quotient Structure `ℳ / F` over `B / F`**: given a `BVStructure` `ℳ` for a
relational `lam`-signature `L` over `B` and `[Order.Ideal.IsLtCompleteIdeal F.dual lam]`, the
quotient `ℳ.QuotientCarrier F` forms a `WeakBVStructure` valued in `F.dual.BooleanQuotient`. -/
@[expose] noncomputable def quotientBV (ℳ : BVStructure L B M) (F : Order.PFilter B)
    (lam : Cardinal.{u}) [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam) :
    WeakBVStructure L F.dual.BooleanQuotient lam (ℳ.QuotientCarrier F) where
  nonempty := let ⟨m⟩ := ℳ.nonempty; ⟨Quotient.mk (ℳ.filterSetoid F) m⟩
  eqVal := Quotient.lift₂ (fun x y ↦ F.mkDualBooleanQuotient (ℳ.eqVal x y))
    fun _ _ _ _ hx hy ↦ ℳ.mkDualBooleanQuotient_eqVal_congr F hx hy
  eqVal_refl := Quotient.ind fun x ↦ by
    change F.mkDualBooleanQuotient (ℳ.eqVal x x) = ⊤
    rw [ℳ.eqVal_refl, map_top]
  eqVal_symm q₁ q₂ := by
    induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    change F.mkDualBooleanQuotient (ℳ.eqVal _ _) = F.mkDualBooleanQuotient (ℳ.eqVal _ _)
    rw [ℳ.eqVal_symm]
  eqVal_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    change F.mkDualBooleanQuotient _ ⊓ F.mkDualBooleanQuotient _ ≤ F.mkDualBooleanQuotient _
    exact (map_inf F.mkDualBooleanQuotient _ _).symm.trans_le
      (OrderHomClass.mono F.mkDualBooleanQuotient (ℳ.eqVal_trans _ _ _))
  relVal R qs := F.mkDualBooleanQuotient (ℳ.relVal R fun i ↦ Quotient.out (qs i))
  relVal_congr R x y b hb := by
    let xs : L.arity R → M := fun i ↦ Quotient.out (x i)
    let ys : L.arity R → M := fun i ↦ Quotient.out (y i)
    have hglb_π := F.isGLB_range_mkDualBooleanQuotient_iInf (lam := lam) (hL R)
      (fun i ↦ ℳ.eqVal (xs i) (ys i))
    have hfun_eq : (Set.range fun i ↦
        Quotient.lift₂ (fun u v ↦ F.mkDualBooleanQuotient (ℳ.eqVal u v))
          (fun _ _ _ _ hu hv ↦ ℳ.mkDualBooleanQuotient_eqVal_congr F hu hv) (x i) (y i)) =
        Set.range fun i ↦ F.mkDualBooleanQuotient (ℳ.eqVal (xs i) (ys i)) := by
      congr 1; funext i; rw [← Quotient.out_eq (x i), ← Quotient.out_eq (y i)]; rfl
    rw [hfun_eq] at hb
    rw [hb.unique hglb_π, ← map_inf]
    exact OrderHomClass.mono F.mkDualBooleanQuotient (ℳ.relVal_congr R xs ys)
  constVal c := Quotient.mk (ℳ.filterSetoid F) (ℳ.constVal c)

/-- Equality truth value of quotient classes in `ℳ.quotientBV F lam hL`. -/
@[simp] theorem quotientBV_eqVal_mk (ℳ : BVStructure L B M) (F : Order.PFilter B)
    (lam : Cardinal.{u}) [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    (x y : M) : (ℳ.quotientBV F lam hL).eqVal
      (Quotient.mk (ℳ.filterSetoid F) x) (Quotient.mk (ℳ.filterSetoid F) y) =
      F.mkDualBooleanQuotient (ℳ.eqVal x y) := rfl

/-- Constant interpretation in `ℳ.quotientBV F lam hL`. -/
@[simp] theorem quotientBV_constVal (ℳ : BVStructure L B M) (F : Order.PFilter B)
    (lam : Cardinal.{u}) [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    (c : L.Const) :
    (ℳ.quotientBV F lam hL).constVal c = Quotient.mk (ℳ.filterSetoid F) (ℳ.constVal c) := rfl

/-- Relation truth value of quotient classes in `ℳ.quotientBV F lam hL`. -/
theorem quotientBV_relVal_mk (ℳ : BVStructure L B M) (F : Order.PFilter B) (lam : Cardinal.{u})
    [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    (hF : IsLtCompleteFilter F lam) (R : L.Rel) (xs : L.arity R → M) :
    (ℳ.quotientBV F lam hL).relVal R (fun i ↦ Quotient.mk (ℳ.filterSetoid F) (xs i)) =
      F.mkDualBooleanQuotient (ℳ.relVal R xs) :=
  ℳ.mkDualBooleanQuotient_relVal_congr F hL hF R
    fun i ↦ Quotient.exact (Quotient.out_eq (Quotient.mk (ℳ.filterSetoid F) (xs i)))

private lemma quotientBV_evalTerm_mk (ℳ : BVStructure L B M) (F : Order.PFilter B)
    (lam : Cardinal.{u}) [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    {W : Type u} (σ : W → M) (t : InfTerm L W) :
    (ℳ.quotientBV F lam hL).evalTerm (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (σ v)) t =
      Quotient.mk (ℳ.filterSetoid F) (ℳ.evalTerm σ t) := by cases t <;> rfl

/-- **Evaluation Transfer to `ℳ / F`**: if `ℳ` is full for $\mathrm{L}_{\kappa\lambda}$ and `F` is
`< max κ lam`-complete, `quotientBV` evaluates every $\mathrm{L}_{\kappa\lambda}$-formula `φ` to
`toRO _ (F.mkDualBooleanQuotient (ℳ.eval φ ρ))`. -/
theorem quotientBV_eval_eq (ℳ : BVStructure L B M) (F : Order.PFilter B) {κ lam : Cardinal.{u}}
    [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    (hfull : ℳ.IsFullFor κ lam) (hF : IsLtCompleteFilter F (max κ lam))
    {V : Type u} {φ : InfFormula L V} (hφ : φ.IsInL κ lam) (ρ : V → M) :
    (ℳ.quotientBV F lam hL).eval φ (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (ρ v)) =
      toRO F.dual.BooleanQuotient (F.mkDualBooleanQuotient (ℳ.eval φ ρ)) := by
  have hFlam : IsLtCompleteFilter F lam := hF.mono (le_max_right κ lam)
  let _ : Order.Ideal.IsLtCompleteIdeal F.dual κ :=
    (hF.mono (le_max_left κ lam)).isLtCompleteIdeal_dual
  induction φ with
  | equal _ _ =>
    rw [WeakBVStructure.eval_equal, quotientBV_evalTerm_mk, quotientBV_evalTerm_mk,
      quotientBV_eqVal_mk, eval_equal]
  | rel R _ =>
    rw [WeakBVStructure.eval_rel]
    simp only [quotientBV_evalTerm_mk]
    rw [ℳ.quotientBV_relVal_mk F lam hL hFlam, eval_rel]
  | neg _ ih =>
    rw [WeakBVStructure.eval_neg, ih hφ ρ, ← toRO_compl, eval_neg,
      ← map_compl' F.mkDualBooleanQuotient]
  | conj _ φs ih =>
    rw [WeakBVStructure.eval_conj, eval_conj, funext fun i ↦ ih i (hφ.2 i) ρ]
    exact iInf_toRO_eq_of_isGLB (F.isGLB_range_mkDualBooleanQuotient_iInf (lam := κ) hφ.1 _)
  | disj _ φs ih =>
    rw [WeakBVStructure.eval_disj, eval_disj, funext fun i ↦ ih i (hφ.2 i) ρ]
    exact iSup_toRO_eq_of_isLUB (F.isLUB_range_mkDualBooleanQuotient_iSup (lam := κ) hφ.1 _)
  | all B_ ψ ih =>
    rw [WeakBVStructure.eval_all, eval_all]
    obtain ⟨g₀, hg₀⟩ := hfull ψ.neg ⟨hφ.1, hφ.2⟩ ρ
    have hall_eq : (⨅ f : B_ → M, ℳ.eval ψ (Sum.elim ρ f)) = ℳ.eval ψ (Sum.elim ρ g₀) := by
      apply compl_inj_iff.mp
      rw [compl_iInf]
      exact hg₀.trans (eval_neg _ _ _)
    refine le_antisymm ?_ (le_iInf fun f ↦ ?_)
    · refine (iInf_le (fun f : B_ → ℳ.QuotientCarrier F ↦ (ℳ.quotientBV F lam hL).eval ψ
          (Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (ρ v)) f))
        (fun b ↦ Quotient.mk (ℳ.filterSetoid F) (g₀ b))).trans_eq ?_
      rw [sum_elim_mk_mk (ℳ.filterSetoid F) ρ g₀, ih hφ.2 (Sum.elim ρ g₀), ← hall_eq]
    · rw [sum_elim_mk_out (ℳ.filterSetoid F) ρ f, ih hφ.2 _]
      exact toRO_le_iff.mpr (OrderHomClass.mono F.mkDualBooleanQuotient
        (iInf_le (fun f' : B_ → M ↦ ℳ.eval ψ (Sum.elim ρ f')) _))
  | ex B_ ψ ih =>
    rw [WeakBVStructure.eval_ex, eval_ex]
    obtain ⟨g₀, hg₀⟩ := hfull ψ hφ ρ
    rw [eval_ex] at hg₀
    refine le_antisymm (iSup_le fun f ↦ ?_) ?_
    · rw [sum_elim_mk_out (ℳ.filterSetoid F) ρ f, ih hφ.2 _]
      exact toRO_le_iff.mpr (OrderHomClass.mono F.mkDualBooleanQuotient
        (le_iSup (fun f' : B_ → M ↦ ℳ.eval ψ (Sum.elim ρ f')) _))
    · refine (le_iSup (fun f : B_ → ℳ.QuotientCarrier F ↦ (ℳ.quotientBV F lam hL).eval ψ
          (Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (ρ v)) f))
        (fun b ↦ Quotient.mk (ℳ.filterSetoid F) (g₀ b))).trans' ?_
      rw [sum_elim_mk_mk (ℳ.filterSetoid F) ρ g₀, ih hφ.2 (Sum.elim ρ g₀), hg₀]

/-- **Fullness of `ℳ / F`**: if `ℳ` is full for $\mathrm{L}_{\kappa\lambda}$ and `F` is
`< max κ lam`-complete, `ℳ.quotientBV F lam hL` is full for $\mathrm{L}_{\kappa\lambda}$. -/
theorem quotientBV_isFullFor (ℳ : BVStructure L B M) (F : Order.PFilter B) {κ lam : Cardinal.{u}}
    [Order.Ideal.IsLtCompleteIdeal F.dual lam] (hL : L.IsLambdaSig lam)
    (hfull : ℳ.IsFullFor κ lam) (hF : IsLtCompleteFilter F (max κ lam)) :
    (ℳ.quotientBV F lam hL).IsFullFor κ lam := by
  refine ⟨fun {V} {φ} hφ ρ ↦ ?_, fun {V B_} φ hφ ρ ↦ ?_⟩
  · have hρ : (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (Quotient.out (ρ v))) = ρ :=
      funext fun v ↦ Quotient.out_eq (ρ v)
    rw [← hρ, ℳ.quotientBV_eval_eq F hL hfull hF hφ]
    exact ⟨_, rfl⟩
  · let ρ₀ : V → M := fun v ↦ Quotient.out (ρ v)
    have hρ : (fun v ↦ Quotient.mk (ℳ.filterSetoid F) (ρ₀ v)) = ρ :=
      funext fun v ↦ Quotient.out_eq (ρ v)
    obtain ⟨g, hg⟩ := hfull φ hφ ρ₀
    refine ⟨fun b ↦ Quotient.mk (ℳ.filterSetoid F) (g b), ?_⟩
    have hsum : Sum.elim ρ (fun b ↦ Quotient.mk (ℳ.filterSetoid F) (g b)) =
        fun x ↦ Quotient.mk (ℳ.filterSetoid F) (Sum.elim ρ₀ g x) := by
      funext x; cases x with | inl v => exact (Quotient.out_eq (ρ v)).symm | inr _ => rfl
    rw [← hρ, ℳ.quotientBV_eval_eq F hL hfull hF hφ ρ₀, hρ, hsum,
      ℳ.quotientBV_eval_eq F hL hfull hF hφ.2 (Sum.elim ρ₀ g), hg]

end QuotientBV

end BVStructure

/-! ### Concrete separating witnesses: finite-cofinite Boolean algebra on `ℕ` -/

section Witnesses

/-- The Boolean subalgebra of finite and cofinite subsets of `ULift.{u} ℕ`. -/
@[expose] def finCofinNatSubalgebra : BooleanSubalgebra (Set (ULift.{u} ℕ)) where
  carrier := {s : Set (ULift.{u} ℕ) | s.Finite ∨ sᶜ.Finite}
  bot_mem' := Or.inl Set.finite_empty
  compl_mem' {s} hs := hs.elim (fun h ↦ Or.inr (by rwa [compl_compl])) Or.inl
  supClosed' {_} ha {_} hb :=
    ha.elim (fun ha ↦ hb.elim (fun hb ↦ Or.inl (ha.union hb))
        (fun hbc ↦ Or.inr (hbc.subset (compl_le_compl le_sup_right))))
      (fun hac ↦ Or.inr (hac.subset (compl_le_compl le_sup_left)))
  infClosed' {a} ha {b} hb :=
    ha.elim (fun ha ↦ Or.inl (ha.subset Set.inter_subset_left))
      (fun hac ↦ hb.elim (fun hb ↦ Or.inl (hb.subset Set.inter_subset_right))
        (fun hbc ↦ Or.inr (by change (a ∩ b)ᶜ.Finite; rw [Set.compl_inter]; exact hac.union hbc)))

/-- Membership characterization for `finCofinNatSubalgebra`. -/
@[simp] theorem mem_finCofinNatSubalgebra_iff {s : Set (ULift.{u} ℕ)} :
    s ∈ finCofinNatSubalgebra.{u} ↔ s.Finite ∨ sᶜ.Finite := Iff.rfl

/-- **Negative `< ℵ₁`-Completeness Witness**: `finCofinNatSubalgebra.{u}` fails to be
`< Cardinal.aleph 1`-complete. -/
theorem not_isLtCompleteBA_finCofinNat_aleph_one :
    ¬ IsLtCompleteBA.{u, u} finCofinNatSubalgebra.{u} (Cardinal.aleph 1) := by
  intro h
  have hcnt : #(ULift.{u} ℕ) < (Cardinal.aleph 1 : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_lt_aleph_one
  let f : ULift.{u} ℕ → finCofinNatSubalgebra.{u} := fun k ↦
    ⟨({⟨2 * k.down⟩} : Set (ULift.{u} ℕ))ᶜ,
      Or.inr (by rw [compl_compl]; exact Set.finite_singleton _)⟩
  obtain ⟨b, hb⟩ := h.exists_isGLB hcnt f
  rcases mem_finCofinNatSubalgebra_iff.mp b.2 with hbfin | hbcof
  · have hodd_le : ∀ m : ℕ, (⟨2 * m + 1⟩ : ULift.{u} ℕ) ∈ (b : Set (ULift.{u} ℕ)) := fun m ↦ by
      have hlb : (⟨{⟨2 * m + 1⟩}, Or.inl (Set.finite_singleton _)⟩ : finCofinNatSubalgebra.{u}) ∈
          lowerBounds (Set.range f) := by
        rintro _ ⟨k, rfl⟩ x hx hxk
        rw [Set.mem_singleton_iff] at hx hxk
        have heq : 2 * m + 1 = 2 * k.down := congrArg ULift.down (hx.symm.trans hxk)
        omega
      exact hb.2 hlb (Set.mem_singleton _)
    exact Set.infinite_range_of_injective (f := fun m : ℕ ↦ (⟨2 * m + 1⟩ : ULift.{u} ℕ))
      (fun m₁ m₂ hm ↦ by have h12 := congrArg ULift.down hm; dsimp at h12; omega)
      (hbfin.subset fun _ ⟨m, hm⟩ ↦ hm ▸ hodd_le m)
  · refine Set.infinite_range_of_injective (f := fun n : ℕ ↦ (⟨2 * n⟩ : ULift.{u} ℕ))
      (fun n₁ n₂ hn ↦ by have h12 := congrArg ULift.down hn; dsimp at h12; omega)
      (hbcof.subset ?_)
    rintro _ ⟨n, rfl⟩ hmem
    exact hb.1 ⟨⟨n⟩, rfl⟩ hmem rfl

/-- Universe-0 Boolean subalgebra of finite and cofinite subsets of `ℕ`. -/
abbrev finCofinSubalgebraNat : Type := finCofinNatSubalgebra.{0}

/-- Concrete failure of `< ℵ₁`-completeness on `finCofinSubalgebraNat`. -/
theorem not_isLtCompleteBA_finCofinSubalgebraNat_aleph_one :
    ¬ IsLtCompleteBA.{0, 0} finCofinSubalgebraNat (Cardinal.aleph 1) :=
  not_isLtCompleteBA_finCofinNat_aleph_one.{0}

end Witnesses

end InfinitaryLogic
