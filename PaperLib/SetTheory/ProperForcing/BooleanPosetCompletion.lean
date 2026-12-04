module

public import PaperLib.SetTheory.Forcing.BooleanSemantics
public import PaperLib.SetTheory.Forcing.BooleanValued
public import PaperLib.SetTheory.Forcing.ForcingRelation
public import PaperLib.SetTheory.IteratedProperForcing.CompleteEmbedding
import PaperLib.SetTheory.Forcing.CohenCollapse

/-!
# Universal Boolean Completions, Isomorphism Transfer, and Forcing Fullness

This module develops the universal theory of complete Boolean completions of forcing preorders,
order-isomorphism transfer for Boolean-valued set semantics, and the Mixing Lemma and Maximum
Principle (fullness) for forcing names. Every theorem is proved under standard Lean axioms.

## Main definitions

- `PaperLib.Forcing.IsBooleanCompletion`: Universal characterization of a dense completion map
  `e : P → B` from a preorder `P` into a complete Boolean algebra `B`
- `PaperLib.Forcing.IsBooleanCompletion.toNonzero`: Corestriction of a Boolean completion to
  `{b : B // b ≠ ⊥}`
- `PaperLib.Forcing.IsBooleanCompletion.toRegularOpenIso`,
  `PaperLib.Forcing.IsBooleanCompletion.toRegularOpenHom`: Canonical isomorphism and complete
  lattice homomorphism between any Boolean completion and `RegularOpenAlgebra P`
- `PaperLib.Forcing.IsBooleanCompletion.orderIsoOfCompletions`: Canonical isomorphism between any
  two Boolean completions of the same preorder
- `PaperLib.Forcing.IsCompleteEmbedding.liftCompletionHom`,
  `PaperLib.Forcing.IsDenseEmbedding.liftCompletionIso`: Universal lifting of complete and dense
  embeddings to injective complete homomorphisms and isomorphisms between Boolean completions
- `PaperLib.Forcing.BVSet.mapHom`: Recursive weight transport for Boolean-valued set names

## Main results

- `PaperLib.Forcing.isBooleanCompletion_toRegularOpen`: Canonical completion `toRegularOpen` into
  `RegularOpenAlgebra P`
- `PaperLib.Forcing.isBooleanCompletion_iff_isDenseEmbedding_nonzero`: Equivalence between
  `IsBooleanCompletion e` and `IsDenseEmbedding` into `{b : B // b ≠ ⊥}`
- `PaperLib.Forcing.IsBooleanCompletion.orderIso_eq_toRegularOpenIso`,
  `PaperLib.Forcing.IsBooleanCompletion.orderIso_eq_orderIsoOfCompletions`: Uniqueness of the
  completion isomorphisms
- `PaperLib.Forcing.BVSet.bvEq_mapHom_orderIso`, `PaperLib.Forcing.BVSet.bvMem_mapHom_orderIso`,
  `PaperLib.Forcing.BVSet.bvVal_mapHom_orderIso`, `PaperLib.Forcing.bvTruth_eq_of_orderIso`:
  Order-isomorphism transfer for $V^{(B)}$ and first-order Boolean truth values
- `PaperLib.Forcing.IsDenseEmbedding.forcesSentence_iff`: Invariance of sentence forcing under
  dense embeddings
- `PaperLib.Forcing.BVSet.le_bvEq_mix_unique`, `PaperLib.Forcing.BVSet.le_bvEq_mix_antichain`,
  `PaperLib.Forcing.BVSet.bvEq_mix_maxAntichain_eq_top`: Uniqueness of disjoint Boolean mixing
  and antichain mixing in `RegularOpenAlgebra P`
- `PaperLib.Forcing.Forces.exists_pname_of_forces_ex`,
  `PaperLib.Forcing.Forces.forces_ex_iff_exists_pname`: Existential fullness (Maximum Principle)
  for `PName`s and the forcing relation `Forces`

## References

- Thomas Jech, *Set Theory*, 3rd Millennium Edition, Springer, 2003, Chapter 14.
- Kenneth Kunen, *Set Theory*, Studies in Logic, Vol. 34, College Publications, 2011, Chapter IV.
-/

public section

open FirstOrder Function Set Forcing

universe u v w w₁ w₂ w₃

namespace PaperLib.Forcing

/-! ### Complete-Boolean order-isomorphism helpers -/

private lemma le_of_inf_compl_eq_bot {A : Type*} [BooleanAlgebra A] {a b : A}
    (h : a ⊓ bᶜ = ⊥) : a ≤ b := by
  simpa only [compl_compl] using (disjoint_iff.mpr h).le_compl_right

private lemma orderIso_map_compl {A : Type*} {B : Type*}
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] (e : A ≃o B) (a : A) :
    e aᶜ = (e a)ᶜ := by
  symm
  refine IsCompl.compl_eq ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [← map_inf e, inf_compl_eq_bot, map_bot]
  · rw [← map_sup e, sup_compl_eq_top, map_top]

private lemma orderIso_map_himp {A : Type*} {B : Type*}
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] (e : A ≃o B) (a b : A) :
    e (a ⇨ b) = e a ⇨ e b := by
  rw [himp_eq, himp_eq, map_sup e, orderIso_map_compl e a]

private def orderIsoToCompleteLatticeHom {A : Type*} {B : Type*}
    [CompleteLattice A] [CompleteLattice B] (e : A ≃o B) : CompleteLatticeHom A B where
  toFun := e
  map_sSup' s := by rw [e.map_sSup, sSup_image]
  map_sInf' s := by rw [e.map_sInf, sInf_image]

/-! ### Universal Boolean completions -/

section BooleanCompletion

variable {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B]

/-- A map `e : P → B` from a preorder `P` into a complete Boolean algebra `B` is a **Boolean
completion** of `P` if it is monotone, sends every condition to a nonzero element, preserves and
reflects compatibility via nonzero meets, and has dense image in `B \ {⊥}`. -/
def IsBooleanCompletion (e : P → B) : Prop :=
  Monotone e ∧ (∀ p : P, e p ≠ ⊥) ∧
    (∀ p q : P, Compat p q ↔ e p ⊓ e q ≠ ⊥) ∧
    (∀ b : B, b ≠ ⊥ → ∃ p : P, e p ≤ b)

theorem isBooleanCompletion_def (e : P → B) :
    IsBooleanCompletion e =
      (Monotone e ∧ (∀ p : P, e p ≠ ⊥) ∧
        (∀ p q : P, Compat p q ↔ e p ⊓ e q ≠ ⊥) ∧
        (∀ b : B, b ≠ ⊥ → ∃ p : P, e p ≤ b)) := by rfl

@[grind =]
theorem isBooleanCompletion_iff {e : P → B} :
    IsBooleanCompletion e ↔
      Monotone e ∧ (∀ p : P, e p ≠ ⊥) ∧
        (∀ p q : P, Compat p q ↔ e p ⊓ e q ≠ ⊥) ∧
        (∀ b : B, b ≠ ⊥ → ∃ p : P, e p ≤ b) := by rfl

/-- A Boolean completion map is monotone. -/
theorem IsBooleanCompletion.mono {e : P → B} (he : IsBooleanCompletion e) : Monotone e :=
  (isBooleanCompletion_iff.mp he).1

/-- Every condition maps to a nonzero Boolean value under a Boolean completion. -/
theorem IsBooleanCompletion.ne_bot {e : P → B} (he : IsBooleanCompletion e) (p : P) : e p ≠ ⊥ :=
  (isBooleanCompletion_iff.mp he).2.1 p

/-- Compatibility in `P` corresponds to nonzero meet in a Boolean completion `B`. -/
theorem IsBooleanCompletion.compat_iff {e : P → B} (he : IsBooleanCompletion e) (p q : P) :
    Compat p q ↔ e p ⊓ e q ≠ ⊥ :=
  (isBooleanCompletion_iff.mp he).2.2.1 p q

/-- Every nonzero element of a Boolean completion lies above the image of some condition. -/
theorem IsBooleanCompletion.exists_le {e : P → B} (he : IsBooleanCompletion e) {b : B}
    (hb : b ≠ ⊥) : ∃ p : P, e p ≤ b :=
  (isBooleanCompletion_iff.mp he).2.2.2 b hb

/-- Incompatibility in `P` corresponds to disjointness in a Boolean completion. -/
theorem IsBooleanCompletion.disjoint_iff {e : P → B} (he : IsBooleanCompletion e) (p q : P) :
    Disjoint (e p) (e q) ↔ ¬ Compat p q := by
  rw [_root_.disjoint_iff, he.compat_iff p q, not_not]

/-- Incompatibility in `P` corresponds to zero meet in a Boolean completion. -/
theorem IsBooleanCompletion.inf_eq_bot_iff {e : P → B} (he : IsBooleanCompletion e) (p q : P) :
    e p ⊓ e q = ⊥ ↔ ¬ Compat p q := by
  rw [he.compat_iff p q, not_not]

/-- Ordering of condition images in any Boolean completion is characterized by compatibility of
all stronger conditions. -/
theorem IsBooleanCompletion.le_iff_forall_compat {e : P → B} (he : IsBooleanCompletion e)
    {p q : P} : e q ≤ e p ↔ ∀ r ≤ q, Compat r p := by
  constructor
  · intro hle r hrq
    refine (he.compat_iff r p).mpr ?_
    have hrp : e r ≤ e p := (he.mono hrq).trans hle
    rw [inf_eq_left.mpr hrp]
    exact he.ne_bot r
  · intro h
    by_contra hnot
    have hne : e q ⊓ (e p)ᶜ ≠ ⊥ := fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
    obtain ⟨r, hr⟩ := he.exists_le hne
    have hrq : e r ≤ e q := hr.trans inf_le_left
    have hrc : e r ≤ (e p)ᶜ := hr.trans inf_le_right
    have hcomp : Compat r q := (he.compat_iff r q).mpr (by
      rw [inf_eq_left.mpr hrq]
      exact he.ne_bot r)
    obtain ⟨w, hwr, hwq⟩ := Forcing.compat_iff.mp hcomp
    have hwp : e w ⊓ e p ≠ ⊥ := (he.compat_iff w p).mp (h w hwq)
    have hbot : e w ⊓ e p = ⊥ := le_bot_iff.mp <|
      (inf_le_inf_right (e p) ((he.mono hwr).trans hrc)).trans compl_inf_eq_bot.le
    exact hwp hbot

/-- Every element of a Boolean completion is the supremum of all condition images below it. -/
theorem IsBooleanCompletion.eq_iSup_le {e : P → B} (he : IsBooleanCompletion e) (b : B) :
    b = ⨆ (p : P) (_ : e p ≤ b), e p := by
  refine le_antisymm ?_ (iSup₂_le fun _ hp ↦ hp)
  set s : B := ⨆ (p : P) (_ : e p ≤ b), e p
  by_contra hnot
  have hne : b ⊓ sᶜ ≠ ⊥ := fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
  obtain ⟨p, hp⟩ := he.exists_le hne
  have hpb : e p ≤ b := hp.trans inf_le_left
  have hps : e p ≤ s := le_iSup₂ (f := fun (q : P) (_ : e q ≤ b) ↦ e q) p hpb
  have hpsc : e p ≤ sᶜ := hp.trans inf_le_right
  exact he.ne_bot p (le_bot_iff.mp ((le_inf hps hpsc).trans inf_compl_eq_bot.le))

/-- A Boolean completion of an empty preorder is necessarily a subsingleton (trivial Boolean
algebra). -/
theorem IsBooleanCompletion.subsingleton_of_isEmpty {e : P → B} (he : IsBooleanCompletion e)
    [IsEmpty P] : Subsingleton B := by
  refine ⟨fun a b ↦ ?_⟩
  have hbot : ∀ x : B, x = ⊥ := fun x ↦ by
    by_contra hx
    obtain ⟨p, _⟩ := he.exists_le hx
    exact IsEmpty.false p
  rw [hbot a, hbot b]

/-- The supremum of the entire range of a Boolean completion is `⊤` (unconditionally, including
when `P` is empty). -/
theorem IsBooleanCompletion.iSup_eq_top {e : P → B} (he : IsBooleanCompletion e) :
    (⨆ p : P, e p) = ⊤ := by
  have h := he.eq_iSup_le ⊤
  simp only [le_top, ciSup_unique] at h
  exact h.symm

end BooleanCompletion

/-- The canonical map `toRegularOpen : P → RegularOpenAlgebra P` is a Boolean completion of `P`. -/
theorem isBooleanCompletion_toRegularOpen (P : Type u) [Preorder P] :
    IsBooleanCompletion (toRegularOpen (P := P)) :=
  isBooleanCompletion_iff.mpr
    ⟨toRegularOpen.monotone, toRegularOpen_ne_bot,
      fun _ _ ↦ toRegularOpen_inf_ne_bot_iff.symm,
      fun _ hu ↦ exists_toRegularOpen_le hu⟩

section BooleanCompletion

variable {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B]

/-- Corestriction of a Boolean completion `e : P → B` to the nonzero forcing poset
`{b : B // b ≠ ⊥}`. -/
def IsBooleanCompletion.toNonzero {e : P → B} (he : IsBooleanCompletion e) (p : P) :
    {b : B // b ≠ ⊥} :=
  ⟨e p, he.ne_bot p⟩

theorem IsBooleanCompletion.toNonzero_def {e : P → B} (he : IsBooleanCompletion e) (p : P) :
    he.toNonzero p = ⟨e p, he.ne_bot p⟩ := by rfl

@[simp, grind =]
theorem IsBooleanCompletion.coe_toNonzero {e : P → B} (he : IsBooleanCompletion e) (p : P) :
    (he.toNonzero p : B) = e p := by rfl

/-- The corestriction of a Boolean completion to `{b : B // b ≠ ⊥}` is a dense embedding. -/
theorem IsBooleanCompletion.isDenseEmbedding_toNonzero {e : P → B} (he : IsBooleanCompletion e) :
    IsDenseEmbedding he.toNonzero := by
  refine isDenseEmbedding_iff.mpr ⟨fun _ _ h ↦ he.mono h, ?_, ?_⟩
  · intro p₁ p₂ hcomp
    rw [CompleteLatticeHom.compat_subtype_ne_bot_iff] at hcomp
    exact (he.compat_iff p₁ p₂).mpr hcomp
  · intro b
    obtain ⟨p, hp⟩ := he.exists_le b.2
    exact ⟨he.toNonzero p, hp, ⟨p, rfl⟩⟩

/-- A map `e : P → B` into a complete Boolean algebra is a Boolean completion if and only if it
takes nonzero values and corestricts to a dense embedding into `{b : B // b ≠ ⊥}`. -/
theorem isBooleanCompletion_iff_isDenseEmbedding_nonzero {e : P → B} :
    IsBooleanCompletion e ↔
      ∃ hne : ∀ p : P, e p ≠ ⊥,
        IsDenseEmbedding (fun p : P ↦ (⟨e p, hne p⟩ : {b : B // b ≠ ⊥})) := by
  constructor
  · intro he
    exact ⟨he.ne_bot, he.isDenseEmbedding_toNonzero⟩
  · rintro ⟨hne, hd⟩
    refine isBooleanCompletion_iff.mpr ⟨fun p q hpq ↦ hd.mono hpq, hne, ?_, ?_⟩
    · intro p q
      have hiff := hd.compat_iff (p₁ := p) (p₂ := q)
      rw [CompleteLatticeHom.compat_subtype_ne_bot_iff] at hiff
      exact hiff.symm
    · intro b hb
      obtain ⟨p, hp⟩ := hd.exists_le ⟨b, hb⟩
      exact ⟨p, hp⟩

/-! ### Existence and uniqueness of the completion isomorphism -/

private noncomputable def toRegularOpenRaw (e : P → B) (b : B) : RegularOpenAlgebra P :=
  ⨆ (p : P) (_ : e p ≤ b), toRegularOpen p

private noncomputable def fromRegularOpenRaw (e : P → B) (u : RegularOpenAlgebra P) : B :=
  ⨆ p ∈ ((u : LowerSet P) : Set P), e p

private lemma toRegularOpen_le_toRegularOpenRaw_iff {e : P → B} (he : IsBooleanCompletion e)
    {p : P} {b : B} : toRegularOpen p ≤ toRegularOpenRaw e b ↔ e p ≤ b := by
  constructor
  · intro hle
    by_contra hnot
    have hne : e p ⊓ bᶜ ≠ ⊥ := fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
    obtain ⟨q, hq⟩ := he.exists_le hne
    have hqp : e q ≤ e p := hq.trans inf_le_left
    have hqbc : e q ≤ bᶜ := hq.trans inf_le_right
    have hro_qp : toRegularOpen q ≤ toRegularOpen p :=
      toRegularOpen_le_iff.mpr (he.le_iff_forall_compat.mp hqp)
    have hro_le : toRegularOpen q ≤ toRegularOpenRaw e b := hro_qp.trans hle
    have hinf_ne : toRegularOpen q ⊓ toRegularOpenRaw e b ≠ ⊥ := by
      rw [inf_eq_left.mpr hro_le]
      exact toRegularOpen_ne_bot q
    have hdist : toRegularOpen q ⊓ toRegularOpenRaw e b =
        ⨆ (r : P) (_ : e r ≤ b), toRegularOpen q ⊓ toRegularOpen r := by
      unfold toRegularOpenRaw
      simp_rw [inf_iSup_eq]
    rw [hdist] at hinf_ne
    have hex : ∃ r : P, ∃ _ : e r ≤ b, toRegularOpen q ⊓ toRegularOpen r ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply hinf_ne
      refine le_bot_iff.mp (iSup₂_le fun r hr ↦ ?_)
      exact (hall r hr).le
    obtain ⟨r, hrb, hqr⟩ := hex
    have hcomp : Compat q r := toRegularOpen_inf_ne_bot_iff.mp hqr
    have heqr : e q ⊓ e r ≠ ⊥ := (he.compat_iff q r).mp hcomp
    have hbot : e q ⊓ e r = ⊥ :=
      le_bot_iff.mp ((inf_le_inf hqbc hrb).trans compl_inf_eq_bot.le)
    exact heqr hbot
  · intro hpb
    exact le_iSup₂ (f := fun (q : P) (_ : e q ≤ b) ↦ toRegularOpen q) p hpb

private lemma le_fromRegularOpenRaw_iff {e : P → B} (he : IsBooleanCompletion e)
    {p : P} {u : RegularOpenAlgebra P} : e p ≤ fromRegularOpenRaw e u ↔ toRegularOpen p ≤ u := by
  constructor
  · intro hle
    by_contra hnot
    have hne : toRegularOpen p ⊓ uᶜ ≠ ⊥ := fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
    obtain ⟨q, hq⟩ := exists_toRegularOpen_le hne
    have hqp : toRegularOpen q ≤ toRegularOpen p := hq.trans inf_le_left
    have hquc : toRegularOpen q ≤ uᶜ := hq.trans inf_le_right
    have he_qp : e q ≤ e p := he.le_iff_forall_compat.mpr (toRegularOpen_le_iff.mp hqp)
    have he_le : e q ≤ fromRegularOpenRaw e u := he_qp.trans hle
    have hinf_ne : e q ⊓ fromRegularOpenRaw e u ≠ ⊥ := by
      rw [inf_eq_left.mpr he_le]
      exact he.ne_bot q
    have hdist : e q ⊓ fromRegularOpenRaw e u =
        ⨆ (r : P) (_ : r ∈ ((u : LowerSet P) : Set P)), e q ⊓ e r := by
      unfold fromRegularOpenRaw
      simp_rw [inf_iSup_eq]
    rw [hdist] at hinf_ne
    have hex : ∃ r : P, ∃ _ : r ∈ ((u : LowerSet P) : Set P), e q ⊓ e r ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply hinf_ne
      refine le_bot_iff.mp (iSup₂_le fun r hr ↦ ?_)
      exact (hall r hr).le
    obtain ⟨r, hru, hqr⟩ := hex
    have hcomp : Compat q r := (he.compat_iff q r).mpr hqr
    have hro_qr : toRegularOpen q ⊓ toRegularOpen r ≠ ⊥ :=
      toRegularOpen_inf_ne_bot_iff.mpr hcomp
    have hru_le : toRegularOpen r ≤ u := toRegularOpen_le_iff_mem.mpr hru
    have hbot : toRegularOpen q ⊓ toRegularOpen r = ⊥ :=
      le_bot_iff.mp ((inf_le_inf hquc hru_le).trans compl_inf_eq_bot.le)
    exact hro_qr hbot
  · intro hpu
    exact le_iSup₂ (f := fun (q : P) (_ : q ∈ ((u : LowerSet P) : Set P)) ↦ e q)
      p (toRegularOpen_le_iff_mem.mp hpu)

private lemma fromRegularOpenRaw_toRegularOpenRaw {e : P → B} (he : IsBooleanCompletion e)
    (b : B) : fromRegularOpenRaw e (toRegularOpenRaw e b) = b := by
  unfold fromRegularOpenRaw
  conv_rhs => rw [he.eq_iSup_le b]
  refine iSup_congr fun p ↦ ?_
  have hiff : p ∈ ((toRegularOpenRaw e b : LowerSet P) : Set P) ↔ e p ≤ b := by
    rw [SetLike.mem_coe, ← toRegularOpen_le_iff_mem, toRegularOpen_le_toRegularOpenRaw_iff he]
  exact iSup_congr_Prop hiff fun _ ↦ rfl

private lemma toRegularOpenRaw_fromRegularOpenRaw {e : P → B} (he : IsBooleanCompletion e)
    (u : RegularOpenAlgebra P) : toRegularOpenRaw e (fromRegularOpenRaw e u) = u := by
  unfold toRegularOpenRaw
  conv_rhs => rw [eq_biSup_toRegularOpen u]
  refine iSup_congr fun p ↦ ?_
  have hiff : e p ≤ fromRegularOpenRaw e u ↔ p ∈ ((u : LowerSet P) : Set P) := by
    rw [le_fromRegularOpenRaw_iff he, toRegularOpen_le_iff_mem, SetLike.mem_coe]
  exact iSup_congr_Prop hiff fun _ ↦ rfl

private lemma toRegularOpenRaw_le_iff {e : P → B} (he : IsBooleanCompletion e) {b₁ b₂ : B} :
    toRegularOpenRaw e b₁ ≤ toRegularOpenRaw e b₂ ↔ b₁ ≤ b₂ := by
  constructor
  · intro hle
    rw [he.eq_iSup_le b₁]
    refine iSup₂_le fun p hp ↦ ?_
    exact (toRegularOpen_le_toRegularOpenRaw_iff he).mp
      (((toRegularOpen_le_toRegularOpenRaw_iff he).mpr hp).trans hle)
  · intro hle
    exact iSup₂_le fun p hp ↦
      le_iSup₂ (f := fun (q : P) (_ : e q ≤ b₂) ↦ toRegularOpen q) p (hp.trans hle)

/-- **Canonical Completion Isomorphism**: every Boolean completion `e : P → B` is canonically
order-isomorphic (hence complete-Boolean-algebra isomorphic) to `RegularOpenAlgebra P`. -/
noncomputable def IsBooleanCompletion.toRegularOpenIso {e : P → B}
    (he : IsBooleanCompletion e) : B ≃o RegularOpenAlgebra P where
  toFun := toRegularOpenRaw e
  invFun := fromRegularOpenRaw e
  left_inv := fromRegularOpenRaw_toRegularOpenRaw he
  right_inv := toRegularOpenRaw_fromRegularOpenRaw he
  map_rel_iff' := toRegularOpenRaw_le_iff he

theorem IsBooleanCompletion.toRegularOpenIso_apply {e : P → B}
    (he : IsBooleanCompletion e) (b : B) :
    he.toRegularOpenIso b = ⨆ (p : P) (_ : e p ≤ b), toRegularOpen p := by rfl

theorem IsBooleanCompletion.toRegularOpenIso_symm_apply {e : P → B}
    (he : IsBooleanCompletion e) (u : RegularOpenAlgebra P) :
    he.toRegularOpenIso.symm u = ⨆ p ∈ ((u : LowerSet P) : Set P), e p := by rfl

/-- The canonical completion isomorphism `he.toRegularOpenIso` packaged as a
`CompleteLatticeHom`. -/
noncomputable def IsBooleanCompletion.toRegularOpenHom {e : P → B}
    (he : IsBooleanCompletion e) : CompleteLatticeHom B (RegularOpenAlgebra P) :=
  orderIsoToCompleteLatticeHom he.toRegularOpenIso

@[simp, grind =]
theorem IsBooleanCompletion.toRegularOpenHom_apply {e : P → B}
    (he : IsBooleanCompletion e) (b : B) :
    he.toRegularOpenHom b = he.toRegularOpenIso b := by rfl

/-- The canonical completion isomorphism maps `e p` to `toRegularOpen p` for every `p : P`. -/
@[simp]
theorem IsBooleanCompletion.toRegularOpenIso_apply_e {e : P → B}
    (he : IsBooleanCompletion e) (p : P) :
    he.toRegularOpenIso (e p) = toRegularOpen p := by
  refine le_antisymm ?_ ?_
  · rw [toRegularOpenIso_apply]
    refine iSup₂_le fun q hqp ↦ ?_
    exact toRegularOpen_le_iff.mpr (he.le_iff_forall_compat.mp hqp)
  · exact (toRegularOpen_le_toRegularOpenRaw_iff he).mpr le_rfl

/-- The inverse of the canonical completion isomorphism maps `toRegularOpen p` back to `e p`. -/
@[simp, grind =]
theorem IsBooleanCompletion.toRegularOpenIso_symm_apply_toRegularOpen {e : P → B}
    (he : IsBooleanCompletion e) (p : P) :
    he.toRegularOpenIso.symm (toRegularOpen p) = e p := by
  apply he.toRegularOpenIso.injective
  simp only [OrderIso.apply_symm_apply, toRegularOpenIso_apply_e]

/-- **Uniqueness of the Completion Isomorphism**: `he.toRegularOpenIso` is the unique order
isomorphism `B ≃o RegularOpenAlgebra P` commuting with `e` and `toRegularOpen`. -/
theorem IsBooleanCompletion.orderIso_eq_toRegularOpenIso {e : P → B}
    (he : IsBooleanCompletion e) (f : B ≃o RegularOpenAlgebra P)
    (hf : ∀ p : P, f (e p) = toRegularOpen p) :
    f = he.toRegularOpenIso := by
  ext b
  conv_lhs => rw [he.eq_iSup_le b]
  conv_rhs => rw [he.eq_iSup_le b]
  simp only [map_iSup, hf, toRegularOpenIso_apply_e]

/-- **Canonical Isomorphism Between Two Boolean Completions**: any two Boolean completions
`e₁ : P → B₁` and `e₂ : P → B₂` of the same preorder `P` are canonically isomorphic via an order
isomorphism commuting with `e₁` and `e₂`. -/
noncomputable def IsBooleanCompletion.orderIsoOfCompletions {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {e₁ : P → B₁} {e₂ : P → B₂}
    (he₁ : IsBooleanCompletion e₁) (he₂ : IsBooleanCompletion e₂) : B₁ ≃o B₂ :=
  he₁.toRegularOpenIso.trans he₂.toRegularOpenIso.symm

theorem IsBooleanCompletion.orderIsoOfCompletions_def {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {e₁ : P → B₁} {e₂ : P → B₂}
    (he₁ : IsBooleanCompletion e₁) (he₂ : IsBooleanCompletion e₂) :
    he₁.orderIsoOfCompletions he₂ =
      he₁.toRegularOpenIso.trans he₂.toRegularOpenIso.symm := by rfl

@[simp]
theorem IsBooleanCompletion.orderIsoOfCompletions_apply_e {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {e₁ : P → B₁} {e₂ : P → B₂}
    (he₁ : IsBooleanCompletion e₁) (he₂ : IsBooleanCompletion e₂) (p : P) :
    he₁.orderIsoOfCompletions he₂ (e₁ p) = e₂ p := by
  simp only [orderIsoOfCompletions_def, OrderIso.trans_apply,
    toRegularOpenIso_apply_e, toRegularOpenIso_symm_apply_toRegularOpen]

@[simp, grind =]
theorem IsBooleanCompletion.orderIsoOfCompletions_symm {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {e₁ : P → B₁} {e₂ : P → B₂}
    (he₁ : IsBooleanCompletion e₁) (he₂ : IsBooleanCompletion e₂) :
    (he₁.orderIsoOfCompletions he₂).symm = he₂.orderIsoOfCompletions he₁ := by rfl

@[simp, grind =]
theorem IsBooleanCompletion.orderIsoOfCompletions_self {e : P → B}
    (he : IsBooleanCompletion e) :
    he.orderIsoOfCompletions he = OrderIso.refl B := by
  ext b
  simp only [orderIsoOfCompletions_def, OrderIso.trans_apply, OrderIso.symm_apply_apply,
    OrderIso.refl_apply]

/-- Uniqueness of the isomorphism between any two Boolean completions of the same preorder. -/
theorem IsBooleanCompletion.orderIso_eq_orderIsoOfCompletions {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {e₁ : P → B₁} {e₂ : P → B₂}
    (he₁ : IsBooleanCompletion e₁) (he₂ : IsBooleanCompletion e₂)
    (f : B₁ ≃o B₂) (hf : ∀ p : P, f (e₁ p) = e₂ p) :
    f = he₁.orderIsoOfCompletions he₂ := by
  ext b
  conv_lhs => rw [he₁.eq_iSup_le b]
  conv_rhs => rw [he₁.eq_iSup_le b]
  simp only [map_iSup, hf, orderIsoOfCompletions_apply_e]

end BooleanCompletion

/-! ### Universal lifting of complete and dense embeddings -/

section UniversalLifting

variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q]
  {B₁ : Type w₁} [CompleteBooleanAlgebra B₁]
  {B₂ : Type w₂} [CompleteBooleanAlgebra B₂]

/-- **Universal Lifting of Complete Embeddings**: every complete embedding `i : P → Q` lifts to a
canonical complete Boolean algebra homomorphism `B₁ → B₂` between any Boolean completions
`eP : P → B₁` and `eQ : Q → B₂`. -/
noncomputable def IsCompleteEmbedding.liftCompletionHom {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hi : IsCompleteEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ) :
    CompleteLatticeHom B₁ B₂ :=
  (orderIsoToCompleteLatticeHom heQ.toRegularOpenIso.symm).comp
    (hi.regularOpenHom.comp heP.toRegularOpenHom)

theorem IsCompleteEmbedding.liftCompletionHom_apply {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hi : IsCompleteEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    (b : B₁) :
    IsCompleteEmbedding.liftCompletionHom hi heP heQ b =
      heQ.toRegularOpenIso.symm (hi.regularOpenHom (heP.toRegularOpenIso b)) := by rfl

/-- The lifted complete Boolean homomorphism of a complete embedding is injective. -/
theorem IsCompleteEmbedding.injective_liftCompletionHom {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hi : IsCompleteEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ) :
    Injective (IsCompleteEmbedding.liftCompletionHom hi heP heQ) :=
  heQ.toRegularOpenIso.symm.injective.comp
    (hi.injective_regularOpenHom.comp heP.toRegularOpenIso.injective)

/-- Order reflection for the lifted complete Boolean homomorphism. -/
theorem IsCompleteEmbedding.liftCompletionHom_le_iff {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hi : IsCompleteEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    {a b : B₁} :
    IsCompleteEmbedding.liftCompletionHom hi heP heQ a ≤
      IsCompleteEmbedding.liftCompletionHom hi heP heQ b ↔ a ≤ b :=
  CompleteLatticeHom.map_le_map_iff_of_injective
    (IsCompleteEmbedding.injective_liftCompletionHom hi heP heQ)

/-- The lifted homomorphism satisfies `eQ (i p) ≤ lift (eP p)` for every `p : P`. -/
theorem IsCompleteEmbedding.le_liftCompletionHom_apply_e {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hi : IsCompleteEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    (p : P) :
    eQ (i p) ≤ IsCompleteEmbedding.liftCompletionHom hi heP heQ (eP p) := by
  rw [IsCompleteEmbedding.liftCompletionHom_apply, heP.toRegularOpenIso_apply_e,
    ← heQ.toRegularOpenIso_symm_apply_toRegularOpen (i p)]
  exact heQ.toRegularOpenIso.symm.monotone (hi.toRegularOpen_le_regularOpenHom p)

/-- **Universal Lifting of Dense Embeddings**: every dense embedding `i : P → Q` lifts to a unique
complete Boolean algebra isomorphism `B₁ ≃o B₂` commuting with any Boolean completions `eP, eQ`. -/
noncomputable def IsDenseEmbedding.liftCompletionIso {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hd : IsDenseEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ) :
    B₁ ≃o B₂ :=
  (heP.toRegularOpenIso.trans hd.regularOpenOrderIso).trans heQ.toRegularOpenIso.symm

theorem IsDenseEmbedding.liftCompletionIso_apply {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hd : IsDenseEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    (b : B₁) :
    IsDenseEmbedding.liftCompletionIso hd heP heQ b =
      heQ.toRegularOpenIso.symm (hd.regularOpenOrderIso (heP.toRegularOpenIso b)) := by rfl

/-- The lifted isomorphism of a dense embedding commutes with the completion maps `eP` and `eQ`. -/
@[simp]
theorem IsDenseEmbedding.liftCompletionIso_apply_e {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hd : IsDenseEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    (p : P) :
    IsDenseEmbedding.liftCompletionIso hd heP heQ (eP p) = eQ (i p) := by
  simp only [IsDenseEmbedding.liftCompletionIso_apply, IsBooleanCompletion.toRegularOpenIso_apply_e,
    IsDenseEmbedding.regularOpenOrderIso_toRegularOpen,
    IsBooleanCompletion.toRegularOpenIso_symm_apply_toRegularOpen]

/-- On a dense embedding, the complete-embedding lift agrees pointwise with the completion
isomorphism. -/
theorem IsDenseEmbedding.liftCompletionHom_eq_liftCompletionIso {i : P → Q}
    {eP : P → B₁} {eQ : Q → B₂} (hd : IsDenseEmbedding i)
    (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ) (b : B₁) :
    IsCompleteEmbedding.liftCompletionHom hd.isCompleteEmbedding heP heQ b =
      IsDenseEmbedding.liftCompletionIso hd heP heQ b := by rfl

/-- Uniqueness of the completion isomorphism lifting a dense embedding. -/
theorem IsDenseEmbedding.orderIso_eq_liftCompletionIso {i : P → Q} {eP : P → B₁} {eQ : Q → B₂}
    (hd : IsDenseEmbedding i) (heP : IsBooleanCompletion eP) (heQ : IsBooleanCompletion eQ)
    (f : B₁ ≃o B₂) (hf : ∀ p : P, f (eP p) = eQ (i p)) :
    f = IsDenseEmbedding.liftCompletionIso hd heP heQ := by
  ext b
  conv_lhs => rw [heP.eq_iSup_le b]
  conv_rhs => rw [heP.eq_iSup_le b]
  simp only [map_iSup, hf, IsDenseEmbedding.liftCompletionIso_apply_e]

end UniversalLifting

end PaperLib.Forcing

/-! ### Order-isomorphism transfer for `BVSet`, `bvVal`, `bvTruth`, and `ForcesSentence` -/

section BVSetTransfer

open Forcing.BVSet PaperLib.Forcing

namespace PaperLib.Forcing.BVSet

section MapHom

/-- Recursively transports Boolean-valued set names along any weight map `φ : B₁ → B₂`. -/
@[expose] def mapHom {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂) :
    BVSet.{u, v} B₁ → BVSet.{u, w} B₂
  | ⟨α, f, val⟩ => ⟨α, fun i ↦ mapHom φ (f i), fun i ↦ φ (val i)⟩

theorem mapHom_mk {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂)
    (α : Type u) (f : α → BVSet.{u, v} B₁) (val : α → B₁) :
    mapHom φ (mk α f val) = mk α (fun i ↦ mapHom φ (f i)) (fun i ↦ φ (val i)) := rfl

@[simp, grind =]
theorem dom_mapHom {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂) (x : BVSet.{u, v} B₁) :
    (mapHom φ x).dom = x.dom := by
  cases x; rfl

@[simp, grind =]
theorem elem_mapHom {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂)
    (α : Type u) (f : α → BVSet.{u, v} B₁) (val : α → B₁) (i : α) :
    (mapHom φ (mk α f val)).elem i = mapHom φ (f i) := rfl

@[simp, grind =]
theorem val_mapHom {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂)
    (α : Type u) (f : α → BVSet.{u, v} B₁) (val : α → B₁) (i : α) :
    (mapHom φ (mk α f val)).val i = φ (val i) := rfl

/-- Transport along the identity map leaves every Boolean-valued name unchanged. -/
@[simp, grind =]
theorem mapHom_id {B : Type v} (x : BVSet.{u, v} B) : mapHom id x = x := by
  induction x with
  | mk α f val ih =>
    simp only [mapHom_mk, id_eq]
    congr 1
    exact funext ih

/-- Composition law for recursive transport of Boolean-valued set names. -/
theorem mapHom_comp {B₁ : Type w₁} {B₂ : Type w₂} {B₃ : Type w₃}
    (ψ : B₂ → B₃) (φ : B₁ → B₂) (x : BVSet.{u, w₁} B₁) :
    mapHom (ψ ∘ φ) x = mapHom ψ (mapHom φ x) := by
  induction x with
  | mk α f val ih =>
    simp only [mapHom_mk, Function.comp_apply]
    congr 1
    exact funext ih

theorem mapHom_mapHom {B₁ : Type w₁} {B₂ : Type w₂} {B₃ : Type w₃}
    (ψ : B₂ → B₃) (φ : B₁ → B₂) (x : BVSet.{u, w₁} B₁) :
    mapHom ψ (mapHom φ x) = mapHom (ψ ∘ φ) x :=
  (mapHom_comp ψ φ x).symm

/-- Transport preserves syntactic ordinal rank. -/
@[simp, grind =]
theorem rank_mapHom {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂) (x : BVSet.{u, v} B₁) :
    rank (mapHom φ x) = rank x := by
  induction x with
  | mk α f val ih =>
    simp only [mapHom_mk, rank_mk, ih]

/-- Transport preserves the Boolean empty set. -/
@[simp, grind =]
theorem mapHom_empty {B₁ : Type v} {B₂ : Type w} (φ : B₁ → B₂) :
    mapHom φ (empty : BVSet.{u, v} B₁) = (empty : BVSet.{u, w} B₂) := by
  simp only [BVSet.empty_def, mapHom_mk]
  congr 1 <;> exact funext fun i ↦ i.elim

/-- Any top-preserving weight map commutes with Boolean unordered pairs. -/
@[simp, grind =]
theorem mapHom_pair {B₁ : Type v} {B₂ : Type w} [Top B₁] [Top B₂]
    {φ : B₁ → B₂} (hφ : φ ⊤ = ⊤) (x y : BVSet.{u, v} B₁) :
    mapHom φ (pair x y) = pair (mapHom φ x) (mapHom φ y) := by
  simp only [pair_def, mapHom_mk, hφ]
  congr 1
  ext b
  cases b.down <;> rfl

/-- Any top-preserving weight map commutes with Boolean singletons. -/
@[simp, grind =]
theorem mapHom_singleton {B₁ : Type v} {B₂ : Type w} [Top B₁] [Top B₂]
    {φ : B₁ → B₂} (hφ : φ ⊤ = ⊤) (x : BVSet.{u, v} B₁) :
    mapHom φ (singleton x) = singleton (mapHom φ x) :=
  mapHom_pair hφ x x

/-- Any top-preserving weight map preserves canonical `PSet` check names. -/
@[simp, grind =]
theorem mapHom_check {B₁ : Type v} {B₂ : Type w} [Top B₁] [Top B₂]
    {φ : B₁ → B₂} (hφ : φ ⊤ = ⊤) (x : PSet.{u}) :
    mapHom φ (check (B := B₁) x) = check (B := B₂) x := by
  induction x with
  | mk α A ih =>
    simp only [check_mk, mapHom_mk, hφ]
    congr 1
    exact funext ih

/-- Any top-preserving weight map preserves canonical `ZFSet` check names. -/
@[simp, grind =]
theorem mapHom_checkZF {B₁ : Type v} {B₂ : Type w} [Top B₁] [Top B₂]
    {φ : B₁ → B₂} (hφ : φ ⊤ = ⊤) (x : ZFSet.{u}) :
    mapHom φ (checkZF (B := B₁) x) = checkZF (B := B₂) x :=
  mapHom_check hφ x.out

/-- Term evaluation in `BVSet` commutes with weight transport along any map `φ : B₁ → B₂`. -/
theorem bvTermVal_mapHom {α : Type*} {B₁ : Type v} {B₂ : Type w}
    (φ : B₁ → B₂) (v : α → BVSet.{u, v} B₁) (t : Language.set.Term α) :
    bvTermVal (mapHom φ ∘ v) t = mapHom φ (bvTermVal v t) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

/-- Transport along an order isomorphism and its inverse cancels on `BVSet`. -/
@[simp, grind =]
theorem mapHom_orderIso_symm_apply {B₁ : Type v} {B₂ : Type w} [Preorder B₁] [Preorder B₂]
    (e : B₁ ≃o B₂) (x : BVSet.{u, v} B₁) :
    mapHom e.symm (mapHom e x) = x := by
  rw [mapHom_mapHom]
  have h : (e.symm ∘ e : B₁ → B₁) = id := funext e.symm_apply_apply
  rw [h, mapHom_id]

/-- Transport along an inverse order isomorphism and the forward isomorphism cancels on `BVSet`. -/
@[simp, grind =]
theorem mapHom_orderIso_apply_symm {B₁ : Type v} {B₂ : Type w} [Preorder B₁] [Preorder B₂]
    (e : B₁ ≃o B₂) (y : BVSet.{u, w} B₂) :
    mapHom e (mapHom e.symm y) = y := by
  rw [mapHom_mapHom]
  have h : (e ∘ e.symm : B₂ → B₂) = id := funext e.apply_symm_apply
  rw [h, mapHom_id]

/-- **Boolean Equality Transfer**: every order isomorphism `e : B₁ ≃o B₂` between complete
Boolean algebras commutes with `bvEq` via `mapHom e`. -/
theorem bvEq_mapHom_orderIso {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) (x y : BVSet.{u, v} B₁) :
    bvEq (mapHom e x) (mapHom e y) = e (bvEq x y) := by
  induction x generalizing y with
  | mk α f wf ih =>
    cases y with
    | mk β g wg =>
      rw [mapHom_mk, mapHom_mk, bvEq_mk, bvEq_mk]
      rw [map_inf e, map_iInf e, map_iInf e]
      congr 1
      · refine iInf_congr fun i ↦ ?_
        rw [orderIso_map_himp e, map_iSup e]
        congr 1
        refine iSup_congr fun j ↦ ?_
        rw [map_inf e, ih i (g j)]
      · refine iInf_congr fun j ↦ ?_
        rw [orderIso_map_himp e, map_iSup e]
        congr 1
        refine iSup_congr fun i ↦ ?_
        rw [map_inf e, ih i (g j)]

/-- **Boolean Membership Transfer**: every order isomorphism `e : B₁ ≃o B₂` between complete
Boolean algebras commutes with `bvMem` via `mapHom e`. -/
theorem bvMem_mapHom_orderIso {B₁ : Type v} {B₂ : Type w}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) (x y : BVSet.{u, v} B₁) :
    bvMem (mapHom e x) (mapHom e y) = e (bvMem x y) := by
  cases y with
  | mk β g wg =>
    rw [mapHom_mk, bvMem_mk, bvMem_mk, map_iSup e]
    refine iSup_congr fun j ↦ ?_
    rw [map_inf e, bvEq_mapHom_orderIso e x (g j)]

/-- **First-Order Formula Transfer**: every order isomorphism `e : B₁ ≃o B₂` between complete
Boolean algebras in the same universe commutes with recursive Boolean truth values `bvVal`. -/
theorem bvVal_mapHom_orderIso {α : Type*} {B₁ B₂ : Type u}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → BVSet.{u, u} B₁) (xs : Fin n → BVSet.{u, u} B₁) :
    bvVal φ (mapHom e ∘ v) (mapHom e ∘ xs) = e (bvVal φ v xs) := by
  induction φ with
  | falsum =>
    simp only [bvVal_falsum, map_bot]
  | equal t₁ t₂ =>
    have hsum : Sum.elim (mapHom e ∘ v) (mapHom e ∘ xs) = mapHom e ∘ Sum.elim v xs := by
      ext z; cases z <;> rfl
    simp only [bvVal_equal, hsum, bvTermVal_mapHom, bvEq_mapHom_orderIso]
  | rel R ts =>
    cases R
    have hsum : Sum.elim (mapHom e ∘ v) (mapHom e ∘ xs) = mapHom e ∘ Sum.elim v xs := by
      ext z; cases z <;> rfl
    simp only [bvVal_rel_mem, hsum, bvTermVal_mapHom, bvMem_mapHom_orderIso]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [bvVal_imp, ih₁, ih₂, orderIso_map_himp]
  | @all k ψ ih =>
    simp only [bvVal_all, map_iInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun a ↦ ?_
      have hsnoc : Fin.snoc (mapHom e ∘ xs) (mapHom e a) = mapHom e ∘ Fin.snoc xs a := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, Function.comp_apply]
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
      calc
        ⨅ b : BVSet.{u, u} B₂, bvVal ψ (mapHom e ∘ v) (Fin.snoc (mapHom e ∘ xs) b)
            ≤ bvVal ψ (mapHom e ∘ v) (Fin.snoc (mapHom e ∘ xs) (mapHom e a)) :=
          iInf_le _ (mapHom e a)
        _ = e (bvVal ψ v (Fin.snoc xs a)) := by rw [hsnoc, ih (Fin.snoc xs a)]
    · refine le_iInf fun b ↦ ?_
      have hsnoc : Fin.snoc (mapHom e ∘ xs) b = mapHom e ∘ Fin.snoc xs (mapHom e.symm b) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, Function.comp_apply, mapHom_orderIso_apply_symm]
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
      calc
        ⨅ a : BVSet.{u, u} B₁, e (bvVal ψ v (Fin.snoc xs a))
            ≤ e (bvVal ψ v (Fin.snoc xs (mapHom e.symm b))) := iInf_le _ (mapHom e.symm b)
        _ = bvVal ψ (mapHom e ∘ v) (Fin.snoc (mapHom e ∘ xs) b) := by
          rw [hsnoc, ih (Fin.snoc xs (mapHom e.symm b))]

end MapHom

end PaperLib.Forcing.BVSet

end BVSetTransfer

namespace PaperLib.Forcing

/-- **Sentence Truth Transfer**: an order isomorphism `e : B₁ ≃o B₂` between complete Boolean
algebras preserves closed Boolean truth values of every set-theoretic sentence. -/
theorem bvTruth_eq_of_orderIso {B₁ B₂ : Type u}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) (φ : SetSentence) :
    bvTruth (B := B₂) φ = e (bvTruth (B := B₁) φ) := by
  have hv : BVSet.mapHom e ∘ (Empty.elim : Empty → BVSet.{u, u} B₁) = Empty.elim := by
    ext x; exact x.elim
  have hxs : BVSet.mapHom e ∘ (Fin.elim0 : Fin 0 → BVSet.{u, u} B₁) = Fin.elim0 := by
    ext i; exact i.elim0
  rw [bvTruth_def, bvTruth_def, ← hv, ← hxs, BVSet.bvVal_mapHom_orderIso]

/-- In any Boolean completion `e : P → B` in the same universe as `P`, a condition `p` forces a
sentence `φ` if and only if `e p ≤ bvTruth (B := B) φ`. -/
theorem IsBooleanCompletion.le_bvTruth_iff_forcesSentence {P B : Type u} [Preorder P]
    [CompleteBooleanAlgebra B] {e : P → B} (he : IsBooleanCompletion e)
    (p : P) (φ : SetSentence) :
    e p ≤ bvTruth (B := B) φ ↔ ForcesSentence p φ := by
  rw [ForcesSentence_iff, ← he.toRegularOpenIso.le_iff_le,
    he.toRegularOpenIso_apply_e, ← bvTruth_eq_of_orderIso he.toRegularOpenIso φ]

/-- **Dense-Embedding Forcing Invariance**: every dense embedding `i : P → Q` preserves and
reflects sentence forcing (`ForcesSentence p φ ↔ ForcesSentence (i p) φ`). -/
theorem IsDenseEmbedding.forcesSentence_iff {P Q : Type u} [Preorder P] [Preorder Q]
    {i : P → Q} (hd : IsDenseEmbedding i) (p : P) (φ : SetSentence) :
    ForcesSentence (P := P) p φ ↔ ForcesSentence (P := Q) (i p) φ := by
  rw [ForcesSentence_iff, ForcesSentence_iff, ← hd.regularOpenOrderIso.le_iff_le,
    hd.regularOpenOrderIso_toRegularOpen,
    ← bvTruth_eq_of_orderIso hd.regularOpenOrderIso φ]

end PaperLib.Forcing

/-! ### Antichain mixing uniqueness and forcing fullness for `PName`s -/

section BVSetMixing

open Forcing.BVSet

namespace PaperLib.Forcing.BVSet

/-- **Uniqueness of Disjoint Mixing**: if `a : K → B` is pairwise disjoint and `y` agrees with
each `x k` on `a k`, then `y` agrees with `mix a x` on `⨆ k, a k`. -/
theorem le_bvEq_mix_unique {B : Type v} [CompleteBooleanAlgebra B] {K : Type u}
    {a : K → B} (ha : Pairwise (Disjoint on a)) (x : K → BVSet.{u, v} B)
    (y : BVSet.{u, v} B) (hy : ∀ k : K, a k ≤ bvEq y (x k)) :
    (⨆ k : K, a k) ≤ bvEq y (mix a x) := by
  refine iSup_le fun k ↦ ?_
  have hmx : a k ≤ bvEq (x k) (mix a x) := by
    rw [bvEq_symm]
    exact le_bvEq_mix ha x k
  exact (le_inf (hy k) hmx).trans (bvEq_trans y (x k) (mix a x))

/-- When a pairwise disjoint family `a : K → B` forms a partition of unity (`⨆ k, a k = ⊤`),
any name `y` agreeing with `x k` on `a k` is Boolean-equal to `mix a x` with truth value `⊤`. -/
theorem bvEq_mix_eq_top_of_iSup_eq_top {B : Type v} [CompleteBooleanAlgebra B] {K : Type u}
    {a : K → B} (ha : Pairwise (Disjoint on a)) (hsup : (⨆ k : K, a k) = ⊤)
    (x : K → BVSet.{u, v} B) (y : BVSet.{u, v} B) (hy : ∀ k : K, a k ≤ bvEq y (x k)) :
    bvEq y (mix a x) = ⊤ :=
  top_le_iff.mp (hsup ▸ le_bvEq_mix_unique ha x y hy)

/-- Images of an antichain `A : Set P` under `toRegularOpen` are pairwise disjoint as an
`A`-indexed family. -/
theorem pairwise_disjoint_toRegularOpen_of_isAntichain {P : Type u} [Preorder P]
    {A : Set P} (hA : IsAntichain (Compat (P := P)) A) :
    Pairwise (Disjoint on fun a : A ↦ toRegularOpen a.1) := by
  intro a b hab
  exact disjoint_toRegularOpen_iff.mpr (hA a.2 b.2 (Subtype.coe_ne_coe.mpr hab))

/-- **Antichain Mixing Lemma**: for any antichain `A : Set P` and family `x` of names over
`RegularOpenAlgebra P`, the mixed name agrees with `x p` on `toRegularOpen p.1`. -/
theorem le_bvEq_mix_antichain {P : Type u} [Preorder P] {A : Set P}
    (hA : IsAntichain (Compat (P := P)) A)
    (x : A → BVSet.{u, u} (RegularOpenAlgebra P)) (p : A) :
    toRegularOpen p.1 ≤ bvEq (mix (fun a : A ↦ toRegularOpen a.1) x) (x p) :=
  le_bvEq_mix (pairwise_disjoint_toRegularOpen_of_isAntichain hA) x p

/-- **Antichain Mixing Uniqueness**: any name `y` agreeing with `x a` on `toRegularOpen a.1`
for every `a : A` agrees with the antichain mix on `⨆ a : A, toRegularOpen a.1`. -/
theorem le_bvEq_mix_antichain_unique {P : Type u} [Preorder P] {A : Set P}
    (hA : IsAntichain (Compat (P := P)) A)
    (x : A → BVSet.{u, u} (RegularOpenAlgebra P))
    (y : BVSet.{u, u} (RegularOpenAlgebra P))
    (hy : ∀ a : A, toRegularOpen a.1 ≤ bvEq y (x a)) :
    (⨆ a : A, toRegularOpen a.1) ≤ bvEq y (mix (fun a : A ↦ toRegularOpen a.1) x) :=
  le_bvEq_mix_unique (pairwise_disjoint_toRegularOpen_of_isAntichain hA) x y hy

/-- On a maximal antichain `A : Set P`, any name `y` agreeing with `x a` on `toRegularOpen a.1`
for every `a : A` is Boolean-equal to the antichain mix with truth value `⊤`. -/
theorem bvEq_mix_maxAntichain_eq_top {P : Type u} [Preorder P] {A : Set P}
    (hA : IsMaxAntichain (Compat (P := P)) A)
    (x : A → BVSet.{u, u} (RegularOpenAlgebra P))
    (y : BVSet.{u, u} (RegularOpenAlgebra P))
    (hy : ∀ a : A, toRegularOpen a.1 ≤ bvEq y (x a)) :
    bvEq y (mix (fun a : A ↦ toRegularOpen a.1) x) = ⊤ := by
  have hsup : (⨆ a : A, toRegularOpen a.1) = ⊤ := by
    rw [← iSup_subtype' (p := fun p ↦ p ∈ A) (f := fun p _ ↦ toRegularOpen p)]
    exact (isMaxAntichain_compat_iff_partition_of_unity.mp hA).2.2
  exact bvEq_mix_eq_top_of_iSup_eq_top
    (pairwise_disjoint_toRegularOpen_of_isAntichain hA.1) hsup x y hy

end PaperLib.Forcing.BVSet

end BVSetMixing

namespace PaperLib.Forcing

/-- **Maximum Principle (Fullness) for `PName`s**: whenever a condition `p : P` forces an
existential formula `ψ.ex`, there exists a concrete `PName P` witness `u` forced by `p` to
satisfy `ψ`. -/
theorem Forces.exists_pname_of_forces_ex {P : Type u} [Preorder P] {α : Type*} {n : ℕ} {p : P}
    {ψ : Language.set.BoundedFormula α (n + 1)} {v : α → PName P} {xs : Fin n → PName P}
    (h : Forces p ψ.ex v xs) :
    ∃ u : PName P, Forces p ψ v (Fin.snoc xs u) := by
  have hle : toRegularOpen p ≤
      BVSet.bvVal ψ.ex (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet) :=
    Forces_iff.mp h
  obtain ⟨u₀, hu₀⟩ :=
    BVSet.bvVal_ex_witness ψ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)
  obtain ⟨u, hu⟩ := exists_pname_bvEq_eq_top u₀
  refine ⟨u, Forces_iff.mpr ?_⟩
  have hcongr :
      BVSet.bvVal ψ (fun a ↦ (v a).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) u.toBVSet) =
      BVSet.bvVal ψ (fun a ↦ (v a).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) u₀) :=
    (BVSet.isExtensional_bvVal_snoc ψ _ _).congr_eq hu
  have hsnoc : (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ PName P) xs u i).toBVSet) =
      Fin.snoc (fun i ↦ (xs i).toBVSet) u.toBVSet := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  rw [hsnoc, hcongr, ← hu₀]
  exact hle

/-- **Fullness Characterization of Existential Forcing**: `p` forces `∃ x, ψ(x)` if and only if
there exists a `PName P` witness `u` such that `p` forces `ψ(u)`. -/
theorem Forces.forces_ex_iff_exists_pname {P : Type u} [Preorder P] {α : Type*} {n : ℕ} {p : P}
    {ψ : Language.set.BoundedFormula α (n + 1)} {v : α → PName P} {xs : Fin n → PName P} :
    Forces p ψ.ex v xs ↔ ∃ u : PName P, Forces p ψ v (Fin.snoc xs u) := by
  refine ⟨Forces.exists_pname_of_forces_ex, ?_⟩
  rintro ⟨u, hu⟩
  rw [Forces_iff, BVSet.bvVal_ex]
  have hsnoc : (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ PName P) xs u i).toBVSet) =
      Fin.snoc (fun i ↦ (xs i).toBVSet) u.toBVSet := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have hle : toRegularOpen p ≤
      BVSet.bvVal ψ (fun a ↦ (v a).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) u.toBVSet) := by
    rw [← hsnoc]
    exact Forces_iff.mp hu
  exact hle.trans (le_iSup (fun a ↦ BVSet.bvVal ψ (fun b ↦ (v b).toBVSet)
    (Fin.snoc (fun i ↦ (xs i).toBVSet) a)) u.toBVSet)

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma disjoint_toRegularOpen_false_true_binaryTreeCond :
    Disjoint (toRegularOpen (⟨[false]⟩ : BinaryTreeCond))
      (toRegularOpen (⟨[true]⟩ : BinaryTreeCond)) := by
  rw [disjoint_toRegularOpen_iff]
  rintro ⟨r, hrf, hrt⟩
  have hf : [false] <+: r.val := hrf
  have ht : [true] <+: r.val := hrt
  rcases hf with ⟨t₁, ht₁⟩
  rcases ht with ⟨t₂, ht₂⟩
  have heq : false :: t₁ = true :: t₂ := ht₁.trans ht₂.symm
  exact Bool.false_ne_true (List.cons.inj heq).1

/-- Positive non-vacuity witness on `BinaryTreeCond`: `toRegularOpen` is a Boolean completion
into a nontrivial complete Boolean algebra, and mixing `checkZF ∅` on `[false]` with
`checkZF {∅}` on `[true]` yields a name whose Boolean equality values with `checkZF ∅` and
`checkZF {∅}` are exactly `toRegularOpen ⟨[false]⟩` and `toRegularOpen ⟨[true]⟩` (hence distinct
and strictly between `⊥` and `⊤`). -/
private theorem binaryTreeCond_completion_and_mix_witness :
    IsBooleanCompletion (toRegularOpen (P := BinaryTreeCond)) ∧
      Nontrivial (RegularOpenAlgebra BinaryTreeCond) ∧
      ∃ m : BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond),
        BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) =
          toRegularOpen (⟨[false]⟩ : BinaryTreeCond) ∧
        BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) =
          toRegularOpen (⟨[true]⟩ : BinaryTreeCond) ∧
        BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) ≠
          BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) := by
  refine ⟨isBooleanCompletion_toRegularOpen BinaryTreeCond,
    nontrivial_regularOpenAlgebra_binaryTreeCond, ?_⟩
  let a : Bool → RegularOpenAlgebra BinaryTreeCond :=
    fun b ↦ toRegularOpen (⟨[b]⟩ : BinaryTreeCond)
  let x : Bool → BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond) :=
    fun b ↦ cond b (BVSet.checkZF ({∅} : ZFSet.{0})) (BVSet.checkZF (∅ : ZFSet.{0}))
  have ha : Pairwise (Disjoint on a) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact disjoint_toRegularOpen_false_true_binaryTreeCond
    · exact disjoint_toRegularOpen_false_true_binaryTreeCond.symm
    · exact (hne rfl).elim
  let m : BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond) := BVSet.mix a x
  have hm0 : a false ≤ BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) :=
    BVSet.le_bvEq_mix ha x false
  have hm1 : a true ≤ BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) :=
    BVSet.le_bvEq_mix ha x true
  have hne_zf : (∅ : ZFSet.{0}) ≠ ({∅} : ZFSet.{0}) := by
    intro h
    have hmem : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty _ hmem
  have hdisj_eq :
      BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) ⊓
        BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) = ⊥ := by
    refine le_bot_iff.mp ?_
    have h1 : BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) =
        BVSet.bvEq (BVSet.checkZF (∅ : ZFSet.{0})) m := BVSet.bvEq_symm _ _
    rw [h1]
    exact (BVSet.bvEq_trans _ m _).trans (BVSet.bvEq_checkZF_of_ne hne_zf).le
  have hcompl_true : (a true)ᶜ = a false :=
    IsCompl.compl_eq ⟨disjoint_toRegularOpen_false_true_binaryTreeCond.symm,
      codisjoint_iff.mpr (by rw [sup_comm]; exact sup_toRegularOpen_false_true_binaryTreeCond)⟩
  have hcompl_false : (a false)ᶜ = a true :=
    IsCompl.compl_eq ⟨disjoint_toRegularOpen_false_true_binaryTreeCond,
      codisjoint_iff.mpr sup_toRegularOpen_false_true_binaryTreeCond⟩
  have heq0 : BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) = a false := by
    refine le_antisymm ?_ hm0
    have hle_c : BVSet.bvEq m (BVSet.checkZF (∅ : ZFSet.{0})) ≤ (a true)ᶜ := by
      refine Disjoint.le_compl_right (disjoint_iff.mpr (le_bot_iff.mp ?_))
      exact (inf_le_inf_left _ hm1).trans hdisj_eq.le
    simpa only [hcompl_true] using hle_c
  have heq1 : BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) = a true := by
    refine le_antisymm ?_ hm1
    have hle_c : BVSet.bvEq m (BVSet.checkZF ({∅} : ZFSet.{0})) ≤ (a false)ᶜ := by
      refine Disjoint.le_compl_right (disjoint_iff.mpr (le_bot_iff.mp ?_))
      rw [inf_comm]
      exact (inf_le_inf_right _ hm0).trans hdisj_eq.le
    simpa only [hcompl_false] using hle_c
  refine ⟨m, heq0, heq1, ?_⟩
  intro heq
  rw [heq0, heq1] at heq
  have hbot : a false = ⊥ := by
    have hd := disjoint_iff.mp disjoint_toRegularOpen_false_true_binaryTreeCond
    dsimp only [a] at heq
    rw [← heq, inf_idem] at hd
    exact hd
  exact toRegularOpen_ne_bot (⟨[false]⟩ : BinaryTreeCond) hbot

/-- Positive non-vacuity witness on `CohenPoset ℕ`: its regular open algebra is nontrivial and
`toRegularOpen` is a Boolean completion. -/
private theorem cohenPoset_nat_completion_witness :
    IsBooleanCompletion (toRegularOpen (P := CohenPoset ℕ)) ∧
      Nontrivial (RegularOpenAlgebra (CohenPoset ℕ)) :=
  ⟨isBooleanCompletion_toRegularOpen (CohenPoset ℕ),
    Heyting.Regular.instNontrivial⟩

/-- Sharpness witness: on the non-separative linear preorder `ℕ`, `toRegularOpen` is still a
Boolean completion even though it is not injective. -/
private theorem nat_completion_not_injective_witness :
    IsBooleanCompletion (toRegularOpen (P := ℕ)) ∧
      ¬ Function.Injective (toRegularOpen (P := ℕ)) :=
  ⟨isBooleanCompletion_toRegularOpen ℕ, not_injective_toRegularOpen_nat⟩

end Witnesses

end PaperLib.Forcing

end
