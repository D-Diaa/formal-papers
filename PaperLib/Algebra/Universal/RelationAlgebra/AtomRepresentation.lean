module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import Mathlib.Order.Atoms.Finite

import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Jónsson–Tarski Atom-Pair Representations and Finite Simple Representations

This module develops the Jónsson–Tarski atom-pair representation
`PaperLib.RelationAlgebra.atomPairMap` of atomic and finite relation algebras together with the
finite composition-free representation of finite simple relation algebras, proved under standard
Lean axioms.

Given a relation algebra `α`, its subtype of Boolean atoms `PaperLib.RelationAlgebra.Atom α`
carries a natural involutive converse operation and subidentity domain and codomain projections.
The Jónsson–Tarski atom-pair map sends each element `s : α` to the binary relation
`{(a, b) : Atom α × Atom α | b ≤ a * s}` inside `FullRelAlgebra (Atom α)`. We prove that:

1. `atomPairMap` is monotone for every relation algebra, and reflects order (`atomPairMap_le_iff`)
   and is injective (`atomPairMap_injective`) whenever `α` is atomic (in particular whenever `α` is
   finite), witnessed on `¬ s ≤ t` by pairs `(dom a, a)` for atoms `a ≤ s \ t`.
2. `atomPairMap` preserves `⊥`, `⊔`, finite suprema, `1`, and `star`, satisfies lax composition
   `atomPairMap s * atomPairMap t ≤ atomPairMap (s * t)` in general, and preserves `*` (and monoid
   powers) whenever `α` satisfies the descending chain condition (`WellFoundedLT α`) or is finite.
3. `atomPairMap ⊤` equals the supremum `⨆ s, atomPairMap s`, defines an equivalence relation on
   `Atom α`, and on an atomic relation algebra equals `⊤` if and only if `α` is a subsingleton or
   integral (`atomPairMap_top_eq_top_iff`), witnessed negatively on `FullRelAlgebra (Fin 2)`.
4. Every finite simple relation algebra admits a nonempty finite base `Fin N` and a surjective
   pair-labeling `π : Fin N × Fin N → Atom α` mapping the diagonal onto subidentity atoms and
   interchanging converse with pair transposition (`exists_surjective_atom_labeling`), inducing a
   finite composition-free embedding into `FullRelAlgebra (Fin N)` preserving `⊥`, `⊤`, `ᶜ`, `⊔`,
   `⊓`, `1`, and `star` (`exists_finite_noComp_embedding`), while simplicity is indispensable as
   shown on `Bool × Bool` (`not_exists_top_one_injective_bool_prod_bool`).

## Main declarations

- `PaperLib.RelationAlgebra.Atom`, `PaperLib.RelationAlgebra.instFiniteAtom`,
  `PaperLib.RelationAlgebra.Atom.instStar`, `PaperLib.RelationAlgebra.Atom.dom`,
  `PaperLib.RelationAlgebra.Atom.cod`: subtype of Boolean atoms of a relation algebra with
  converse, domain, and codomain operations.
- `PaperLib.RelationAlgebra.atomPairMap`, `PaperLib.RelationAlgebra.mem_atomPairMap`,
  `PaperLib.RelationAlgebra.atomPairMap_mono`,
  `PaperLib.RelationAlgebra.exists_mem_atomPairMap_sdiff_of_not_le`,
  `PaperLib.RelationAlgebra.atomPairMap_le_iff`, `PaperLib.RelationAlgebra.atomPairMap_injective`,
  `PaperLib.RelationAlgebra.atomPairOrderEmbedding`: the Jónsson–Tarski atom-pair map and its
  order embedding on atomic relation algebras.
- `PaperLib.RelationAlgebra.atomPairMap_bot`, `PaperLib.RelationAlgebra.atomPairMap_sup`,
  `PaperLib.RelationAlgebra.atomPairMap_finset_sup`, `PaperLib.RelationAlgebra.atomPairMap_one`,
  `PaperLib.RelationAlgebra.atomPairMap_star`, `PaperLib.RelationAlgebra.atomPairMap_mul_le`,
  `PaperLib.RelationAlgebra.atomPairMap_mul_of_wellFoundedLT`,
  `PaperLib.RelationAlgebra.atomPairMap_mul`, `PaperLib.RelationAlgebra.atomPairMap_pow`:
  preservation of positive operations under `atomPairMap`.
- `PaperLib.RelationAlgebra.atomPairMap_top_eq_iSup`,
  `PaperLib.RelationAlgebra.equivalence_atomPairMap_top`,
  `PaperLib.RelationAlgebra.atomPairMapTopSetoid`,
  `PaperLib.RelationAlgebra.atomPairMap_top_eq_top_iff`,
  `PaperLib.RelationAlgebra.atomPairMap_top_ne_top_fullRelAlgebra_fin2`,
  `PaperLib.RelationAlgebra.atomPairMap_compl_bot_ne_fullRelAlgebra_fin2`: equivalence-relation
  structure of `atomPairMap ⊤`, characterization of integrality, and non-integral sharpness on
  `Fin 2`.
- `PaperLib.RelationAlgebra.atomLabelingMap`,
  `PaperLib.RelationAlgebra.atomLabelingBoundedLatticeHom`,
  `PaperLib.RelationAlgebra.exists_surjective_atom_labeling`,
  `PaperLib.RelationAlgebra.exists_finite_noComp_embedding`,
  `PaperLib.RelationAlgebra.exists_finite_noComp_equiv_embedding`,
  `PaperLib.RelationAlgebra.not_exists_top_one_injective_bool_prod_bool`: atom-labeling
  representations, composition-free finite representations of finite relation algebras into
  `EquivRelAlgebra` (and into square `FullRelAlgebra` when simple), and failure of square
  representations on `Bool × Bool`.

## References

- Bjarni Jónsson and Alfred Tarski, *Boolean algebras with operators, Part I*, American Journal
  of Mathematics 73(4) (1951), 891–939, doi:10.2307/2372123.
- Bjarni Jónsson and Alfred Tarski, *Boolean algebras with operators, Part II*, American Journal
  of Mathematics 74(1) (1952), 127–162, doi:10.2307/2372074.
- Robin Hirsch and Ian Hodkinson, *Relation Algebras by Games*, Studies in Logic and the
  Foundations of Mathematics 147, Elsevier, 2002, ISBN:978-0-444-50932-1.
-/

public section

universe u v

namespace PaperLib

namespace RelationAlgebra

/-! ### Section 1: Atoms of a Relation Algebra and Domain/Converse Calculus -/

/-- The subtype `At(α)` of atoms of the underlying Boolean algebra of a relation algebra `α`. -/
abbrev Atom (α : Type u) [RelationAlgebra α] : Type u :=
  {a : α // IsAtom a}

/-- A finite relation algebra has finitely many atoms. -/
instance instFiniteAtom {α : Type u} [RelationAlgebra α] [Finite α] : Finite (Atom α) :=
  Subtype.finite

section AtomCalculus

variable {α : Type u} [RelationAlgebra α]

/-- Every atom in `Atom α` is distinct from `⊥`. -/
theorem Atom.ne_bot (a : Atom α) : a.1 ≠ ⊥ :=
  a.2.ne_bot

/-- Two atoms `a, b : Atom α` satisfy `a.1 ≤ b.1` if and only if `a = b`. -/
theorem Atom.le_iff_eq {a b : Atom α} : a.1 ≤ b.1 ↔ a = b :=
  ⟨fun h ↦ Subtype.ext ((b.2.le_iff_eq a.2.ne_bot).mp h), fun h ↦ h ▸ le_rfl⟩

/-- On a subsingleton relation algebra, the atom type `Atom α` is empty. -/
theorem isEmpty_atom_of_subsingleton [Subsingleton α] : IsEmpty (Atom α) :=
  ⟨fun a ↦ a.2.ne_bot (Subsingleton.elim a.1 ⊥)⟩

/-- On an atomic relation algebra `α`, `Atom α` is nonempty if and only if `α` is nontrivial. -/
theorem nonempty_atom_iff [IsAtomic α] : Nonempty (Atom α) ↔ Nontrivial α := by
  refine ⟨fun ⟨a⟩ ↦ ⟨⟨a.1, ⊥, a.2.ne_bot⟩⟩, fun _ ↦ ?_⟩
  obtain ⟨a, ha, _⟩ := (eq_bot_or_exists_atom_le (⊤ : α)).resolve_left top_ne_bot
  exact ⟨⟨a, ha⟩⟩

/-- Relational converse restricts to an operation on `Atom α`. -/
instance Atom.instStar : Star (Atom α) where
  star a := ⟨star a.1, isAtom_star_iff.mpr a.2⟩

/-- Converse on `Atom α` is involutive. -/
instance Atom.instInvolutiveStar : InvolutiveStar (Atom α) where
  star_involutive a := Subtype.ext (star_star a.1)

/-- Coercing `star a` for `a : Atom α` to `α` computes `star a.1`. -/
@[simp, grind =]
theorem Atom.coe_star (a : Atom α) : (star a : Atom α).1 = star a.1 :=
  rfl

/-- Converse packaged as a self-inverse equivalence on `Atom α`. -/
@[expose]
def Atom.starEquiv : Atom α ≃ Atom α :=
  Equiv.Perm.star

/-- Applying `Atom.starEquiv` computes relational converse on `Atom α`. -/
@[simp]
theorem Atom.starEquiv_apply (a : Atom α) : Atom.starEquiv a = star a :=
  rfl

/-- Subidentity domain atom `dom a.1` associated with an atom `a : Atom α`. -/
@[expose]
def Atom.dom (a : Atom α) : Atom α :=
  ⟨RelationAlgebra.dom a.1, isAtom_dom a.2⟩

/-- Subidentity codomain atom `cod a.1` associated with an atom `a : Atom α`. -/
@[expose]
def Atom.cod (a : Atom α) : Atom α :=
  ⟨RelationAlgebra.cod a.1, isAtom_cod a.2⟩

/-- Underlying element of `Atom.dom a` is `RelationAlgebra.dom a.1`. -/
@[simp, grind =]
theorem Atom.coe_dom (a : Atom α) : a.dom.1 = RelationAlgebra.dom a.1 :=
  rfl

/-- Underlying element of `Atom.cod a` is `RelationAlgebra.cod a.1`. -/
@[simp, grind =]
theorem Atom.coe_cod (a : Atom α) : a.cod.1 = RelationAlgebra.cod a.1 :=
  rfl

/-- Every domain atom `a.dom` lies below the multiplicative identity `1`. -/
theorem Atom.dom_le_one (a : Atom α) : a.dom.1 ≤ 1 :=
  RelationAlgebra.dom_le_one a.1

/-- Every codomain atom `a.cod` lies below the multiplicative identity `1`. -/
theorem Atom.cod_le_one (a : Atom α) : a.cod.1 ≤ 1 :=
  RelationAlgebra.cod_le_one a.1

/-- The codomain atom of `a` equals the domain atom of `star a`. -/
theorem Atom.cod_eq_dom_star (a : Atom α) : a.cod = (star a).dom :=
  Subtype.ext (RelationAlgebra.cod_eq_dom_star a.1)

/-- The domain atom of `a` equals the codomain atom of `star a`. -/
theorem Atom.dom_eq_cod_star (a : Atom α) : a.dom = (star a).cod :=
  Subtype.ext (RelationAlgebra.dom_eq_cod_star a.1)

/-- For any elements `a, s : α`, `a ≤ dom a * s` holds if and only if `a ≤ s`. -/
theorem le_dom_mul_iff {a s : α} : a ≤ dom a * s ↔ a ≤ s :=
  ⟨fun h ↦ h.trans ((mul_mono_left (dom_le_one a)).trans (one_mul s).le),
    fun h ↦ (le_dom_mul_self a).trans (mul_mono_right h)⟩

private theorem isAtom_le_iff_inf_ne_bot {x u : α} (hx : IsAtom x) : x ≤ u ↔ x ⊓ u ≠ ⊥ := by
  rw [← not_iff_not, hx.not_le_iff_disjoint, disjoint_iff, Classical.not_not]

end AtomCalculus

/-! ### Section 2: The Jónsson–Tarski Atom-Pair Map and Order Reflection -/

/-- The *Jónsson–Tarski atom-pair map* sending an element `s : α` of a relation algebra to the
binary relation `{(a, b) : Atom α × Atom α | b.1 ≤ a.1 * s}` in `FullRelAlgebra (Atom α)`. -/
@[expose]
def atomPairMap {α : Type u} [RelationAlgebra α] (s : α) : FullRelAlgebra (Atom α) :=
  FullRelAlgebra.ofSetRel {p : Atom α × Atom α | p.2.1 ≤ p.1.1 * s}

section AtomPairOrder

variable {α : Type u} [RelationAlgebra α]

/-- Unfolding identity for `atomPairMap`. -/
theorem atomPairMap_def (s : α) :
    atomPairMap s = FullRelAlgebra.ofSetRel {p : Atom α × Atom α | p.2.1 ≤ p.1.1 * s} :=
  rfl

/-- Underlying binary set relation of `atomPairMap s`. -/
@[simp, grind =]
theorem toSetRel_atomPairMap (s : α) :
    (atomPairMap s).toSetRel = {p : Atom α × Atom α | p.2.1 ≤ p.1.1 * s} :=
  rfl

/-- A pair `p = (a, b)` of atoms belongs to `atomPairMap s` iff `b.1 ≤ a.1 * s`. -/
@[simp, grind =]
theorem mem_atomPairMap {s : α} {p : Atom α × Atom α} :
    p ∈ atomPairMap s ↔ p.2.1 ≤ p.1.1 * s :=
  Iff.rfl

/-- For every atom `a : Atom α` and element `s : α`, `(a.dom, a) ∈ atomPairMap s ↔ a.1 ≤ s`. -/
theorem dom_pair_mem_atomPairMap_iff {a : Atom α} {s : α} :
    (a.dom, a) ∈ atomPairMap s ↔ a.1 ≤ s :=
  le_dom_mul_iff

/-- Every atom `a : Atom α` satisfies `(a.dom, a) ∈ atomPairMap a.1`. -/
theorem dom_pair_mem_atomPairMap_self (a : Atom α) : (a.dom, a) ∈ atomPairMap a.1 :=
  le_dom_mul_self a.1

/-- Monotonicity of the Jónsson–Tarski atom-pair map `atomPairMap`. -/
theorem atomPairMap_mono : Monotone (atomPairMap : α → FullRelAlgebra (Atom α)) :=
  fun _ _ hst _ hp ↦ (mem_atomPairMap.mp hp).trans (mul_mono_right hst)

/-- In an atomic relation algebra, whenever `¬ s ≤ t`, there exists an atom pair `(d, b)` belonging
to `atomPairMap s` and not to `atomPairMap t`. -/
theorem exists_mem_atomPairMap_sdiff_of_not_le [IsAtomic α] {s t : α} (hst : ¬ s ≤ t) :
    ∃ p : Atom α × Atom α, p ∈ atomPairMap s ∧ p ∉ atomPairMap t := by
  have hsdiff : s \ t ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hst
  obtain ⟨a, ha, ha_le⟩ := (eq_bot_or_exists_atom_le (s \ t)).resolve_left hsdiff
  obtain ⟨has, hdisj⟩ := le_sdiff.mp ha_le
  let b : Atom α := ⟨a, ha⟩
  exact ⟨(b.dom, b), dom_pair_mem_atomPairMap_iff.mpr has,
    dom_pair_mem_atomPairMap_iff.not.mpr (ha.not_le_iff_disjoint.mpr hdisj)⟩

/-- On an atomic relation algebra, `atomPairMap` reflects and preserves the lattice order. -/
@[simp]
theorem atomPairMap_le_iff [IsAtomic α] {s t : α} :
    atomPairMap s ≤ atomPairMap t ↔ s ≤ t :=
  ⟨fun h ↦ by_contra fun hst ↦
      let ⟨_, hps, hpt⟩ := exists_mem_atomPairMap_sdiff_of_not_le hst
      hpt (h hps),
    fun h ↦ atomPairMap_mono h⟩

/-- On an atomic relation algebra, `atomPairMap` is injective. -/
theorem atomPairMap_injective [IsAtomic α] :
    Function.Injective (atomPairMap : α → FullRelAlgebra (Atom α)) :=
  fun _ _ h ↦ le_antisymm (atomPairMap_le_iff.mp h.le) (atomPairMap_le_iff.mp h.ge)

/-- Equality characterization of `atomPairMap` on an atomic relation algebra. -/
theorem atomPairMap_inj [IsAtomic α] {s t : α} :
    atomPairMap s = atomPairMap t ↔ s = t :=
  atomPairMap_injective.eq_iff

variable (α) in
/-- The Jónsson–Tarski atom-pair map packaged as an order embedding on an atomic relation
algebra. -/
@[expose]
def atomPairOrderEmbedding [IsAtomic α] :
    α ↪o FullRelAlgebra (Atom α) where
  toFun := atomPairMap
  inj' := atomPairMap_injective
  map_rel_iff' := atomPairMap_le_iff

/-- Applying `atomPairOrderEmbedding α` computes `atomPairMap`. -/
@[simp]
theorem atomPairOrderEmbedding_apply [IsAtomic α] (s : α) :
    atomPairOrderEmbedding α s = atomPairMap s :=
  rfl

end AtomPairOrder

/-! ### Section 3: Positive Reduct Preservation and the Equivalence Structure of `atomPairMap ⊤` -/

section PositiveHomomorphism

variable {α : Type u} [RelationAlgebra α]

/-- `atomPairMap` maps `⊥` to `⊥`. -/
@[simp]
theorem atomPairMap_bot : atomPairMap (⊥ : α) = ⊥ :=
  FullRelAlgebra.ext_mem fun ⟨_, b⟩ ↦ by simp [b.2.ne_bot]

/-- On an atomic relation algebra, `atomPairMap s = ⊥` holds if and only if `s = ⊥`. -/
theorem atomPairMap_eq_bot_iff [IsAtomic α] {s : α} : atomPairMap s = ⊥ ↔ s = ⊥ := by
  rw [← atomPairMap_bot, atomPairMap_inj]

/-- `atomPairMap` preserves binary joins `⊔`. -/
@[simp]
theorem atomPairMap_sup (s t : α) : atomPairMap (s ⊔ t) = atomPairMap s ⊔ atomPairMap t :=
  FullRelAlgebra.ext_mem fun ⟨_, b⟩ ↦ by
    simp only [mem_atomPairMap, FullRelAlgebra.mem_sup, mul_sup,
      BooleanAlgebra.isAtom_le_sup_iff b.2]

/-- `atomPairMap` preserves finite `Finset.sup` joins. -/
theorem atomPairMap_finset_sup {ι : Type*} (S : Finset ι) (f : ι → α) :
    atomPairMap (S.sup f) = S.sup fun i ↦ atomPairMap (f i) := by
  induction S using Finset.cons_induction_on with
  | empty => simp
  | cons i S _ ih => rw [Finset.sup_cons, Finset.sup_cons, atomPairMap_sup, ih]

/-- `atomPairMap` maps the multiplicative identity `1` to the diagonal relation `1`. -/
@[simp]
theorem atomPairMap_one : atomPairMap (1 : α) = 1 :=
  FullRelAlgebra.ext_mem fun ⟨a, b⟩ ↦ by
    simp only [mem_atomPairMap, mul_one, FullRelAlgebra.mem_one, Atom.le_iff_eq, eq_comm]

/-- `atomPairMap` intertwines relational converse `star` with converse in `FullRelAlgebra`. -/
@[simp]
theorem atomPairMap_star (s : α) : atomPairMap (star s) = star (atomPairMap s) :=
  FullRelAlgebra.ext_mem fun ⟨a, b⟩ ↦ by
    simp only [mem_atomPairMap, FullRelAlgebra.mem_star]
    rw [isAtom_le_iff_inf_ne_bot b.2, isAtom_le_iff_inf_ne_bot a.2]
    exact not_congr (inf_mul_eq_bot_iff a.1 b.1 s).symm

/-- Lax multiplicativity of `atomPairMap`: in every relation algebra,
`atomPairMap s * atomPairMap t ≤ atomPairMap (s * t)`. -/
theorem atomPairMap_mul_le (s t : α) :
    atomPairMap s * atomPairMap t ≤ atomPairMap (s * t) := by
  rintro ⟨a, c⟩ hmem
  rcases FullRelAlgebra.mem_mul.mp hmem with ⟨b, hab, hbc⟩
  exact mem_atomPairMap.mpr <| hbc.trans ((mul_mono_left hab).trans (mul_assoc a.1 s t).le)

/-- In any relation algebra satisfying the descending chain condition (`WellFoundedLT α`),
`atomPairMap` preserves relational composition `*`. -/
theorem atomPairMap_mul_of_wellFoundedLT [WellFoundedLT α] (s t : α) :
    atomPairMap (s * t) = atomPairMap s * atomPairMap t := by
  refine le_antisymm (fun ⟨a, c⟩ hac ↦ ?_) (atomPairMap_mul_le s t)
  have hle : c.1 ≤ (a.1 * s) * t := (mul_assoc a.1 s t) ▸ mem_atomPairMap.mp hac
  rw [← BooleanAlgebra.sup_atomsBelow (a.1 * s), finset_sup_mul] at hle
  obtain ⟨b, hb_mem, hcb⟩ := (BooleanAlgebra.isAtom_le_finset_sup_iff c.2).mp hle
  exact FullRelAlgebra.mem_mul.mpr ⟨b, BooleanAlgebra.mem_atomsBelow.mp hb_mem, hcb⟩

/-- On a finite relation algebra, `atomPairMap` preserves relational composition `*`. -/
@[simp]
theorem atomPairMap_mul [Finite α] (s t : α) :
    atomPairMap (s * t) = atomPairMap s * atomPairMap t :=
  atomPairMap_mul_of_wellFoundedLT s t

/-- On a finite relation algebra, `atomPairMap` preserves monoid powers `s ^ n`. -/
theorem atomPairMap_pow [Finite α] (s : α) (n : ℕ) :
    atomPairMap (s ^ n) = atomPairMap s ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, atomPairMap_mul, ih]

/-- In every relation algebra, `atomPairMap ⊤` equals the indexed supremum `⨆ s, atomPairMap s`. -/
theorem atomPairMap_top_eq_iSup : atomPairMap (⊤ : α) = ⨆ s : α, atomPairMap s :=
  le_antisymm (le_iSup atomPairMap (⊤ : α)) (iSup_le fun _ ↦ atomPairMap_mono le_top)

/-- The relation `(a, b) ∈ atomPairMap ⊤` is an equivalence relation on `Atom α`. -/
theorem equivalence_atomPairMap_top :
    Equivalence (fun a b : Atom α ↦ (a, b) ∈ atomPairMap (⊤ : α)) where
  refl a := atomPairMap_mono (le_top : (1 : α) ≤ ⊤) <| by
    rw [atomPairMap_one]
    exact FullRelAlgebra.mem_one.mpr rfl
  symm {a b} hab := by
    have hstar : (b, a) ∈ star (atomPairMap (⊤ : α)) := FullRelAlgebra.mem_star.mpr hab
    rwa [← atomPairMap_star, star_top] at hstar
  trans {a b c} hab hbc :=
    atomPairMap_mono (le_top : (⊤ : α) * ⊤ ≤ ⊤) <|
      atomPairMap_mul_le (⊤ : α) ⊤ (FullRelAlgebra.mem_mul.mpr ⟨b, hab, hbc⟩)

variable (α) in
/-- Canonical `Setoid` on `Atom α` induced by the equivalence relation `atomPairMap ⊤`. -/
@[expose]
def atomPairMapTopSetoid : Setoid (Atom α) where
  r a b := (a, b) ∈ atomPairMap (⊤ : α)
  iseqv := equivalence_atomPairMap_top

/-- On any atomic relation algebra `α`, `atomPairMap` preserves relational composition `*`. -/
theorem atomPairMap_mul_of_isAtomic [IsAtomic α] (s t : α) :
    atomPairMap (s * t) = atomPairMap s * atomPairMap t := by
  refine le_antisymm (fun ⟨a, b⟩ hab ↦ ?_) (atomPairMap_mul_le s t)
  have hb_le : b.1 ≤ a.1 * s * t := (mul_assoc a.1 s t) ▸ mem_atomPairMap.mp hab
  have hb_ne : b.1 ⊓ (a.1 * s * t) ≠ ⊥ := by
    rw [inf_eq_left.mpr hb_le]
    exact b.2.ne_bot
  have has_ne : a.1 * s ⊓ (b.1 * star t) ≠ ⊥ :=
    (inf_mul_eq_bot_iff b.1 (a.1 * s) t).not.mp hb_ne
  obtain ⟨c, hc, hc_le⟩ :=
    (eq_bot_or_exists_atom_le (a.1 * s ⊓ (b.1 * star t))).resolve_left has_ne
  have hca : c ≤ a.1 * s := hc_le.trans inf_le_left
  have hcb : c ≤ b.1 * star t := hc_le.trans inf_le_right
  have hc_ne : c ⊓ (b.1 * star t) ≠ ⊥ := by
    rw [inf_eq_left.mpr hcb]
    exact hc.ne_bot
  have hbc_ne : b.1 ⊓ (c * t) ≠ ⊥ := by
    have hpeirce := (inf_mul_eq_bot_iff c b.1 (star t)).not.mp hc_ne
    rwa [star_star] at hpeirce
  have hbc : b.1 ≤ c * t :=
    by_contra fun hnot ↦ hbc_ne (disjoint_iff.mp (b.2.not_le_iff_disjoint.mp hnot))
  exact FullRelAlgebra.mem_mul.mpr ⟨⟨c, hc⟩, hca, hbc⟩

/-- The *generalized Jónsson–Tarski atom-pair map* sending `s : α` to the binary relation
`{(a, b) : Atom α × Atom α | b.1 ≤ a.1 * s}` inside the generalized proper set relation algebra
`EquivRelAlgebra (atomPairMapTopSetoid α)` on the equivalence relation `atomPairMap ⊤`. -/
@[expose]
def atomPairEquivMap (s : α) : EquivRelAlgebra (atomPairMapTopSetoid α) :=
  EquivRelAlgebra.ofSetRel (atomPairMapTopSetoid α) (atomPairMap s).toSetRel

/-- Underlying binary relation of `atomPairEquivMap s` equals `(atomPairMap s).toSetRel`. -/
@[simp, grind =]
theorem toSetRel_atomPairEquivMap (s : α) :
    (atomPairEquivMap s).toSetRel = (atomPairMap s).toSetRel :=
  EquivRelAlgebra.toSetRel_ofSetRel_of_subset (atomPairMap_mono (le_top : s ≤ ⊤))

/-- Pair membership in `atomPairEquivMap s` holds iff `p.2.1 ≤ p.1.1 * s`. -/
@[simp, grind =]
theorem mem_atomPairEquivMap {s : α} {p : Atom α × Atom α} :
    p ∈ atomPairEquivMap s ↔ p.2.1 ≤ p.1.1 * s := by
  rw [EquivRelAlgebra.mem_def, toSetRel_atomPairEquivMap]
  rfl

/-- Monotonicity of `atomPairEquivMap`. -/
theorem atomPairEquivMap_mono :
    Monotone (atomPairEquivMap : α → EquivRelAlgebra (atomPairMapTopSetoid α)) :=
  fun _ _ hst _ hp ↦
    mem_atomPairEquivMap.mpr ((mem_atomPairEquivMap.mp hp).trans (mul_mono_right hst))

/-- On an atomic relation algebra, `atomPairEquivMap` reflects and preserves the lattice order. -/
@[simp]
theorem atomPairEquivMap_le_iff [IsAtomic α] {s t : α} :
    atomPairEquivMap s ≤ atomPairEquivMap t ↔ s ≤ t := by
  change (atomPairEquivMap s).toSetRel ⊆ (atomPairEquivMap t).toSetRel ↔ s ≤ t
  rw [toSetRel_atomPairEquivMap, toSetRel_atomPairEquivMap]
  exact atomPairMap_le_iff

/-- On an atomic relation algebra, `atomPairEquivMap` is injective. -/
theorem atomPairEquivMap_injective [IsAtomic α] :
    Function.Injective (atomPairEquivMap : α → EquivRelAlgebra (atomPairMapTopSetoid α)) :=
  fun _ _ h ↦ le_antisymm (atomPairEquivMap_le_iff.mp h.le) (atomPairEquivMap_le_iff.mp h.ge)

/-- `atomPairEquivMap` maps `⊥` to `⊥`. -/
@[simp]
theorem atomPairEquivMap_bot : atomPairEquivMap (⊥ : α) = ⊥ :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, atomPairMap_bot, FullRelAlgebra.toSetRel_bot,
      EquivRelAlgebra.toSetRel_bot]

/-- `atomPairEquivMap` unconditionally maps `⊤` to the unit equivalence relation `⊤` of
`EquivRelAlgebra (atomPairMapTopSetoid α)` for every relation algebra `α`. -/
@[simp]
theorem atomPairEquivMap_top : atomPairEquivMap (⊤ : α) = ⊤ :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, EquivRelAlgebra.toSetRel_top]
    rfl

/-- `atomPairEquivMap` preserves binary joins `⊔`. -/
@[simp]
theorem atomPairEquivMap_sup (s t : α) :
    atomPairEquivMap (s ⊔ t) = atomPairEquivMap s ⊔ atomPairEquivMap t :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, atomPairMap_sup, FullRelAlgebra.toSetRel_sup,
      EquivRelAlgebra.toSetRel_sup, toSetRel_atomPairEquivMap, toSetRel_atomPairEquivMap]

/-- `atomPairEquivMap` maps `1` to the diagonal relation `1`. -/
@[simp]
theorem atomPairEquivMap_one : atomPairEquivMap (1 : α) = 1 :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, atomPairMap_one, FullRelAlgebra.toSetRel_one,
      EquivRelAlgebra.toSetRel_one]

/-- `atomPairEquivMap` intertwines relational converse `star` with converse in `EquivRelAlgebra`. -/
@[simp]
theorem atomPairEquivMap_star (s : α) :
    atomPairEquivMap (star s) = star (atomPairEquivMap s) :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, atomPairMap_star, FullRelAlgebra.toSetRel_star,
      EquivRelAlgebra.toSetRel_star, toSetRel_atomPairEquivMap]

/-- On any atomic relation algebra, `atomPairEquivMap` preserves relational composition `*`. -/
theorem atomPairEquivMap_mul_of_isAtomic [IsAtomic α] (s t : α) :
    atomPairEquivMap (s * t) = atomPairEquivMap s * atomPairEquivMap t :=
  EquivRelAlgebra.toSetRel_injective <| by
    rw [toSetRel_atomPairEquivMap, atomPairMap_mul_of_isAtomic, FullRelAlgebra.toSetRel_mul,
      EquivRelAlgebra.toSetRel_mul, toSetRel_atomPairEquivMap, toSetRel_atomPairEquivMap]

/-- On a finite relation algebra, `atomPairEquivMap` preserves relational composition `*`. -/
@[simp]
theorem atomPairEquivMap_mul [Finite α] (s t : α) :
    atomPairEquivMap (s * t) = atomPairEquivMap s * atomPairEquivMap t :=
  atomPairEquivMap_mul_of_isAtomic s t

/-- On a subsingleton relation algebra, `atomPairMap ⊤ = ⊤` trivially since `Atom α` is empty. -/
theorem atomPairMap_top_eq_top_of_subsingleton [Subsingleton α] :
    atomPairMap (⊤ : α) = ⊤ :=
  FullRelAlgebra.ext_mem fun ⟨a, _⟩ ↦ IsEmpty.elim isEmpty_atom_of_subsingleton a

/-- On an integral relation algebra, `atomPairMap ⊤ = ⊤` because `a.1 * ⊤ = ⊤` for every atom. -/
theorem atomPairMap_top_eq_top_of_isIntegral [IsIntegral α] :
    atomPairMap (⊤ : α) = ⊤ :=
  FullRelAlgebra.ext_mem fun ⟨a, _⟩ ↦ by simp [IsIntegral.mul_top_eq_top a.2.ne_bot]

/-- On an atomic relation algebra `α`, `atomPairMap ⊤ = ⊤` holds if and only if `α` is a
subsingleton or integral. -/
theorem atomPairMap_top_eq_top_iff [IsAtomic α] :
    atomPairMap (⊤ : α) = ⊤ ↔ Subsingleton α ∨ IsIntegral α := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · rcases subsingleton_or_nontrivial α with hsub | hnt
    · exact Or.inl hsub
    · refine Or.inr ⟨⟨?_, fun u hu_lt ↦ ?_⟩⟩
      · intro h1_bot
        exact top_ne_bot <| by rw [← one_mul (⊤ : α), h1_bot, bot_mul]
      · by_contra hu_ne_bot
        let v : α := 1 \ u
        have hv_le : v ≤ 1 := sdiff_le
        have huv_disj : Disjoint u v := disjoint_sdiff_self_right
        have hv_ne_bot : v ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hu_lt.not_ge
        obtain ⟨a, ha, hau⟩ := (eq_bot_or_exists_atom_le u).resolve_left hu_ne_bot
        obtain ⟨b, hb, hbv⟩ := (eq_bot_or_exists_atom_le v).resolve_left hv_ne_bot
        have hba : b ≤ a * ⊤ :=
          mem_atomPairMap.mp (htop.symm ▸ FullRelAlgebra.mem_top.mpr trivial :
            (⟨a, ha⟩, ⟨b, hb⟩) ∈ atomPairMap (⊤ : α))
        have hbu : b ≤ u * ⊤ := hba.trans (mul_mono_left hau)
        have hbv_top : b ≤ v * ⊤ :=
          (mul_one b).symm.le.trans ((mul_mono_right le_top).trans (mul_mono_left hbv))
        have hdisj_top : Disjoint (u * ⊤) (v * ⊤) :=
          disjoint_mul_left_of_le_one hu_lt.le hv_le huv_disj ⊤ ⊤
        exact hb.ne_bot (disjoint_self.mp (hdisj_top.mono hbu hbv_top))
  · rintro (hsub | hint)
    · exact atomPairMap_top_eq_top_of_subsingleton
    · exact atomPairMap_top_eq_top_of_isIntegral

/-- Positive benchmark: on the two-element integral relation algebra `Bool`,
`atomPairMap ⊤ = ⊤`. -/
theorem atomPairMap_top_eq_top_bool : atomPairMap (⊤ : Bool) = ⊤ :=
  atomPairMap_top_eq_top_of_isIntegral

/-- Sharpness witness: on the simple non-integral relation algebra `FullRelAlgebra (Fin 2)`,
`atomPairMap ⊤` is strictly smaller than `⊤`. -/
theorem atomPairMap_top_ne_top_fullRelAlgebra_fin2 :
    atomPairMap (⊤ : FullRelAlgebra (Fin 2)) ≠ ⊤ := by
  intro htop
  rcases atomPairMap_top_eq_top_iff.mp htop with hsub | hint
  · have hnt : Nontrivial (FullRelAlgebra (Fin 2)) :=
      FullRelAlgebra.nontrivial_fullRelAlgebra_iff.mpr inferInstance
    exact not_subsingleton (FullRelAlgebra (Fin 2)) hsub
  · have hsub_fin2 : Subsingleton (Fin 2) :=
      FullRelAlgebra.isIntegral_fullRelAlgebra_iff.mp hint
    exact absurd (Subsingleton.elim (0 : Fin 2) 1) (by decide)

/-- Sharpness witness: on `FullRelAlgebra (Fin 2)`, `atomPairMap` does not preserve Boolean
complementation on `⊥`. -/
theorem atomPairMap_compl_bot_ne_fullRelAlgebra_fin2 :
    atomPairMap (⊥ : FullRelAlgebra (Fin 2))ᶜ ≠ (atomPairMap (⊥ : FullRelAlgebra (Fin 2)))ᶜ := by
  rw [compl_bot, atomPairMap_bot, compl_bot]
  exact atomPairMap_top_ne_top_fullRelAlgebra_fin2

end PositiveHomomorphism

/-! ### Section 4: Atom-Labeling Maps and Composition-Free Finite Simple Representations -/

/-- Given a relation algebra `α` and a pair-labeling `π : X × X → Atom α`, `atomLabelingMap π` sends
each element `s : α` to the binary relation `{p : X × X | (π p).1 ≤ s}` in `FullRelAlgebra X`. -/
@[expose]
def atomLabelingMap {α : Type u} [RelationAlgebra α] {X : Type v} (π : X × X → Atom α) (s : α) :
    FullRelAlgebra X :=
  FullRelAlgebra.ofSetRel {p : X × X | (π p).1 ≤ s}

section AtomLabeling

variable {α : Type u} [RelationAlgebra α] {X : Type v} (π : X × X → Atom α)

/-- Unfolding identity for `atomLabelingMap`. -/
theorem atomLabelingMap_def (s : α) :
    atomLabelingMap π s = FullRelAlgebra.ofSetRel {p : X × X | (π p).1 ≤ s} :=
  rfl

/-- Underlying binary set relation of `atomLabelingMap π s`. -/
@[simp, grind =]
theorem toSetRel_atomLabelingMap (s : α) :
    (atomLabelingMap π s).toSetRel = {p : X × X | (π p).1 ≤ s} :=
  rfl

/-- Pair membership in `atomLabelingMap π s` holds iff `(π p).1 ≤ s`. -/
@[simp, grind =]
theorem mem_atomLabelingMap {π : X × X → Atom α} {s : α} {p : X × X} :
    p ∈ atomLabelingMap π s ↔ (π p).1 ≤ s :=
  Iff.rfl

/-- `atomLabelingMap π` preserves `⊥`. -/
@[simp]
theorem atomLabelingMap_bot : atomLabelingMap π ⊥ = ⊥ :=
  FullRelAlgebra.ext_mem fun p ↦ by simp [(π p).2.ne_bot]

/-- `atomLabelingMap π` preserves `⊤`. -/
@[simp]
theorem atomLabelingMap_top : atomLabelingMap π ⊤ = ⊤ :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp

/-- `atomLabelingMap π` preserves Boolean complementation `ᶜ`. -/
@[simp]
theorem atomLabelingMap_compl (s : α) : atomLabelingMap π sᶜ = (atomLabelingMap π s)ᶜ :=
  FullRelAlgebra.ext_mem fun p ↦ by
    simp only [mem_atomLabelingMap, FullRelAlgebra.mem_compl]
    rw [le_compl_iff_disjoint_right, ← (π p).2.not_le_iff_disjoint]

/-- `atomLabelingMap π` preserves binary joins `⊔`. -/
@[simp]
theorem atomLabelingMap_sup (s t : α) :
    atomLabelingMap π (s ⊔ t) = atomLabelingMap π s ⊔ atomLabelingMap π t :=
  FullRelAlgebra.ext_mem fun p ↦ by
    simp [BooleanAlgebra.isAtom_le_sup_iff (π p).2]

/-- `atomLabelingMap π` preserves binary meets `⊓`. -/
@[simp]
theorem atomLabelingMap_inf (s t : α) :
    atomLabelingMap π (s ⊓ t) = atomLabelingMap π s ⊓ atomLabelingMap π t :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp

/-- `atomLabelingMap π` preserves Boolean relative complement `\`. -/
@[simp]
theorem atomLabelingMap_sdiff (s t : α) :
    atomLabelingMap π (s \ t) = atomLabelingMap π s \ atomLabelingMap π t := by
  rw [sdiff_eq, atomLabelingMap_inf, atomLabelingMap_compl, ← sdiff_eq]

/-- `atomLabelingMap π` packaged as a `BoundedLatticeHom` (hence Boolean algebra homomorphism) from
`α` to `FullRelAlgebra X`. -/
@[expose]
def atomLabelingBoundedLatticeHom : BoundedLatticeHom α (FullRelAlgebra X) where
  toFun := atomLabelingMap π
  map_sup' := atomLabelingMap_sup π
  map_inf' := atomLabelingMap_inf π
  map_top' := atomLabelingMap_top π
  map_bot' := atomLabelingMap_bot π

/-- Applying `atomLabelingBoundedLatticeHom π` computes `atomLabelingMap π`. -/
@[simp]
theorem atomLabelingBoundedLatticeHom_apply (s : α) :
    atomLabelingBoundedLatticeHom π s = atomLabelingMap π s :=
  rfl

/-- If `π` maps diagonal pairs and only diagonal pairs to subidentity atoms, then
`atomLabelingMap π` preserves `1`. -/
theorem atomLabelingMap_one_of_iff {π : X × X → Atom α} (hπ : ∀ x y : X, (π (x, y)).1 ≤ 1 ↔ x = y) :
    atomLabelingMap π 1 = 1 :=
  FullRelAlgebra.ext_mem fun ⟨x, y⟩ ↦ by simp [hπ x y]

/-- If `π` intertwines pair transposition with relational converse `star`, then `atomLabelingMap π`
preserves `star`. -/
theorem atomLabelingMap_star_of_symm {π : X × X → Atom α}
    (hπ : ∀ x y : X, (π (y, x)).1 = star (π (x, y)).1) (s : α) :
    atomLabelingMap π (star s) = star (atomLabelingMap π s) :=
  FullRelAlgebra.ext_mem fun ⟨x, y⟩ ↦ by
    simp only [mem_atomLabelingMap, FullRelAlgebra.mem_star, hπ y x, star_le_star_iff]

/-- On an atomic relation algebra, any surjective pair-labeling `π : X × X → Atom α` makes
`atomLabelingMap π` order-reflecting and order-preserving. -/
theorem atomLabelingMap_le_iff_of_surjective [IsAtomic α] {π : X × X → Atom α}
    (hsurj : Function.Surjective π) {s t : α} :
    atomLabelingMap π s ≤ atomLabelingMap π t ↔ s ≤ t := by
  refine ⟨fun h ↦ by_contra fun hst ↦ ?_, fun h _ hp ↦ (mem_atomLabelingMap.mp hp).trans h⟩
  obtain ⟨a, ha, ha_le⟩ :=
    (eq_bot_or_exists_atom_le (s \ t)).resolve_left (sdiff_eq_bot_iff.not.mpr hst)
  obtain ⟨has, hdisj⟩ := le_sdiff.mp ha_le
  obtain ⟨p, hp⟩ := hsurj ⟨a, ha⟩
  have hp_val : (π p).1 = a := congrArg Subtype.val hp
  have hps : p ∈ atomLabelingMap π s := mem_atomLabelingMap.mpr (hp_val.symm ▸ has)
  have hpt : a ≤ t := hp_val ▸ mem_atomLabelingMap.mp (h hps)
  exact ha.not_le_iff_disjoint.mpr hdisj hpt

/-- On an atomic relation algebra, any surjective pair-labeling `π : X × X → Atom α` makes
`atomLabelingMap π` injective. -/
theorem atomLabelingMap_injective_of_surjective [IsAtomic α] {π : X × X → Atom α}
    (hsurj : Function.Surjective π) :
    Function.Injective (atomLabelingMap π) :=
  fun _ _ h ↦
    le_antisymm ((atomLabelingMap_le_iff_of_surjective hsurj).mp h.le)
      ((atomLabelingMap_le_iff_of_surjective hsurj).mp h.ge)

end AtomLabeling

/-- Every finite relation algebra `α` possessing at least one diversity atom admits a nonempty
finite base `Fin N` and a surjective pair-labeling `π : Fin N × Fin N → Atom α` mapping precisely
the diagonal pairs to subidentity atoms and intertwining pair transposition with converse. -/
theorem exists_surjective_atom_labeling_of_nonempty_div (α : Type u) [RelationAlgebra α] [Finite α]
    (hNonempty : Nonempty {a : Atom α // ¬ a.1 ≤ 1}) :
    ∃ (N : ℕ) (_ : NeZero N) (π : Fin N × Fin N → Atom α),
      Function.Surjective π ∧
      (∀ x y : Fin N, (π (x, y)).1 ≤ 1 ↔ x = y) ∧
      (∀ x y : Fin N, (π (y, x)).1 = star (π (x, y)).1) := by
  let Aid := {a : Atom α // a.1 ≤ 1}
  let Adiv := {a : Atom α // ¬ a.1 ≤ 1}
  obtain ⟨c₀⟩ := hNonempty
  have _ : Nontrivial α := ⟨⟨c₀.1.1, ⊥, c₀.1.2.ne_bot⟩⟩
  have h1_ne_bot : (1 : α) ≠ ⊥ := fun h1 ↦
    top_ne_bot <| by rw [← one_mul (⊤ : α), h1, bot_mul]
  obtain ⟨d, hd_atom, hd_le⟩ := (eq_bot_or_exists_atom_le (1 : α)).resolve_left h1_ne_bot
  let d₀ : Aid := ⟨⟨d, hd_atom⟩, hd_le⟩
  obtain ⟨k, ⟨eid'⟩⟩ := Finite.exists_equiv_fin Aid
  obtain ⟨m, ⟨ediv'⟩⟩ := Finite.exists_equiv_fin Adiv
  let eid : Fin k ≃ Aid := eid'.symm
  let ediv : Fin m ≃ Adiv := ediv'.symm
  have hk_pos : 0 < k := (eid.symm d₀).pos
  have hm_pos : 0 < m := (ediv.symm c₀).pos
  let N : ℕ := k + 2 * m
  let instNeZero : NeZero N := ⟨by omega⟩
  let starAdiv : Adiv → Adiv := fun c ↦
    ⟨star c.1, fun h ↦ c.2 (star_le_star_iff.mp (h.trans_eq star_one.symm))⟩
  let diagAid : Fin N → Aid := fun x ↦
    if hxk : x.1 < k then eid ⟨x.1, hxk⟩ else d₀
  let upperAdiv : Fin N → Fin N → Adiv := fun x y ↦
    if hx : k ≤ x.1 ∧ (x.1 - k) % 2 = 0 ∧ y.1 = x.1 + 1 then
      ediv ⟨(x.1 - k) / 2, by omega⟩
    else
      c₀
  let π : Fin N × Fin N → Atom α := fun ⟨x, y⟩ ↦
    if x = y then
      (diagAid x).1
    else if x.1 < y.1 then
      (upperAdiv x y).1
    else
      (starAdiv (upperAdiv y x)).1
  refine ⟨N, instNeZero, π, ?_, ?_, ?_⟩
  · intro a
    classical
    by_cases ha1 : a.1 ≤ 1
    · let i : Fin k := eid.symm ⟨a, ha1⟩
      let x : Fin N := ⟨i.1, by omega⟩
      have hdiag : diagAid x = eid i := by simp [diagAid, x, i.2]
      refine ⟨(x, x), ?_⟩
      simp only [π, ↓reduceIte, hdiag]
      exact congrArg Subtype.val (eid.apply_symm_apply ⟨a, ha1⟩)
    · let j : Fin m := ediv.symm ⟨a, ha1⟩
      let x : Fin N := ⟨k + 2 * j.1, by omega⟩
      let y : Fin N := ⟨k + 2 * j.1 + 1, by omega⟩
      have hxy_lt : x.1 < y.1 := by
        change k + 2 * j.1 < k + 2 * j.1 + 1
        omega
      have hxy_ne : x ≠ y := fun h ↦ Nat.ne_of_lt hxy_lt (congrArg Fin.val h)
      have hcond : k ≤ x.1 ∧ (x.1 - k) % 2 = 0 ∧ y.1 = x.1 + 1 := by
        change k ≤ k + 2 * j.1 ∧ (k + 2 * j.1 - k) % 2 = 0 ∧
          k + 2 * j.1 + 1 = k + 2 * j.1 + 1
        omega
      have hπ_xy : π (x, y) = (upperAdiv x y).1 := by
        simp only [π, hxy_ne, hxy_lt, ↓reduceIte]
      have hupper : upperAdiv x y = ediv j := by
        simp only [upperAdiv, hcond, and_self, ↓reduceDIte]
        refine congrArg ediv (Fin.ext ?_)
        change (k + 2 * j.1 - k) / 2 = j.1
        omega
      refine ⟨(x, y), ?_⟩
      rw [hπ_xy, hupper]
      exact congrArg Subtype.val (ediv.apply_symm_apply ⟨a, ha1⟩)
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [π, ↓reduceIte, iff_true]
      exact (diagAid x).2
    · simp only [π, hxy, ↓reduceIte, iff_false]
      split_ifs
      · exact (upperAdiv x y).2
      · exact (starAdiv (upperAdiv y x)).2
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [π, ↓reduceIte]
      exact (star_eq_self_of_le_one (diagAid x).2).symm
    · have hyx : y ≠ x := Ne.symm hxy
      by_cases hlt : x.1 < y.1
      · have hnlt : ¬ y.1 < x.1 := Nat.not_lt_of_gt hlt
        simp only [π, hxy, hyx, hlt, hnlt, ↓reduceIte]
        rfl
      · have hylt : y.1 < x.1 :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h ↦ hyx (Fin.ext h))
        simp only [π, hxy, hyx, hlt, hylt, ↓reduceIte]
        exact (star_star (upperAdiv y x).1.1).symm

/-- Every finite simple relation algebra `α` admits a nonempty finite base `Fin N` and a surjective
pair-labeling `π : Fin N × Fin N → Atom α` mapping precisely the diagonal pairs to subidentity atoms
and intertwining pair transposition with relational converse. -/
theorem exists_surjective_atom_labeling (α : Type u) [RelationAlgebra α] [Finite α] [IsSimple α] :
    ∃ (N : ℕ) (_ : NeZero N) (π : Fin N × Fin N → Atom α),
      Function.Surjective π ∧
      (∀ x y : Fin N, (π (x, y)).1 ≤ 1 ↔ x = y) ∧
      (∀ x y : Fin N, (π (y, x)).1 = star (π (x, y)).1) := by
  let Aid := {a : Atom α // a.1 ≤ 1}
  let Adiv := {a : Atom α // ¬ a.1 ≤ 1}
  have h1_ne_bot : (1 : α) ≠ ⊥ := fun h1 ↦
    top_ne_bot <| by rw [← one_mul (⊤ : α), h1, bot_mul]
  obtain ⟨d, hd_atom, hd_le⟩ := (eq_bot_or_exists_atom_le (1 : α)).resolve_left h1_ne_bot
  let d₀ : Aid := ⟨⟨d, hd_atom⟩, hd_le⟩
  rcases isEmpty_or_nonempty Adiv with hEmpty | hNonempty
  · have hall_le_one : ∀ a : Atom α, a.1 ≤ 1 := fun a ↦
      by_contra fun hna ↦ hEmpty.false ⟨a, hna⟩
    have h1_top : (1 : α) = ⊤ := by
      by_contra h1_ne_top
      have h1c_ne_bot : (1 : α)ᶜ ≠ ⊥ := fun hc ↦
        h1_ne_top (by rw [← compl_compl (1 : α), hc, compl_bot])
      obtain ⟨a, ha, hac⟩ := (eq_bot_or_exists_atom_le (1 : α)ᶜ).resolve_left h1c_ne_bot
      exact ha.ne_bot (le_bot_iff.mp ((le_inf (hall_le_one ⟨a, ha⟩) hac).trans inf_compl_eq_bot.le))
    have hd_top : d = ⊤ := by
      have hsimp := IsSimple.top_mul_mul_top hd_atom.ne_bot
      rwa [← h1_top, one_mul, mul_one, h1_top] at hsimp
    have ha_unique : ∀ a : Atom α, a = d₀.1 := fun a ↦
      Atom.le_iff_eq.mp (le_top.trans_eq hd_top.symm)
    refine ⟨1, inferInstance, fun _ ↦ d₀.1, fun a ↦ ⟨(0, 0), (ha_unique a).symm⟩,
      fun x y ↦ ⟨fun _ ↦ Subsingleton.elim x y, fun _ ↦ d₀.2⟩,
      fun _ _ ↦ (star_eq_self_of_le_one d₀.2).symm⟩
  · exact exists_surjective_atom_labeling_of_nonempty_div α hNonempty

/-- **Finite Composition-Free Square Representation of Finite Simple Relation Algebras**: every
finite simple relation algebra `α` embeds injectively into `FullRelAlgebra (Fin N)` for some
positive `N` via a map preserving `⊥`, `⊤`, `ᶜ`, `⊔`, `⊓`, `1`, and `star`. -/
theorem exists_finite_noComp_embedding (α : Type u) [RelationAlgebra α] [Finite α] [IsSimple α] :
    ∃ (N : ℕ) (_ : NeZero N) (ψ : α → FullRelAlgebra (Fin N)),
      Function.Injective ψ ∧
      ψ ⊥ = ⊥ ∧
      ψ ⊤ = ⊤ ∧
      (∀ x, ψ xᶜ = (ψ x)ᶜ) ∧
      (∀ x y, ψ (x ⊔ y) = ψ x ⊔ ψ y) ∧
      (∀ x y, ψ (x ⊓ y) = ψ x ⊓ ψ y) ∧
      ψ 1 = 1 ∧
      (∀ x, ψ (star x) = star (ψ x)) := by
  obtain ⟨N, instNeZero, π, hsurj, hone, hstar⟩ := exists_surjective_atom_labeling α
  exact ⟨N, instNeZero, atomLabelingMap π,
    atomLabelingMap_injective_of_surjective hsurj,
    atomLabelingMap_bot π,
    atomLabelingMap_top π,
    atomLabelingMap_compl π,
    atomLabelingMap_sup π,
    atomLabelingMap_inf π,
    atomLabelingMap_one_of_iff hone,
    atomLabelingMap_star_of_symm hstar⟩

/-- **Finite Composition-Free Generalized Proper Representation of Arbitrary Finite Relation
Algebras**: every finite relation algebra `α` (simple or not) embeds injectively into a finite
generalized proper set relation algebra `EquivRelAlgebra s` on `Fin N` for some `N : ℕ` and
equivalence relation `s : Setoid (Fin N)`, preserving `⊥`, `⊤`, `ᶜ`, `⊔`, `⊓`, `1`, and `star`. -/
theorem exists_finite_noComp_equiv_embedding (α : Type u) [RelationAlgebra α] [Finite α] :
    ∃ (N : ℕ) (s : Setoid (Fin N)) (ψ : α → EquivRelAlgebra s),
      Function.Injective ψ ∧
      ψ ⊥ = ⊥ ∧
      ψ ⊤ = ⊤ ∧
      (∀ x, ψ xᶜ = (ψ x)ᶜ) ∧
      (∀ x y, ψ (x ⊔ y) = ψ x ⊔ ψ y) ∧
      (∀ x y, ψ (x ⊓ y) = ψ x ⊓ ψ y) ∧
      ψ 1 = 1 ∧
      (∀ x, ψ (star x) = star (ψ x)) := by
  rcases isEmpty_or_nonempty {a : Atom α // ¬ a.1 ≤ 1} with hEmpty | hNonempty
  · have hall_le_one : ∀ a : Atom α, a.1 ≤ 1 := fun a ↦
      by_contra fun hna ↦ hEmpty.false ⟨a, hna⟩
    obtain ⟨N, ⟨eid'⟩⟩ := Finite.exists_equiv_fin (Atom α)
    let eid : Fin N ≃ Atom α := eid'.symm
    let ψ : α → EquivRelAlgebra (discreteSetoid (Fin N)) := fun x ↦
      EquivRelAlgebra.ofSetRel (discreteSetoid (Fin N)) {p : Fin N × Fin N | (eid p.1).1 ≤ x}
    have hmem : ∀ (x : α) (p : Fin N × Fin N), p ∈ ψ x ↔ p.1 = p.2 ∧ (eid p.1).1 ≤ x :=
      fun _ _ ↦ EquivRelAlgebra.mem_ofSetRel.trans and_comm
    have hle_refl : ∀ {u v : α}, ψ u ≤ ψ v → u ≤ v := by
      intro u v huv
      by_contra hnot
      obtain ⟨a, ha, ha_le⟩ :=
        (eq_bot_or_exists_atom_le (u \ v)).resolve_left (sdiff_eq_bot_iff.not.mpr hnot)
      obtain ⟨hau, hdisj⟩ := le_sdiff.mp ha_le
      let i : Fin N := eid.symm ⟨a, ha⟩
      have hi : (eid i).1 = a := congrArg Subtype.val (eid.apply_symm_apply ⟨a, ha⟩)
      have hiu : (i, i) ∈ ψ u := (hmem u (i, i)).mpr ⟨rfl, hi.symm ▸ hau⟩
      have hiv : a ≤ v := hi ▸ ((hmem v (i, i)).mp (huv hiu)).2
      exact ha.not_le_iff_disjoint.mpr hdisj hiv
    refine ⟨N, discreteSetoid (Fin N), ψ,
      fun _ _ h ↦ le_antisymm (hle_refl h.le) (hle_refl h.ge), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact EquivRelAlgebra.ext_mem fun p ↦ by simp [hmem, (eid p.1).2.ne_bot]
    · exact EquivRelAlgebra.ext_mem fun ⟨i, j⟩ ↦ by simp [hmem]
    · intro x
      refine EquivRelAlgebra.ext_mem fun ⟨i, j⟩ ↦ ?_
      rw [EquivRelAlgebra.mem_compl, discreteSetoid_rel, hmem, hmem,
        le_compl_iff_disjoint_right, ← (eid i).2.not_le_iff_disjoint]
      tauto
    · intro x y
      exact EquivRelAlgebra.ext_mem fun p ↦ by
        simp [hmem, BooleanAlgebra.isAtom_le_sup_iff (eid p.1).2, and_or_left]
    · intro x y
      exact EquivRelAlgebra.ext_mem fun _ ↦ by
        simp only [hmem, EquivRelAlgebra.mem_inf, le_inf_iff]
        tauto
    · exact EquivRelAlgebra.ext_mem fun p ↦ by simp [hmem, hall_le_one (eid p.1)]
    · intro x
      refine EquivRelAlgebra.ext_mem fun ⟨i, j⟩ ↦ ?_
      rw [EquivRelAlgebra.mem_star, hmem, hmem]
      dsimp only
      refine ⟨fun ⟨hij, hle⟩ ↦ ⟨hij.symm, ?_⟩, fun ⟨hji, hle⟩ ↦ ⟨hji.symm, ?_⟩⟩
      · subst hij
        have hst : (eid i).1 ≤ star (star x) :=
          (star_eq_self_of_le_one (hall_le_one (eid i))).symm.trans_le (star_mono hle)
        rwa [star_star] at hst
      · subst hji
        exact (star_eq_self_of_le_one (hall_le_one (eid j))).symm.trans_le (star_mono hle)
  · obtain ⟨N, _, π, hsurj, hone, hstar⟩ :=
      exists_surjective_atom_labeling_of_nonempty_div α hNonempty
    refine ⟨N, univSetoid (Fin N),
      EquivRelAlgebra.ofFullRelAlgebra (Fin N) ∘ atomLabelingMap π,
      (EquivRelAlgebra.ofFullRelAlgebra (Fin N)).injective.comp
        (atomLabelingMap_injective_of_surjective hsurj),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [atomLabelingMap_bot]
    · simp [atomLabelingMap_top]
    · intro x
      simp [atomLabelingMap_compl, EquivRelAlgebra.ofFullRelAlgebra_compl]
    · intro x y
      simp [atomLabelingMap_sup]
    · intro x y
      simp [atomLabelingMap_inf]
    · simp [atomLabelingMap_one_of_iff hone]
    · intro x
      simp [atomLabelingMap_star_of_symm hstar]

/-- Sharpness of simplicity for square representations (`exists_finite_noComp_embedding`): the
finite non-simple relation algebra `Bool × Bool` admits no injective map into `FullRelAlgebra X`
over any base type `X` preserving both `⊤` and `1`. -/
theorem not_exists_top_one_injective_bool_prod_bool :
    ¬ ∃ (X : Type v) (ψ : Bool × Bool → FullRelAlgebra X),
      Function.Injective ψ ∧ ψ ⊤ = ⊤ ∧ ψ 1 = 1 := by
  rintro ⟨X, ψ, hinj, htop, hone⟩
  have h1_eq_top_bool : (1 : Bool × Bool) = ⊤ := rfl
  have h1_eq_top : (1 : FullRelAlgebra X) = ⊤ := by
    rw [← hone, h1_eq_top_bool, htop]
  have hsub : Subsingleton X := ⟨fun x y ↦ by
    have hmem : (x, y) ∈ (1 : FullRelAlgebra X) :=
      h1_eq_top.symm ▸ FullRelAlgebra.mem_top.mpr trivial
    exact FullRelAlgebra.mem_one.mp hmem⟩
  have hdic : ∀ R : FullRelAlgebra X, R = ⊥ ∨ R = ⊤ := fun R ↦ by
    classical
    by_cases hne : ∃ p : X × X, p ∈ R
    · rcases hne with ⟨p, hp⟩
      exact Or.inr (FullRelAlgebra.ext_mem fun q ↦ by simp [Subsingleton.elim q p, hp])
    · exact Or.inl (FullRelAlgebra.ext_mem fun q ↦
        ⟨fun hq ↦ hne ⟨q, hq⟩, False.elim⟩)
  have hpair : ∀ x y : Bool × Bool, x ≠ y → ψ x = ⊥ → ψ y = ⊤ := by
    intro x y hne hx
    rcases hdic (ψ y) with hy | hy
    · exact absurd (hinj (hx.trans hy.symm)) hne
    · exact hy
  rcases hdic (ψ (false, false)) with h00 | h00
  · have h10 : ψ (true, false) = ⊤ := hpair _ _ (by decide) h00
    have h01 : ψ (false, true) = ⊤ := hpair _ _ (by decide) h00
    exact absurd (hinj (h10.trans h01.symm)) (by decide)
  · rcases hdic (ψ (true, false)) with h10 | h10
    · have h01 : ψ (false, true) = ⊤ := hpair _ _ (by decide) h10
      exact absurd (hinj (h00.trans h01.symm)) (by decide)
    · exact absurd (hinj (h00.trans h10.symm)) (by decide)

end RelationAlgebra

end PaperLib
