module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Closure

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice

/-!
# Free Monoid Actions, Closure and Finiteness of `SubMulAction`, and Scalar Restriction

This module develops foundational infrastructure for actions of monoids (and additive monoids)
viewed as monoid modules (`MulAction M X` / `AddAction M X`):

1. Componentwise product actions `PaperLib.Prod.instSMulProd` and `PaperLib.Prod.instMulActionProd`
   of `M × N` on `X × Y` (at low priority to avoid conflicting with diagonal product actions).
2. Free monoid actions `PaperLib.MulAction.IsFree M X` (`PaperLib.AddAction.IsFree M X`):
   existence of a basis subset `B : Set X` such that `(m, b) ↦ m • b` is a bijection `M × B → X`,
   closure under self-actions, binary and indexed products, and equivalence with `IsCancelSMul`
   for groups via a transversal of `MulAction.orbitRel.Quotient G X`.
3. Elementwise closure formulas, lattice and product closure of finite generation
   (`SubMulAction.FG` and `SubAddAction.FG`), and submonoid scalar restriction
   `PaperLib.SubMulAction.restrictLe` (`PaperLib.SubAddAction.restrictLe`).

## Main definitions

- `PaperLib.Prod.instSMulProd`, `PaperLib.Prod.instVAddProd`, `PaperLib.Prod.instMulActionProd`,
  `PaperLib.Prod.instAddActionProd`: componentwise actions of product monoids.
- `PaperLib.MulAction.IsFree`, `PaperLib.AddAction.IsFree`: freeness of a monoid or additive
  monoid action via existence of a basis subset.
- `PaperLib.SubMulAction.prod`, `PaperLib.SubAddAction.prod`, `PaperLib.SubMulAction.pi`,
  `PaperLib.SubAddAction.pi`: binary and indexed product sub-actions under componentwise actions.
- `PaperLib.SubMulAction.restrictLe`, `PaperLib.SubAddAction.restrictLe`: scalar restriction of a
  sub-action along a submonoid inclusion.

## Main results

- `PaperLib.Prod.smulProd_apply`, `PaperLib.Prod.vaddProd_apply`: evaluation formulas for
  componentwise product actions.
- `PaperLib.MulAction.isFree_iff`, `PaperLib.AddAction.isFree_iff`,
  `PaperLib.MulAction.IsFree.isCancelSMul`, `PaperLib.AddAction.IsFree.isCancelVAdd`,
  `PaperLib.MulAction.isFree_self`, `PaperLib.AddAction.isFree_self`,
  `PaperLib.MulAction.IsFree.prod`, `PaperLib.AddAction.IsFree.prod`,
  `PaperLib.MulAction.IsFree.pi`, `PaperLib.AddAction.IsFree.pi`,
  `PaperLib.MulAction.IsFree.of_isCancelSMul`, `PaperLib.AddAction.IsFree.of_isCancelVAdd`,
  `PaperLib.MulAction.isFree_iff_isCancelSMul`, `PaperLib.AddAction.isFree_iff_isCancelVAdd`:
  characterizations, self-actions, product permanence, and group cancellativity equivalence for
  free actions.
- `PaperLib.SubMulAction.mem_bot`, `PaperLib.SubAddAction.mem_bot`,
  `PaperLib.SubMulAction.mem_top`, `PaperLib.SubAddAction.mem_top`,
  `PaperLib.SubMulAction.mem_inf`, `PaperLib.SubAddAction.mem_inf`,
  `PaperLib.SubMulAction.mem_sup`, `PaperLib.SubAddAction.mem_sup`,
  `PaperLib.SubMulAction.mem_closure_iff`, `PaperLib.SubAddAction.mem_closure_iff`,
  `PaperLib.SubMulAction.closure_empty`, `PaperLib.SubAddAction.closure_empty`,
  `PaperLib.SubMulAction.mem_closure_singleton`, `PaperLib.SubAddAction.mem_closure_singleton`,
  `PaperLib.SubMulAction.closure_singleton`, `PaperLib.SubAddAction.closure_singleton`,
  `PaperLib.SubMulAction.closure_union`, `PaperLib.SubAddAction.closure_union`,
  `PaperLib.SubMulAction.closure_iUnion`, `PaperLib.SubAddAction.closure_iUnion`,
  `PaperLib.SubMulAction.closure_biUnion`, `PaperLib.SubAddAction.closure_biUnion`:
  elementwise and lattice API for `SubMulAction.closure` and `SubAddAction.closure`.
- `PaperLib.SubMulAction.FG.bot`, `PaperLib.SubAddAction.FG.bot`,
  `PaperLib.SubMulAction.fg_closure`, `PaperLib.SubAddAction.fg_closure`,
  `PaperLib.SubMulAction.FG.sup`, `PaperLib.SubAddAction.FG.sup`,
  `PaperLib.SubMulAction.FG.biSup`, `PaperLib.SubAddAction.FG.biSup`,
  `PaperLib.SubMulAction.FG.iSup`, `PaperLib.SubAddAction.FG.iSup`,
  `PaperLib.SubMulAction.coe_prod`, `PaperLib.SubAddAction.coe_prod`,
  `PaperLib.SubMulAction.mem_prod`, `PaperLib.SubAddAction.mem_prod`,
  `PaperLib.SubMulAction.closure_prod`, `PaperLib.SubAddAction.closure_prod`,
  `PaperLib.SubMulAction.FG.prod`, `PaperLib.SubAddAction.FG.prod`,
  `PaperLib.SubMulAction.coe_pi`, `PaperLib.SubAddAction.coe_pi`,
  `PaperLib.SubMulAction.mem_pi`, `PaperLib.SubAddAction.mem_pi`,
  `PaperLib.SubMulAction.closure_pi_univ`, `PaperLib.SubAddAction.closure_pi_univ`,
  `PaperLib.SubMulAction.FG.pi`, `PaperLib.SubAddAction.FG.pi`: permanence of finite generation.
- `PaperLib.SubMulAction.mem_restrictLe`, `PaperLib.SubAddAction.mem_restrictLe`,
  `PaperLib.SubMulAction.coe_restrictLe`, `PaperLib.SubAddAction.coe_restrictLe`,
  `PaperLib.SubMulAction.restrictLe_refl`, `PaperLib.SubAddAction.restrictLe_refl`,
  `PaperLib.SubMulAction.restrictLe_trans`, `PaperLib.SubAddAction.restrictLe_trans`,
  `PaperLib.SubMulAction.restrictLe_mono`, `PaperLib.SubAddAction.restrictLe_mono`,
  `PaperLib.SubMulAction.restrictLe_bot`, `PaperLib.SubAddAction.restrictLe_bot`,
  `PaperLib.SubMulAction.restrictLe_top`, `PaperLib.SubAddAction.restrictLe_top`,
  `PaperLib.SubMulAction.restrictLe_inf`, `PaperLib.SubAddAction.restrictLe_inf`,
  `PaperLib.SubMulAction.restrictLe_sup`, `PaperLib.SubAddAction.restrictLe_sup`,
  `PaperLib.SubMulAction.restrictLe_iInf`, `PaperLib.SubAddAction.restrictLe_iInf`,
  `PaperLib.SubMulAction.restrictLe_biInf`, `PaperLib.SubAddAction.restrictLe_biInf`:
  functorial and lattice properties of scalar restriction along submonoid inclusions.

## References

- M. Kilp, U. Knauer, A. V. Mikhalev, *Monoids, Acts and Categories*, De Gruyter, 2000,
  doi:10.1515/9783110812909.
- J. C. Rosales, P. A. García-Sánchez, *Finitely Generated Commutative Monoids*,
  Nova Science Publishers, 1999.
- P. A. Grillet, *Commutative Semigroups*, Kluwer Academic Publishers, 2001,
  doi:10.1007/978-1-4757-3389-1.
- A. H. Clifford, G. B. Preston, *The Algebraic Theory of Semigroups, Volume II*,
  American Mathematical Society, 1967, doi:10.1090/surv/007.2.
-/

public section

namespace PaperLib

open Function

/-! ### Componentwise Product Actions -/

namespace Prod

open _root_.Prod (ext)

/-- Componentwise scalar multiplication of `M × N` on `X × Y`. -/
@[to_additive instVAddProd
/-- Componentwise additive action of `M × N` on `X × Y`. -/]
scoped instance (priority := low) instSMulProd {M N X Y : Type*} [SMul M X] [SMul N Y] :
    SMul (M × N) (X × Y) where
  smul mn xy := (mn.1 • xy.1, mn.2 • xy.2)

/-- Componentwise monoid action of `M × N` on `X × Y`. -/
@[to_additive instAddActionProd
/-- Componentwise additive monoid action of `M × N` on `X × Y`. -/]
scoped instance (priority := low) instMulActionProd {M N X Y : Type*} [Monoid M] [Monoid N]
    [MulAction M X] [MulAction N Y] : MulAction (M × N) (X × Y) where
  one_smul xy := ext (one_smul M xy.1) (one_smul N xy.2)
  mul_smul mn₁ mn₂ xy := ext (mul_smul mn₁.1 mn₂.1 xy.1) (mul_smul mn₁.2 mn₂.2 xy.2)

/-- Evaluation formula for the componentwise product scalar action. -/
@[to_additive vaddProd_apply
/-- Evaluation formula for the componentwise product additive action. -/]
lemma smulProd_apply {M N X Y : Type*} [SMul M X] [SMul N Y] (mn : M × N) (xy : X × Y) :
    let _ := instSMulProd (M := M) (N := N) (X := X) (Y := Y)
    mn • xy = (mn.1 • xy.1, mn.2 • xy.2) :=
  rfl

end Prod

/-! ### Free Monoid and Group Actions -/

namespace MulAction

open _root_.MulAction
open _root_.Prod (ext fst snd)
open scoped PaperLib.Prod

/-- A monoid action of `M` on `X` is free (in the monoid-module sense) if there exists a basis
subset `B ⊆ X` such that `(m, b) ↦ m • b` is a bijection `M × B → X`. -/
@[expose, to_additive AddAction.IsFree
/-- An additive monoid action of `M` on `X` is free (in the monoid-module sense) if
there exists a basis subset `B ⊆ X` such that `(m, b) ↦ m +ᵥ b` is a bijection `M × B → X`. -/]
def IsFree (M X : Type*) [Monoid M] [MulAction M X] : Prop :=
  ∃ B : Set X, Bijective (fun p : M × B ↦ p.1 • p.2.1)

/-- Elementwise basis characterization of a free monoid action. -/
@[to_additive AddAction.isFree_iff
/-- Elementwise basis characterization of a free additive monoid action. -/]
lemma isFree_iff (M X : Type*) [Monoid M] [MulAction M X] :
    IsFree M X ↔ ∃ B : Set X,
      (∀ x : X, ∃ m : M, ∃ b ∈ B, m • b = x) ∧
      (∀ m₁ m₂ : M, ∀ b₁ ∈ B, ∀ b₂ ∈ B, m₁ • b₁ = m₂ • b₂ → m₁ = m₂ ∧ b₁ = b₂) := by
  constructor
  · rintro ⟨B, hbij⟩
    refine ⟨B, fun x ↦ ?_, fun m₁ m₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
    · obtain ⟨⟨m, b, hb⟩, rfl⟩ := hbij.2 x
      exact ⟨m, b, hb, rfl⟩
    · have hp := hbij.1 (a₁ := (m₁, ⟨b₁, hb₁⟩)) (a₂ := (m₂, ⟨b₂, hb₂⟩)) heq
      exact ⟨congrArg fst hp, congrArg (fun p : M × B ↦ (p.2 : X)) hp⟩
  · rintro ⟨B, hsurj, hinj⟩
    refine ⟨B, fun p₁ p₂ hp ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hm, hb⟩ := hinj p₁.1 p₂.1 p₁.2.1 p₁.2.2 p₂.2.1 p₂.2.2 hp
      exact ext hm (Subtype.ext hb)
    · obtain ⟨m, b, hb, rfl⟩ := hsurj x
      exact ⟨(m, ⟨b, hb⟩), rfl⟩

/-- A free action of a cancellative monoid `M` is cancellative (`IsCancelSMul M X`). -/
@[to_additive
/-- A free action of a cancellative additive monoid `M` is cancellative (`IsCancelVAdd M X`). -/]
theorem IsFree.isCancelSMul {M X : Type*} [Monoid M] [IsCancelMul M] [MulAction M X]
    (h : IsFree M X) : IsCancelSMul M X := by
  obtain ⟨B, hsurj, hinj⟩ := (isFree_iff M X).mp h
  refine { left_cancel' := fun a x y heq ↦ ?_, right_cancel' := fun a b x heq ↦ ?_ }
  · obtain ⟨m₁, b₁, hb₁, rfl⟩ := hsurj x
    obtain ⟨m₂, b₂, hb₂, rfl⟩ := hsurj y
    simp only [← mul_smul] at heq
    obtain ⟨hm, rfl⟩ := hinj (a * m₁) (a * m₂) b₁ hb₁ b₂ hb₂ heq
    rw [mul_left_cancel hm]
  · obtain ⟨m, c, hc, rfl⟩ := hsurj x
    simp only [← mul_smul] at heq
    exact mul_right_cancel (hinj (a * m) (b * m) c hc c hc heq).1

/-- Any monoid acts freely on itself by left multiplication, with singleton basis `{1}`. -/
@[to_additive AddAction.isFree_self
/-- Any additive monoid acts freely on itself by left addition, with singleton basis `{0}`. -/]
theorem isFree_self (M : Type*) [Monoid M] : IsFree M M := by
  refine (isFree_iff M M).mpr ⟨{1}, fun x ↦ ⟨x, 1, rfl, by simp⟩, ?_⟩
  rintro m₁ m₂ b₁ rfl b₂ rfl heq
  simpa using heq

/-- The componentwise product of two free monoid actions is free. -/
@[to_additive AddAction.IsFree.prod
/-- The componentwise product of two free additive monoid actions is free. -/]
theorem IsFree.prod {M N X Y : Type*} [Monoid M] [Monoid N] [MulAction M X] [MulAction N Y]
    (hX : IsFree M X) (hY : IsFree N Y) : IsFree (M × N) (X × Y) := by
  obtain ⟨B₁, hXsurj, hXinj⟩ := (isFree_iff M X).mp hX
  obtain ⟨B₂, hYsurj, hYinj⟩ := (isFree_iff N Y).mp hY
  refine (isFree_iff (M × N) (X × Y)).mpr ⟨B₁ ×ˢ B₂, fun xy ↦ ?_, ?_⟩
  · obtain ⟨m, b₁, hb₁, hm⟩ := hXsurj xy.1
    obtain ⟨n, b₂, hb₂, hn⟩ := hYsurj xy.2
    exact ⟨(m, n), (b₁, b₂), ⟨hb₁, hb₂⟩, ext hm hn⟩
  · rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ⟨b₁', b₂'⟩ ⟨hb₁', hb₂'⟩ heq
    obtain ⟨hm, hb₁_eq⟩ := hXinj m₁ m₂ b₁ hb₁ b₁' hb₁' (congrArg fst heq)
    obtain ⟨hn, hb₂_eq⟩ := hYinj n₁ n₂ b₂ hb₂ b₂' hb₂' (congrArg snd heq)
    exact ⟨ext hm hn, ext hb₁_eq hb₂_eq⟩

/-- An arbitrary indexed product of free monoid actions is free under the componentwise action. -/
@[to_additive
/-- An arbitrary indexed product of free additive monoid actions is free under the
componentwise action. -/]
theorem IsFree.pi {ι : Type*} {M : ι → Type*} {X : ι → Type*}
    [∀ i, Monoid (M i)] [∀ i, MulAction (M i) (X i)] (h : ∀ i, IsFree (M i) (X i)) :
    IsFree (∀ i, M i) (∀ i, X i) := by
  classical
  choose B hsurj hinj using fun i ↦ (isFree_iff (M i) (X i)).mp (h i)
  refine (isFree_iff (∀ i, M i) (∀ i, X i)).mpr ⟨Set.univ.pi B, fun x ↦ ?_, ?_⟩
  · choose m hm using fun i ↦ hsurj i (x i)
    choose b hb using hm
    refine ⟨m, b, fun i _ ↦ (hb i).1, funext fun i ↦ (hb i).2⟩
  · intro m₁ m₂ b₁ hb₁ b₂ hb₂ heq
    have hcoord : ∀ i, m₁ i = m₂ i ∧ b₁ i = b₂ i := fun i ↦
      hinj i (m₁ i) (m₂ i) (b₁ i) (hb₁ i trivial) (b₂ i) (hb₂ i trivial) (congrFun heq i)
    exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

/-- A cancellative group action `IsCancelSMul G X` is free, with basis given by a transversal
`Set.range Quotient.out` of the orbit quotient `MulAction.orbitRel.Quotient G X`. -/
@[to_additive
/-- A cancellative additive group action `IsCancelVAdd G X` is free, with basis
given by a transversal `Set.range Quotient.out` of the orbit quotient
`AddAction.orbitRel.Quotient G X`. -/]
theorem IsFree.of_isCancelSMul {G X : Type*} [Group G] [MulAction G X] [IsCancelSMul G X] :
    IsFree G X := by
  let B : Set X := Set.range (Quotient.out : orbitRel.Quotient G X → X)
  refine (isFree_iff G X).mpr ⟨B, fun x ↦ ?_, ?_⟩
  · let q : orbitRel.Quotient G X := ⟦x⟧
    have hq : Quotient.mk (orbitRel G X) q.out = q := Quotient.out_eq' q
    obtain ⟨g, hg⟩ := Quotient.exact hq
    exact ⟨g⁻¹, q.out, ⟨q, rfl⟩, by rw [← hg, inv_smul_smul]⟩
  · rintro g₁ g₂ b₁ ⟨q₁, rfl⟩ b₂ ⟨q₂, rfl⟩ heq
    have hq : q₁ = q₂ := by
      have hmk : (⟦q₁.out⟧ : orbitRel.Quotient G X) = ⟦q₂.out⟧ := by
        rw [← orbitRel.Quotient.quotient_smul_eq (g := g₁), heq,
          orbitRel.Quotient.quotient_smul_eq]
      simpa only [Quotient.out_eq'] using hmk
    subst hq
    exact ⟨IsCancelSMul.right_cancel g₁ g₂ q₁.out heq, rfl⟩

/-- A group action is free in the monoid-module sense if and only if it is cancellative
(`IsCancelSMul`). -/
@[to_additive AddAction.isFree_iff_isCancelVAdd
/-- An additive group action is free in the monoid-module sense if and only if it is
cancellative (`IsCancelVAdd`). -/]
theorem isFree_iff_isCancelSMul (G X : Type*) [Group G] [MulAction G X] :
    IsFree G X ↔ IsCancelSMul G X :=
  ⟨fun h ↦ h.isCancelSMul, fun _ ↦ IsFree.of_isCancelSMul⟩

end MulAction

/-! ### `SubMulAction` Closure, Finite Generation, and Scalar Restriction -/

namespace SubMulAction

open _root_.SubMulAction

section Closure

open _root_.MulAction (orbit mem_orbit_iff)

variable {R M : Type*}

/-- Membership in `⊥ : SubMulAction R M` is always false. -/
@[to_additive SubAddAction.mem_bot
/-- Membership in `⊥ : SubAddAction R M` is always false. -/]
lemma mem_bot [SMul R M] {x : M} : x ∈ (⊥ : SubMulAction R M) ↔ False :=
  Iff.rfl

/-- Membership in `⊤ : SubMulAction R M` is always true. -/
@[to_additive SubAddAction.mem_top
/-- Membership in `⊤ : SubAddAction R M` is always true. -/]
lemma mem_top [SMul R M] {x : M} : x ∈ (⊤ : SubMulAction R M) ↔ True :=
  Iff.rfl

/-- Membership in the binary infimum `p ⊓ q` of `SubMulAction`s is conjunction of memberships. -/
@[to_additive SubAddAction.mem_inf
/-- Membership in the binary infimum `p ⊓ q` of `SubAddAction`s is conjunction of memberships. -/]
lemma mem_inf [SMul R M] {p q : SubMulAction R M} {x : M} : x ∈ p ⊓ q ↔ x ∈ p ∧ x ∈ q :=
  Iff.rfl

/-- Membership in the binary supremum `p ⊔ q` of `SubMulAction`s is disjunction of memberships. -/
@[to_additive SubAddAction.mem_sup
/-- Membership in the binary supremum `p ⊔ q` of `SubAddAction`s is disjunction of memberships. -/]
lemma mem_sup [SMul R M] {p q : SubMulAction R M} {x : M} : x ∈ p ⊔ q ↔ x ∈ p ∨ x ∈ q :=
  Iff.rfl

/-- Elementwise description of `SubMulAction.closure` for a monoid action. -/
@[to_additive SubAddAction.mem_closure_iff
/-- Elementwise description of `SubAddAction.closure` for an additive monoid action. -/]
theorem mem_closure_iff [Monoid R] [MulAction R M] {s : Set M} {x : M} :
    x ∈ closure R s ↔ ∃ r : R, ∃ y ∈ s, r • y = x := by
  constructor
  · intro hx
    let p : SubMulAction R M :=
      { carrier := {x | ∃ r : R, ∃ y ∈ s, r • y = x}
        smul_mem' := fun c _ ⟨r, y, hy, hr⟩ ↦ ⟨c * r, y, hy, by rw [mul_smul, hr]⟩ }
    exact mem_closure.mp hx p fun y hy ↦ ⟨1, y, hy, one_smul R y⟩
  · rintro ⟨r, y, hy, rfl⟩
    exact smul_mem _ r (mem_closure_of_mem hy)

/-- The `SubMulAction` generated by the empty set is `⊥`. -/
@[to_additive SubAddAction.closure_empty
/-- The `SubAddAction` generated by the empty set is `⊥`. -/]
theorem closure_empty [SMul R M] : closure R (∅ : Set M) = ⊥ :=
  le_antisymm (closure_le.2 (Set.empty_subset _)) bot_le

/-- Elementwise description of `SubMulAction.closure` of a singleton. -/
@[to_additive SubAddAction.mem_closure_singleton
/-- Elementwise description of `SubAddAction.closure` of a singleton. -/]
theorem mem_closure_singleton [Monoid R] [MulAction R M] {a x : M} :
    x ∈ closure R ({a} : Set M) ↔ ∃ r : R, r • a = x := by
  simp [mem_closure_iff]

/-- The carrier of the `SubMulAction` generated by `{a}` is the orbit `MulAction.orbit R a`. -/
@[to_additive SubAddAction.closure_singleton
/-- The carrier of the `SubAddAction` generated by `{a}` is the orbit `AddAction.orbit R a`. -/]
theorem closure_singleton [Monoid R] [MulAction R M] (a : M) :
    (closure R ({a} : Set M) : Set M) = orbit R a := by
  ext x
  simp [mem_closure_singleton, mem_orbit_iff]

/-- The `SubMulAction` closure of a union is the supremum of the closures. -/
@[to_additive SubAddAction.closure_union
/-- The `SubAddAction` closure of a union is the supremum of the closures. -/]
theorem closure_union [SMul R M] (s t : Set M) :
    closure R (s ∪ t) = closure R s ⊔ closure R t :=
  le_antisymm
    (closure_le.2 (Set.union_subset (subset_closure.trans le_sup_left)
      (subset_closure.trans le_sup_right)))
    (sup_le (closure_mono Set.subset_union_left) (closure_mono Set.subset_union_right))

/-- The `SubMulAction` closure of an indexed union is the supremum of the closures. -/
@[to_additive SubAddAction.closure_iUnion
/-- The `SubAddAction` closure of an indexed union is the supremum of the closures. -/]
theorem closure_iUnion [SMul R M] {ι : Sort*} (f : ι → Set M) :
    closure R (⋃ i, f i) = ⨆ i, closure R (f i) :=
  le_antisymm
    (closure_le.2 (Set.iUnion_subset fun i ↦
      Set.Subset.trans subset_closure (le_iSup (fun i ↦ closure R (f i)) i)))
    (iSup_le fun i ↦ closure_mono (Set.subset_iUnion _ i))

/-- The `SubMulAction` closure of a bounded union is the bounded supremum of the closures. -/
@[to_additive SubAddAction.closure_biUnion
/-- The `SubAddAction` closure of a bounded union is the bounded supremum of the closures. -/]
theorem closure_biUnion [SMul R M] {ι : Type*} (s : Set ι) (f : ι → Set M) :
    closure R (⋃ i ∈ s, f i) = ⨆ i ∈ s, closure R (f i) := by
  simp_rw [closure_iUnion]

end Closure

section Finiteness

variable {R M : Type*}

/-- The bottom `SubMulAction` is finitely generated. -/
@[to_additive SubAddAction.FG.bot /-- The bottom `SubAddAction` is finitely generated. -/]
theorem FG.bot [SMul R M] : (⊥ : SubMulAction R M).FG :=
  ⟨∅, Set.finite_empty, closure_empty.symm⟩

/-- A `SubMulAction` generated by a finite set is finitely generated. -/
@[to_additive SubAddAction.fg_closure
/-- A `SubAddAction` generated by a finite set is finitely generated. -/]
theorem fg_closure [SMul R M] {s : Set M} (hs : s.Finite) : (closure R s).FG :=
  ⟨s, hs, rfl⟩

/-- The supremum of two finitely generated `SubMulAction`s is finitely generated. -/
@[to_additive SubAddAction.FG.sup
/-- The supremum of two finitely generated `SubAddAction`s is finitely generated. -/]
theorem FG.sup [SMul R M] {p q : SubMulAction R M} (hp : p.FG) (hq : q.FG) : (p ⊔ q).FG := by
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  exact ⟨s ∪ t, hs.union ht, (closure_union s t).symm⟩

/-- A finite bounded supremum of finitely generated `SubMulAction`s is finitely generated. -/
@[to_additive SubAddAction.FG.biSup
/-- A finite bounded supremum of finitely generated `SubAddAction`s is finitely generated. -/]
theorem FG.biSup [SMul R M] {ι : Type*} {s : Set ι} (hs : s.Finite)
    (p : ι → SubMulAction R M) (hp : ∀ i ∈ s, (p i).FG) : (⨆ i ∈ s, p i).FG := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using FG.bot
  | @insert a s _ _ ih =>
    rw [iSup_insert]
    exact FG.sup (hp a (Set.mem_insert a s))
      (ih fun i hi ↦ hp i (Set.mem_insert_of_mem a hi))

/-- A finite indexed supremum of finitely generated `SubMulAction`s is finitely generated. -/
@[to_additive SubAddAction.FG.iSup
/-- A finite indexed supremum of finitely generated `SubAddAction`s is finitely generated. -/]
theorem FG.iSup [SMul R M] {ι : Sort*} [Finite ι] (p : ι → SubMulAction R M)
    (hp : ∀ i, (p i).FG) : (⨆ i, p i).FG := by
  simpa [iSup_plift_down] using
    FG.biSup Set.finite_univ (p ∘ PLift.down) fun i _ ↦ hp i.down

end Finiteness

section ProdPi

open _root_.Prod (fst snd)
open scoped PaperLib.Prod

/-- The product of two `SubMulAction`s as a `SubMulAction` under the componentwise action of
`M × N` on `X × Y`. -/
@[expose, to_additive SubAddAction.prod
/-- The product of two `SubAddAction`s as a `SubAddAction` under the componentwise action of
`M × N` on `X × Y`. -/]
def prod {M N X Y : Type*} [SMul M X] [SMul N Y]
    (p : SubMulAction M X) (q : SubMulAction N Y) : SubMulAction (M × N) (X × Y) where
  carrier := (p : Set X) ×ˢ (q : Set Y)
  smul_mem' mn _ h := ⟨p.smul_mem mn.1 h.1, q.smul_mem mn.2 h.2⟩

/-- Coercion of `PaperLib.SubMulAction.prod` to sets. -/
@[to_additive (attr := norm_cast) SubAddAction.coe_prod
/-- Coercion of `PaperLib.SubAddAction.prod` to sets. -/]
theorem coe_prod {M N X Y : Type*} [SMul M X] [SMul N Y]
    (p : SubMulAction M X) (q : SubMulAction N Y) :
    (prod p q : Set (X × Y)) = (p : Set X) ×ˢ (q : Set Y) :=
  rfl

/-- Membership characterization for `PaperLib.SubMulAction.prod`. -/
@[to_additive (attr := simp, grind =) SubAddAction.mem_prod
/-- Membership characterization for `PaperLib.SubAddAction.prod`. -/]
theorem mem_prod {M N X Y : Type*} [SMul M X] [SMul N Y]
    {p : SubMulAction M X} {q : SubMulAction N Y} {xy : X × Y} :
    xy ∈ prod p q ↔ xy.1 ∈ p ∧ xy.2 ∈ q :=
  Iff.rfl

/-- Closure of a Cartesian product of sets under `M × N` equals the product of the closures. -/
@[to_additive SubAddAction.closure_prod
/-- Closure of a Cartesian product of sets under `M × N` equals the product of the closures. -/]
theorem closure_prod {M N X Y : Type*} [Monoid M] [Monoid N] [MulAction M X] [MulAction N Y]
    (s : Set X) (t : Set Y) :
    closure (M × N) (s ×ˢ t) = prod (closure M s) (closure N t) := by
  ext ⟨x, y⟩
  simp only [mem_closure_iff, mem_prod]
  constructor
  · rintro ⟨⟨m, n⟩, ⟨a, b⟩, ⟨ha, hb⟩, heq⟩
    exact ⟨⟨m, a, ha, congrArg fst heq⟩, ⟨n, b, hb, congrArg snd heq⟩⟩
  · rintro ⟨⟨m, a, ha, rfl⟩, ⟨n, b, hb, rfl⟩⟩
    exact ⟨(m, n), (a, b), ⟨ha, hb⟩, rfl⟩

/-- The product of two finitely generated `SubMulAction`s is finitely generated under `M × N`. -/
@[to_additive SubAddAction.FG.prod
/-- The product of two finitely generated `SubAddAction`s is finitely generated under `M × N`. -/]
theorem FG.prod {M N X Y : Type*} [Monoid M] [Monoid N] [MulAction M X] [MulAction N Y]
    {p : SubMulAction M X} {q : SubMulAction N Y} (hp : p.FG) (hq : q.FG) :
    (prod p q).FG := by
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  exact ⟨s ×ˢ t, Set.Finite.prod hs ht, (closure_prod s t).symm⟩

/-- The indexed product of `SubMulAction`s on `Set.pi I` under the componentwise action of
`∀ i, M i` on `∀ i, X i`. -/
@[expose, to_additive SubAddAction.pi
/-- The indexed product of `SubAddAction`s on `Set.pi I` under the componentwise
action of `∀ i, M i` on `∀ i, X i`. -/]
def pi {ι : Type*} {M : ι → Type*} {X : ι → Type*} [∀ i, SMul (M i) (X i)]
    (I : Set ι) (p : ∀ i, SubMulAction (M i) (X i)) :
    SubMulAction (∀ i, M i) (∀ i, X i) where
  carrier := I.pi fun i ↦ (p i : Set (X i))
  smul_mem' m _ h i hi := (p i).smul_mem (m i) (h i hi)

/-- Coercion of `PaperLib.SubMulAction.pi` to sets. -/
@[to_additive (attr := norm_cast) SubAddAction.coe_pi
/-- Coercion of `PaperLib.SubAddAction.pi` to sets. -/]
theorem coe_pi {ι : Type*} {M : ι → Type*} {X : ι → Type*} [∀ i, SMul (M i) (X i)]
    (I : Set ι) (p : ∀ i, SubMulAction (M i) (X i)) :
    (pi I p : Set (∀ i, X i)) = I.pi fun i ↦ (p i : Set (X i)) :=
  rfl

/-- Membership characterization for `PaperLib.SubMulAction.pi`. -/
@[to_additive (attr := simp, grind =) SubAddAction.mem_pi
/-- Membership characterization for `PaperLib.SubAddAction.pi`. -/]
theorem mem_pi {ι : Type*} {M : ι → Type*} {X : ι → Type*} [∀ i, SMul (M i) (X i)]
    (I : Set ι) {p : ∀ i, SubMulAction (M i) (X i)} {x : ∀ i, X i} :
    x ∈ pi I p ↔ ∀ i ∈ I, x i ∈ p i :=
  Iff.rfl

/-- Closure of `Set.univ.pi s` under `∀ i, M i` equals the indexed product of the closures. -/
@[to_additive SubAddAction.closure_pi_univ
/-- Closure of `Set.univ.pi s` under `∀ i, M i` equals the indexed product of the closures. -/]
theorem closure_pi_univ {ι : Type*} {M : ι → Type*} {X : ι → Type*}
    [∀ i, Monoid (M i)] [∀ i, MulAction (M i) (X i)] (s : ∀ i, Set (X i)) :
    closure (∀ i, M i) (Set.univ.pi s) = pi Set.univ fun i ↦ closure (M i) (s i) := by
  classical
  ext x
  simp only [mem_closure_iff, mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨m, y, hy, rfl⟩ i
    exact ⟨m i, y i, hy i trivial, rfl⟩
  · intro hx
    choose m hm using hx
    choose y hy using hm
    exact ⟨m, y, fun i _ ↦ (hy i).1, funext fun i ↦ (hy i).2⟩

/-- A finite indexed product of finitely generated `SubMulAction`s is finitely generated. -/
@[to_additive SubAddAction.FG.pi
/-- A finite indexed product of finitely generated `SubAddAction`s is finitely generated. -/]
theorem FG.pi {ι : Type*} [Finite ι] {M : ι → Type*} {X : ι → Type*}
    [∀ i, Monoid (M i)] [∀ i, MulAction (M i) (X i)]
    {p : ∀ i, SubMulAction (M i) (X i)} (hp : ∀ i, (p i).FG) :
    (pi Set.univ p).FG := by
  classical
  choose s hs hps using hp
  refine ⟨Set.univ.pi s, Set.Finite.pi hs, ?_⟩
  rw [closure_pi_univ]
  ext x
  simp [hps]

end ProdPi

section RestrictLe

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- Scalar restriction of an `N₂`-stable subset `Y` to a smaller submonoid `N₁ ≤ N₂`. -/
@[expose, to_additive SubAddAction.restrictLe
/-- Scalar restriction of an `N₂`-stable subset `Y` to a smaller additive submonoid
`N₁ ≤ N₂`. -/]
def restrictLe {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) (Y : SubMulAction N₂ X) :
    SubMulAction N₁ X where
  carrier := (Y : Set X)
  smul_mem' n _ hx := Y.smul_mem ⟨n.1, h n.2⟩ hx

/-- Membership in `restrictLe h Y` is membership in `Y`. -/
@[to_additive (attr := simp, grind =) SubAddAction.mem_restrictLe
/-- Membership in `restrictLe h Y` is membership in `Y`. -/]
lemma mem_restrictLe {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) (Y : SubMulAction N₂ X) {x : X} :
    x ∈ restrictLe h Y ↔ x ∈ Y :=
  Iff.rfl

/-- Coercion of `restrictLe h Y` to `Set X` equals the coercion of `Y`. -/
@[to_additive (attr := simp, grind =) SubAddAction.coe_restrictLe
/-- Coercion of `restrictLe h Y` to `Set X` equals the coercion of `Y`. -/]
lemma coe_restrictLe {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) (Y : SubMulAction N₂ X) :
    ((restrictLe h Y : SubMulAction N₁ X) : Set X) = (Y : Set X) :=
  rfl

/-- Scalar restriction along `le_refl` is the identity. -/
@[to_additive (attr := simp, grind =) SubAddAction.restrictLe_refl
/-- Scalar restriction along `le_refl` is the identity. -/]
lemma restrictLe_refl {N : Submonoid M} (Y : SubMulAction N X) :
    restrictLe (le_refl N) Y = Y :=
  rfl

/-- Successive scalar restrictions compose along transitivity of `≤`. -/
@[to_additive (attr := simp, grind =) SubAddAction.restrictLe_trans
/-- Successive scalar restrictions compose along transitivity of `≤`. -/]
lemma restrictLe_trans {N₁ N₂ N₃ : Submonoid M} (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃)
    (Y : SubMulAction N₃ X) :
    restrictLe h₁₂ (restrictLe h₂₃ Y) = restrictLe (h₁₂.trans h₂₃) Y :=
  rfl

/-- Scalar restriction is monotone in the `SubMulAction` argument. -/
@[to_additive (attr := gcongr) SubAddAction.restrictLe_mono
/-- Scalar restriction is monotone in the `SubAddAction` argument. -/]
lemma restrictLe_mono {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) {Y₁ Y₂ : SubMulAction N₂ X}
    (hY : Y₁ ≤ Y₂) : restrictLe h Y₁ ≤ restrictLe h Y₂ :=
  hY

/-- Scalar restriction preserves `⊥`. -/
@[to_additive (attr := simp) SubAddAction.restrictLe_bot
/-- Scalar restriction preserves `⊥`. -/]
lemma restrictLe_bot {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) :
    restrictLe h (⊥ : SubMulAction N₂ X) = ⊥ :=
  rfl

/-- Scalar restriction preserves `⊤`. -/
@[to_additive (attr := simp) SubAddAction.restrictLe_top
/-- Scalar restriction preserves `⊤`. -/]
lemma restrictLe_top {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) :
    restrictLe h (⊤ : SubMulAction N₂ X) = ⊤ :=
  rfl

/-- Scalar restriction preserves binary infima. -/
@[to_additive (attr := simp) SubAddAction.restrictLe_inf
/-- Scalar restriction preserves binary infima. -/]
lemma restrictLe_inf {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) (Y₁ Y₂ : SubMulAction N₂ X) :
    restrictLe h (Y₁ ⊓ Y₂) = restrictLe h Y₁ ⊓ restrictLe h Y₂ :=
  rfl

/-- Scalar restriction preserves binary suprema. -/
@[to_additive (attr := simp) SubAddAction.restrictLe_sup
/-- Scalar restriction preserves binary suprema. -/]
lemma restrictLe_sup {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂) (Y₁ Y₂ : SubMulAction N₂ X) :
    restrictLe h (Y₁ ⊔ Y₂) = restrictLe h Y₁ ⊔ restrictLe h Y₂ :=
  rfl

/-- Scalar restriction preserves indexed infima. -/
@[to_additive SubAddAction.restrictLe_iInf
/-- Scalar restriction preserves indexed infima. -/]
lemma restrictLe_iInf {ι : Sort*} {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂)
    (Y : ι → SubMulAction N₂ X) :
    restrictLe h (⨅ i, Y i) = ⨅ i, restrictLe h (Y i) := by
  ext x
  simp

/-- Scalar restriction preserves bounded infima. -/
@[to_additive SubAddAction.restrictLe_biInf
/-- Scalar restriction preserves bounded infima. -/]
lemma restrictLe_biInf {ι : Type*} {s : Set ι} {N₁ N₂ : Submonoid M} (h : N₁ ≤ N₂)
    (Y : ι → SubMulAction N₂ X) :
    restrictLe h (⨅ i ∈ s, Y i) = ⨅ i ∈ s, restrictLe h (Y i) := by
  ext x
  simp

end RestrictLe

end SubMulAction

end PaperLib
