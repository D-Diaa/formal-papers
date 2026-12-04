module

public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.ZMod.Basic

/-!
# Additive Defect Rigidity on Finite Groups

This module formalizes additive-pair and non-additive-pair counts for maps between additive
structures and establishes the linear non-additive defect lower bound on finite (not necessarily
abelian) groups:

- Additive pairs (`IsAdditivePair`) and cardinalities of additive and non-additive pairs
  (`additivePairCount`, `nonAdditivePairCount`), together with their finite-domain complementarity
  identity (`additivePairCount_add_nonAdditivePairCount`) and characterization of globally additive
  maps (`nonAdditivePairCount_eq_zero_iff`, `additivePairCount_eq_card_sq_iff`).
- Zero-argument defect bounds when $f(0) \neq 0$ (`not_isAdditivePair_zero_right_of_map_zero_ne`,
  `not_isAdditivePair_zero_left_of_map_zero_ne`, `card_le_nonAdditivePairCount_of_map_zero_ne`,
  `two_mul_card_sub_one_le_nonAdditivePairCount_of_map_zero_ne`).
- The associative four-pair obstruction (`not_forall_four_isAdditivePair`) and the linear lower
  bound $|G| \le 4 \cdot |\mathcal{N}(f)|$ for every non-homomorphic map $f : G \to H$ between
  arbitrary finite and target additive groups (`card_le_four_mul_nonAdditivePairCount`,
  `four_mul_additivePairCount_add_card_le`).
- Order-$2$ additivity rigidity (`isAdditivePair_of_card_eq_two`) and sharpness on
  $\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$ via the standard lift (`zmodTwoLiftInt`,
  `nonAdditivePairCount_zmodTwoLiftInt`, `additivePairCount_zmodTwoLiftInt`), plus nontrivial
  separation witnesses.

## Main declarations

- `DistribDegree.IsAdditivePair`, `DistribDegree.additivePairCount`,
  `DistribDegree.nonAdditivePairCount`: additive pair predicate and pair-count functionals.
- `DistribDegree.additivePairCount_add_nonAdditivePairCount`,
  `DistribDegree.nonAdditivePairCount_eq_zero_iff`,
  `DistribDegree.additivePairCount_eq_card_sq_iff`, `DistribDegree.nonAdditivePairCount_pos_iff`,
  `DistribDegree.nonAdditivePairCount_le_card_of_imp`: partition and monotonicity APIs on finite
  domains.
- `DistribDegree.not_forall_four_isAdditivePair`,
  `DistribDegree.card_le_four_mul_nonAdditivePairCount`,
  `DistribDegree.four_mul_additivePairCount_add_card_le`: associative four-tuple obstruction and
  $|G|/4$ additive defect rigidity on finite groups.
- `DistribDegree.isAdditivePair_of_card_eq_two`, `DistribDegree.zmodTwoLiftInt`,
  `DistribDegree.nonAdditivePairCount_zmodTwoLiftInt`,
  `DistribDegree.additivePairCount_zmodTwoLiftInt`: order-$2$ rigidity and sharpness witnesses.
-/

@[expose] public section

namespace DistribDegree

section AdditivePairDefs

variable {G H : Type*} [Add G] [Add H]

/-- An ordered pair $(x, y) \in G \times G$ is an additive pair for $f : G \to H$ if
$f(x + y) = f(x) + f(y)$. -/
def IsAdditivePair (f : G → H) (x y : G) : Prop :=
  f (x + y) = f x + f y

/-- Definitional equality for `IsAdditivePair`. -/
lemma isAdditivePair_def (f : G → H) (x y : G) :
    IsAdditivePair f x y = (f (x + y) = f x + f y) :=
  rfl

/-- Unfolding equivalence characterizing `IsAdditivePair f x y` by $f(x + y) = f(x) + f(y)$. -/
@[simp, grind =]
lemma isAdditivePair_iff {f : G → H} {x y : G} :
    IsAdditivePair f x y ↔ f (x + y) = f x + f y :=
  Iff.rfl

/-- Cardinality (`Nat.card`) of the subtype of ordered pairs $(x, y) \in G \times G$ at which
$f : G \to H$ is additive. -/
noncomputable def additivePairCount (f : G → H) : ℕ :=
  Nat.card {p : G × G // IsAdditivePair f p.1 p.2}

/-- Definitional equality for `additivePairCount`. -/
lemma additivePairCount_def (f : G → H) :
    additivePairCount f = Nat.card {p : G × G // IsAdditivePair f p.1 p.2} :=
  rfl

/-- Cardinality (`Nat.card`) of the subtype of ordered pairs $(x, y) \in G \times G$ at which
$f : G \to H$ fails additivity. -/
noncomputable def nonAdditivePairCount (f : G → H) : ℕ :=
  Nat.card {p : G × G // ¬ IsAdditivePair f p.1 p.2}

/-- Definitional equality for `nonAdditivePairCount`. -/
lemma nonAdditivePairCount_def (f : G → H) :
    nonAdditivePairCount f = Nat.card {p : G × G // ¬ IsAdditivePair f p.1 p.2} :=
  rfl

end AdditivePairDefs

private lemma natCard_prod_subtype_eq_card_filter {G : Type*} [Fintype G]
    (P : G × G → Prop) [DecidablePred P] :
    Nat.card {p : G × G // P p} = (Finset.univ.filter P).card :=
  Nat.subtype_card (Finset.univ.filter P) fun p ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

section AdditivePairCountsFinite

variable {G H : Type*} [Add G] [Finite G] [Add H]

/-- On a finite domain $G$, the non-additive pair count of $f : G \to H$ vanishes if and only if
$f$ preserves addition on all pairs in $G$. -/
@[simp]
lemma nonAdditivePairCount_eq_zero_iff {f : G → H} :
    nonAdditivePairCount f = 0 ↔ ∀ x y : G, f (x + y) = f x + f y := by
  classical
  let _ := Fintype.ofFinite G
  rw [nonAdditivePairCount_def, natCard_prod_subtype_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h x y
    exact isAdditivePair_iff.mp (not_not.mp (h (Finset.mem_univ (x, y))))
  · simp only [Finset.mem_univ, not_not, isAdditivePair_iff, forall_true_left]
    exact fun h p ↦ h p.1 p.2

/-- On a finite domain $G$, the non-additive pair count of $f : G \to H$ is positive if and only if
$f$ fails additivity on at least one pair $(x, y) \in G \times G$. -/
lemma nonAdditivePairCount_pos_iff {f : G → H} :
    0 < nonAdditivePairCount f ↔ ∃ x y : G, f (x + y) ≠ f x + f y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, nonAdditivePairCount_eq_zero_iff]
  push Not
  rfl

/-- On a finite domain $G$, pointwise implication from non-additivity to a pair predicate $P$
bounds `nonAdditivePairCount` above by the cardinality of pairs satisfying $P$. -/
lemma nonAdditivePairCount_le_card_of_imp {f : G → H} {P : G × G → Prop}
    (himp : ∀ p : G × G, ¬ IsAdditivePair f p.1 p.2 → P p) :
    nonAdditivePairCount f ≤ Nat.card {p : G × G // P p} := by
  classical
  let _ := Fintype.ofFinite G
  rw [nonAdditivePairCount_def, natCard_prod_subtype_eq_card_filter,
    natCard_prod_subtype_eq_card_filter]
  exact Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, himp p (Finset.mem_filter.mp hp).2⟩

end AdditivePairCountsFinite

section AdditivePairCountsFintype

variable {G H : Type*} [Add G] [Fintype G] [Add H]

/-- Every ordered pair in $G \times G$ is either additive or non-additive for $f$, so on a finite
domain $G$ the two counts sum to $|G|^2$. -/
lemma additivePairCount_add_nonAdditivePairCount (f : G → H) :
    additivePairCount f + nonAdditivePairCount f = Fintype.card G ^ 2 := by
  classical
  rw [additivePairCount_def, nonAdditivePairCount_def,
    natCard_prod_subtype_eq_card_filter, natCard_prod_subtype_eq_card_filter,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod, sq]

/-- On a finite domain $G$, the additive pair count of $f : G \to H$ equals $|G|^2$ if and only if
$f$ preserves addition on all pairs in $G$. -/
@[simp]
lemma additivePairCount_eq_card_sq_iff {f : G → H} :
    additivePairCount f = Fintype.card G ^ 2 ↔ ∀ x y : G, f (x + y) = f x + f y := by
  have hsum := additivePairCount_add_nonAdditivePairCount f
  have hiff : additivePairCount f = Fintype.card G ^ 2 ↔ nonAdditivePairCount f = 0 := by omega
  exact hiff.trans nonAdditivePairCount_eq_zero_iff

end AdditivePairCountsFintype

section ZeroDefectAndAssociativeRigidity

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- If $f(0) \neq 0$, no pair of the form $(x, 0)$ is additive for $f$. -/
lemma not_isAdditivePair_zero_right_of_map_zero_ne {f : G → H} (hf0 : f 0 ≠ 0) (x : G) :
    ¬ IsAdditivePair f x 0 := by
  intro h
  rw [isAdditivePair_iff, add_zero] at h
  exact hf0 (add_left_cancel (h.symm.trans (add_zero (f x)).symm))

/-- If $f(0) \neq 0$, no pair of the form $(0, x)$ is additive for $f$. -/
lemma not_isAdditivePair_zero_left_of_map_zero_ne {f : G → H} (hf0 : f 0 ≠ 0) (x : G) :
    ¬ IsAdditivePair f 0 x := by
  intro h
  rw [isAdditivePair_iff, zero_add] at h
  exact hf0 (add_right_cancel (h.symm.trans (zero_add (f x)).symm))

/-- Associative four-pair obstruction on arbitrary (possibly non-abelian) additive groups: if
$f(0) = 0$ and $(b, c)$ is a non-additive pair for $f : G \to H$, then for every $x \in G$, the
four pairs $(b, x)$, $(-x, c)$, $(b + x, -x + c)$, and $(x, -x)$ cannot all be additive for $f$. -/
theorem not_forall_four_isAdditivePair {f : G → H} (hf0 : f 0 = 0) {b c : G}
    (hbc : ¬ IsAdditivePair f b c) (x : G) :
    ¬ (IsAdditivePair f b x ∧ IsAdditivePair f (-x) c ∧
        IsAdditivePair f (b + x) (-x + c) ∧ IsAdditivePair f x (-x)) := by
  rintro ⟨h1, h2, h3, h4⟩
  apply hbc
  rw [isAdditivePair_iff] at h1 h2 h3 h4 ⊢
  have hbc_eq : b + c = (b + x) + (-x + c) := by
    rw [add_assoc b x (-x + c), ← add_assoc x (-x) c, add_neg_cancel, zero_add]
  calc
    f (b + c) = f ((b + x) + (-x + c)) := congr_arg f hbc_eq
    _ = f (b + x) + f (-x + c) := h3
    _ = (f b + f x) + (f (-x) + f c) := by rw [h1, h2]
    _ = f b + (f x + f (-x)) + f c := by simp only [add_assoc]
    _ = f b + f (x + -x) + f c := by rw [← h4]
    _ = f b + f 0 + f c := by rw [add_neg_cancel]
    _ = f b + f c := by rw [hf0, add_zero]

section FiniteGroupBounds

variable [Fintype G]

private lemma card_filter_mem_le_of_injective {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (B : Finset β) :
    (Finset.univ.filter fun x ↦ g x ∈ B).card ≤ B.card :=
  calc
    (Finset.univ.filter fun x ↦ g x ∈ B).card
      = ((Finset.univ.filter fun x ↦ g x ∈ B).image g).card :=
        (Finset.card_image_of_injective _ hg).symm
    _ ≤ B.card := Finset.card_le_card fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2

/-- If $f : G \to H$ satisfies $f(0) \neq 0$ on a finite additive group $G$, at least $|G|$ ordered
pairs fail additivity. -/
lemma card_le_nonAdditivePairCount_of_map_zero_ne {f : G → H} (hf0 : f 0 ≠ 0) :
    Fintype.card G ≤ nonAdditivePairCount f := by
  classical
  let B := Finset.univ.filter fun p : G × G ↦ ¬ IsAdditivePair f p.1 p.2
  have hB : nonAdditivePairCount f = B.card := by
    rw [nonAdditivePairCount_def, natCard_prod_subtype_eq_card_filter]
  have huniv : (Finset.univ.filter fun x : G ↦ (x, (0 : G)) ∈ B) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_isAdditivePair_zero_right_of_map_zero_ne hf0 x⟩
  have hinj : Function.Injective (fun x : G ↦ (x, (0 : G))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hle := card_filter_mem_le_of_injective (fun x : G ↦ (x, (0 : G))) hinj B
  rwa [huniv, Finset.card_univ, ← hB] at hle

/-- If $f : G \to H$ satisfies $f(0) \neq 0$ on a finite additive group $G$, the union of the
zero-column and zero-row pairs gives at least $2|G| - 1$ non-additive pairs. -/
lemma two_mul_card_sub_one_le_nonAdditivePairCount_of_map_zero_ne {f : G → H} (hf0 : f 0 ≠ 0) :
    2 * Fintype.card G - 1 ≤ nonAdditivePairCount f := by
  classical
  let B := Finset.univ.filter fun p : G × G ↦ ¬ IsAdditivePair f p.1 p.2
  have hB : nonAdditivePairCount f = B.card := by
    rw [nonAdditivePairCount_def, natCard_prod_subtype_eq_card_filter]
  let R : Finset (G × G) := Finset.univ.image fun x : G ↦ (x, (0 : G))
  let C : Finset (G × G) := Finset.univ.image fun x : G ↦ ((0 : G), x)
  have hR_card : R.card = Fintype.card G := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hC_card : C.card = Fintype.card G := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ]
  have hsub : R ∪ C ⊆ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpR | hpC
    · rcases Finset.mem_image.mp hpR with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_isAdditivePair_zero_right_of_map_zero_ne hf0 x⟩
    · rcases Finset.mem_image.mp hpC with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_isAdditivePair_zero_left_of_map_zero_ne hf0 x⟩
  have hinter : R ∩ C ⊆ {(0, 0)} := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpR, hpC⟩
    rcases Finset.mem_image.mp hpR with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hpC with ⟨y, _, hy⟩
    have hp1 : p.1 = 0 := by rw [← hy]
    have hp2 : p.2 = 0 := by rw [← hx]
    exact Finset.mem_singleton.mpr (Prod.ext hp1 hp2)
  have hinter_le : (R ∩ C).card ≤ 1 :=
    (Finset.card_le_card hinter).trans (by rw [Finset.card_singleton])
  have hunion_eq := Finset.card_union_add_card_inter R C
  have hunion_le : (R ∪ C).card ≤ B.card := Finset.card_le_card hsub
  omega

/-- Linear additive defect lower bound on finite groups: if $f : G \to H$ between additive groups
is not an additive homomorphism, then $|G| \le 4 \cdot |\mathcal{N}(f)|$. -/
theorem card_le_four_mul_nonAdditivePairCount {f : G → H}
    (hne : ∃ x y : G, f (x + y) ≠ f x + f y) :
    Fintype.card G ≤ 4 * nonAdditivePairCount f := by
  by_cases hf0 : f 0 = 0
  · classical
    obtain ⟨b, c, hbc_ne⟩ := hne
    have hbc : ¬ IsAdditivePair f b c := fun h ↦ hbc_ne (isAdditivePair_iff.mp h)
    let B := Finset.univ.filter fun p : G × G ↦ ¬ IsAdditivePair f p.1 p.2
    have hB : nonAdditivePairCount f = B.card := by
      rw [nonAdditivePairCount_def, natCard_prod_subtype_eq_card_filter]
    let S₁ := Finset.univ.filter fun x : G ↦ (b, x) ∈ B
    let S₂ := Finset.univ.filter fun x : G ↦ (-x, c) ∈ B
    let S₃ := Finset.univ.filter fun x : G ↦ (b + x, -x + c) ∈ B
    let S₄ := Finset.univ.filter fun x : G ↦ (x, -x) ∈ B
    have hS₁ : S₁.card ≤ B.card :=
      card_filter_mem_le_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2) B
    have hS₂ : S₂.card ≤ B.card :=
      card_filter_mem_le_of_injective _ (fun _ _ h ↦ neg_inj.mp (Prod.mk.inj h).1) B
    have hS₃ : S₃.card ≤ B.card :=
      card_filter_mem_le_of_injective _ (fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).1) B
    have hS₄ : S₄.card ≤ B.card :=
      card_filter_mem_le_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1) B
    have hcov : (Finset.univ : Finset G) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
      intro x _
      by_contra hx
      simp only [Finset.mem_union, not_or, S₁, S₂, S₃, S₄, B, Finset.mem_filter,
        Finset.mem_univ, true_and, not_not] at hx
      exact not_forall_four_isAdditivePair hf0 hbc x ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
    have hcard_cov : Fintype.card G ≤ (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card := by
      simpa only [Finset.card_univ] using Finset.card_le_card hcov
    have hu1234 : (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
      calc
        (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ (S₁ ∪ S₂ ∪ S₃).card + S₄.card := Finset.card_union_le _ _
        _ ≤ (S₁ ∪ S₂).card + S₃.card + S₄.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ S₁.card + S₂.card + S₃.card + S₄.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    omega
  · have h1 := card_le_nonAdditivePairCount_of_map_zero_ne hf0
    omega

/-- Complementary additive-pair upper bound on finite groups: if $f : G \to H$ is not globally
additive, then $4 \cdot |\mathcal{A}(f)| + |G| \le 4 |G|^2$. -/
theorem four_mul_additivePairCount_add_card_le {f : G → H}
    (hne : ∃ x y : G, f (x + y) ≠ f x + f y) :
    4 * additivePairCount f + Fintype.card G ≤ 4 * Fintype.card G ^ 2 := by
  have hsum := additivePairCount_add_nonAdditivePairCount f
  have hbd := card_le_four_mul_nonAdditivePairCount hne
  omega

end FiniteGroupBounds

end ZeroDefectAndAssociativeRigidity

section OrderTwoRigidityAndWitnesses

/-- Order-$2$ additivity rigidity: on a finite additive group $G$ of cardinality $2$, any map
$f : G \to H$ into an additive group satisfying $f(0) = 0$ and $f(y) + f(y) = 0$ for all $y \in G$
is additive on every pair $(x, y) \in G \times G$. -/
theorem isAdditivePair_of_card_eq_two {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H]
    (hcard : Fintype.card G = 2) {f : G → H} (hf0 : f 0 = 0) (hf2 : ∀ y : G, f y + f y = 0)
    (x y : G) : IsAdditivePair f x y := by
  rw [isAdditivePair_iff]
  by_cases hx : x = 0
  · subst hx
    rw [zero_add, hf0, zero_add]
  by_cases hy : y = 0
  · subst hy
    rw [add_zero, hf0, add_zero]
  obtain ⟨z, _, hz_uniq⟩ :=
    (Nat.card_eq_two_iff' (0 : G)).mp (by rw [Nat.card_eq_fintype_card, hcard])
  have hyx : y = x := (hz_uniq y hy).trans (hz_uniq x hx).symm
  rw [hyx]
  have hxx : x + x = 0 := by
    by_contra hne
    have hxx_eq : x + x = x := (hz_uniq (x + x) hne).trans (hz_uniq x hx).symm
    exact hx (add_left_cancel (hxx_eq.trans (add_zero x).symm))
  rw [hxx, hf0, (hf2 x).symm]

/-- Standard representative lift $\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$ sending
$\overline{0} \mapsto 0$ and $\overline{1} \mapsto 1$, attaining the extremal $|G|/4$
non-additive defect at $|G| = 2$. -/
def zmodTwoLiftInt (x : ZMod 2) : ℤ :=
  (x.val : ℤ)

/-- Definitional equality for `zmodTwoLiftInt`. -/
lemma zmodTwoLiftInt_def (x : ZMod 2) : zmodTwoLiftInt x = (x.val : ℤ) :=
  rfl

/-- `zmodTwoLiftInt` maps $0 \in \mathbb{Z}/2\mathbb{Z}$ to $0 \in \mathbb{Z}$. -/
@[simp, grind =]
lemma zmodTwoLiftInt_zero : zmodTwoLiftInt 0 = 0 :=
  rfl

/-- `zmodTwoLiftInt` maps $1 \in \mathbb{Z}/2\mathbb{Z}$ to $1 \in \mathbb{Z}$. -/
@[simp, grind =]
lemma zmodTwoLiftInt_one : zmodTwoLiftInt 1 = 1 :=
  rfl

/-- The pair $(1, 1) \in \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ is non-additive for
`zmodTwoLiftInt`. -/
theorem not_isAdditivePair_zmodTwoLiftInt_one_one :
    ¬ IsAdditivePair zmodTwoLiftInt 1 1 := by
  rw [isAdditivePair_iff]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zmodTwoLiftInt_zero, zmodTwoLiftInt_one]
  omega

/-- The standard lift $\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$ has exactly $1$ non-additive pair,
namely $(1, 1)$. -/
theorem nonAdditivePairCount_zmodTwoLiftInt :
    nonAdditivePairCount zmodTwoLiftInt = 1 := by
  rw [nonAdditivePairCount_def]
  have hset : ∀ p : ZMod 2 × ZMod 2,
      p ∈ ({(1, 1)} : Finset (ZMod 2 × ZMod 2)) ↔ ¬ IsAdditivePair zmodTwoLiftInt p.1 p.2 := by
    simp only [Finset.mem_singleton, isAdditivePair_iff]
    decide
  rw [Nat.subtype_card {(1, 1)} hset, Finset.card_singleton]

/-- The standard lift $\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$ has exactly $3$ additive pairs,
attaining $4 \cdot 3 + 2 \le 4 \cdot 2^2$. -/
theorem additivePairCount_zmodTwoLiftInt :
    additivePairCount zmodTwoLiftInt = 3 := by
  have hsum := additivePairCount_add_nonAdditivePairCount zmodTwoLiftInt
  rw [nonAdditivePairCount_zmodTwoLiftInt, ZMod.card 2] at hsum
  omega

/-- Positive witness for `IsAdditivePair` on nontrivial domain and codomain groups. -/
theorem exists_nontrivial_isAdditivePair :
    ∃ (G H : Type) (instG : AddGroup G) (instH : AddGroup H) (f : G → H) (x y : G),
      Nontrivial G ∧ Nontrivial H ∧ @IsAdditivePair G H instG.toAdd instH.toAdd f x y :=
  ⟨ZMod 2, ℤ, inferInstance, inferInstance, zmodTwoLiftInt, 1, 0,
    inferInstance, inferInstance,
    isAdditivePair_iff.mpr (by rw [add_zero, zmodTwoLiftInt_zero, add_zero])⟩

/-- Negative witness for `IsAdditivePair` on nontrivial domain and codomain groups. -/
theorem exists_nontrivial_not_isAdditivePair :
    ∃ (G H : Type) (instG : AddGroup G) (instH : AddGroup H) (f : G → H) (x y : G),
      Nontrivial G ∧ Nontrivial H ∧ ¬ @IsAdditivePair G H instG.toAdd instH.toAdd f x y :=
  ⟨ZMod 2, ℤ, inferInstance, inferInstance, zmodTwoLiftInt, 1, 1,
    inferInstance, inferInstance, not_isAdditivePair_zmodTwoLiftInt_one_one⟩

/-- Nontrivial finite-group witness attaining `nonAdditivePairCount f = 1`. -/
theorem exists_nontrivial_nonAdditivePairCount_eq_one :
    ∃ (G H : Type) (instG : AddGroup G) (instH : AddGroup H) (f : G → H),
      Finite G ∧ Nontrivial G ∧ Nontrivial H ∧
        @nonAdditivePairCount G H instG.toAdd instH.toAdd f = 1 :=
  ⟨ZMod 2, ℤ, inferInstance, inferInstance, zmodTwoLiftInt,
    inferInstance, inferInstance, inferInstance, nonAdditivePairCount_zmodTwoLiftInt⟩

/-- Nontrivial finite-group witness attaining `nonAdditivePairCount f = 0` via the identity
homomorphism on $\mathbb{Z}/2\mathbb{Z}$. -/
theorem exists_nontrivial_nonAdditivePairCount_eq_zero :
    ∃ (G H : Type) (instG : AddGroup G) (instH : AddGroup H) (f : G → H),
      Finite G ∧ Nontrivial G ∧ Nontrivial H ∧
        @nonAdditivePairCount G H instG.toAdd instH.toAdd f = 0 :=
  ⟨ZMod 2, ZMod 2, inferInstance, inferInstance, id,
    inferInstance, inferInstance, inferInstance,
    nonAdditivePairCount_eq_zero_iff.mpr fun _ _ ↦ rfl⟩

end OrderTwoRigidityAndWitnesses

end DistribDegree
