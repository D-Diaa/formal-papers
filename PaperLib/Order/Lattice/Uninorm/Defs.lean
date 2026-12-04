module

public import Mathlib.Order.LatticeIntervals

/-!
# Uninorms, Triangular Norms, Triangular Conorms, and Incomparability Sets on Bounded Lattices

This module develops the foundational theory of incomparability sets in partially ordered sets and
of uninorms, triangular norms (t-norms), and triangular conorms (t-conorms) on bounded lattices,
together with subinterval restrictions to principal ideals and filters, characteristic classes
($\mathcal{U}_{\min}^*$, $\mathcal{U}_{\max}^*$, $\mathcal{U}_\bot^*$, $\mathcal{U}_\top^*$), order
duality on `Lᵒᵈ`, transport along order isomorphisms, and canonical meet, join, and drastic
examples.

## Main definitions

- `PaperLib.Lattice.Incomp`, `PaperLib.Lattice.incompSet`, `PaperLib.Lattice.incompCompSet`,
  `PaperLib.Lattice.incompPairSet`: incomparability relation $x \parallel y$ and the sets $I_a$,
  $I_a^b$, and $I_{a,b}$ on a partially ordered set.
- `PaperLib.Lattice.IsUninorm`, `PaperLib.Lattice.IsTNorm`, `PaperLib.Lattice.IsTConorm`,
  `PaperLib.Lattice.Uninorm`: characteristic predicates and bundled structure for uninorms, t-norms,
  and t-conorms on bounded lattices.
- `PaperLib.Lattice.IsIdempotentElem`, `PaperLib.Lattice.IsIdempotent`,
  `PaperLib.Lattice.IsConjunctive`, `PaperLib.Lattice.IsDisjunctive`, `PaperLib.Lattice.InUMinStar`,
  `PaperLib.Lattice.InUMaxStar`, `PaperLib.Lattice.InUBotStar`, `PaperLib.Lattice.InUTopStar`:
  special properties and structural classes of uninorms on bounded lattices.
- `PaperLib.Lattice.IsUninorm.restrictIic`, `PaperLib.Lattice.IsUninorm.restrictIci`: induced
  t-norm on `Set.Iic e` and induced t-conorm on `Set.Ici e`.
- `PaperLib.Lattice.dualOp`, `PaperLib.Lattice.Uninorm.dual`, `PaperLib.Lattice.Uninorm.dualEquiv`,
  `PaperLib.Lattice.orderDualIicIsoIci`, `PaperLib.Lattice.orderDualIciIsoIic`: order-dual binary
  operations and interval order isomorphisms.
- `PaperLib.Lattice.infTNorm`, `PaperLib.Lattice.supTConorm`, `PaperLib.Lattice.drasticTNorm`,
  `PaperLib.Lattice.drasticTConorm`: canonical meet t-norm, join t-conorm, drastic t-norm, and
  drastic t-conorm on bounded lattices.

## Main results

- `PaperLib.Lattice.Iic_eq_union_three`, `PaperLib.Lattice.compl_Iic_eq_union_three`,
  `PaperLib.Lattice.six_way_cases_of_le`, `PaperLib.Lattice.Ici_eq_union_three`,
  `PaperLib.Lattice.compl_Ici_eq_union_three`, `PaperLib.Lattice.six_way_cases_dual_of_le`:
  six-way order partitions for $e \le a$ and $b \le e$ with pairwise disjointness lemmas.
- `PaperLib.Lattice.IsUninorm.isTNorm_restrictIic`,
  `PaperLib.Lattice.IsUninorm.isTConorm_restrictIci`: interval restrictions of a uninorm form a
  t-norm on `Set.Iic e` and a t-conorm on `Set.Ici e`.
- `PaperLib.Lattice.isUninorm_dualOp_iff`, `PaperLib.Lattice.isTNorm_dualOp_iff`,
  `PaperLib.Lattice.isTConorm_dualOp_iff`, `PaperLib.Lattice.IsUninorm.orderIso_iff`:
  order-duality invariance and order-isomorphism transport for uninorms.
- `PaperLib.Lattice.isTNorm_inf`, `PaperLib.Lattice.isTConorm_sup`,
  `PaperLib.Lattice.isTNorm_drasticTNorm`, `PaperLib.Lattice.isTConorm_drasticTConorm`:
  verification of the canonical meet, join, and drastic t-norms and t-conorms.

## References

- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic **8**, Kluwer Academic
  Publishers, Dordrecht, 2000, `doi:10.1007/978-94-015-9540-7`.
- R. R. Yager and A. Rybalov, *Uninorm aggregation operators*, Fuzzy Sets and Systems **80** (1996),
  111–120, `doi:10.1016/0165-0114(95)00133-6`.
- F. Karaçal and R. Mesiar, *Uninorms on bounded lattices*, Fuzzy Sets and Systems **261** (2015),
  33–43 (online 2014), `doi:10.1016/j.fss.2014.05.001`.
- C. Alsina, M. J. Frank, and B. Schweizer, *Associative Functions: Triangular Norms and Copulas*,
  World Scientific, Hackensack, NJ, 2006, `doi:10.1142/6036`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`.

## Tags

uninorm, t-norm, t-conorm, bounded lattice, incomparability, order duality
-/

public section

namespace PaperLib.Lattice

/-! ### 1. Incomparability Relation, Incomparability Sets, and Six-Way Partitions -/

section IncompPartialOrder

variable {L : Type*} [PartialOrder L]

/-- Two elements `x` and `y` of a partially ordered set `L` are **incomparable** (written
$x \parallel y$ in lattice theory) if neither `x ≤ y` nor `y ≤ x` holds. -/
@[expose] def Incomp (x y : L) : Prop := ¬ (x ≤ y ∨ y ≤ x)

@[grind =] lemma incomp_iff {x y : L} : Incomp x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := not_or

lemma Incomp.not_le {x y : L} (h : Incomp x y) : ¬ x ≤ y := (incomp_iff.mp h).1

lemma Incomp.not_ge {x y : L} (h : Incomp x y) : ¬ y ≤ x := (incomp_iff.mp h).2

lemma Incomp.symm {x y : L} (h : Incomp x y) : Incomp y x := incomp_iff.mpr ⟨h.not_ge, h.not_le⟩

lemma incomp_comm {x y : L} : Incomp x y ↔ Incomp y x := ⟨Incomp.symm, Incomp.symm⟩

lemma Incomp.ne {x y : L} (h : Incomp x y) : x ≠ y := fun hxy ↦ h.not_le (hxy ▸ le_rfl)

lemma Incomp.ne' {x y : L} (h : Incomp x y) : y ≠ x := h.symm.ne

lemma not_incomp_self (x : L) : ¬ Incomp x x := fun h ↦ h.not_le le_rfl

lemma not_incomp_iff {x y : L} : ¬ Incomp x y ↔ x ≤ y ∨ y ≤ x := Classical.not_not

@[grind =] lemma incomp_toDual_iff {x y : L} :
    Incomp (OrderDual.toDual x) (OrderDual.toDual y) ↔ Incomp x y := by
  simp [incomp_iff, and_comm]

@[grind =] lemma incomp_ofDual_iff {x y : Lᵒᵈ} :
    Incomp (OrderDual.ofDual x) (OrderDual.ofDual y) ↔ Incomp x y := by
  simp [incomp_iff, and_comm]

/-- The **incomparability set** $I_a = \{x \in L \mid x \parallel a\}$ of elements incomparable
with `a`. -/
@[expose] def incompSet (a : L) : Set L := {x | Incomp x a}

@[simp, grind =] lemma mem_incompSet_iff {x a : L} : x ∈ incompSet a ↔ Incomp x a := Iff.rfl

/-- The **relative incomparability-comparability set**
$I_a^b = \{x \in L \mid x \parallel a \text{ and } x \nparallel b\}$ of elements incomparable with
`a` and comparable with `b`. -/
@[expose] def incompCompSet (a b : L) : Set L := {x | Incomp x a ∧ ¬ Incomp x b}

@[grind =] lemma mem_incompCompSet_iff {x a b : L} :
    x ∈ incompCompSet a b ↔ Incomp x a ∧ ¬ Incomp x b := Iff.rfl

/-- The **joint incomparability set**
$I_{a,b} = \{x \in L \mid x \parallel a \text{ and } x \parallel b\}$ of elements incomparable with
both `a` and `b`. -/
@[expose] def incompPairSet (a b : L) : Set L := {x | Incomp x a ∧ Incomp x b}

@[grind =] lemma mem_incompPairSet_iff {x a b : L} :
    x ∈ incompPairSet a b ↔ Incomp x a ∧ Incomp x b := Iff.rfl

/-- No element is simultaneously incomparable and comparable with `a`: $I_a^a = \emptyset$. -/
@[simp, grind =] lemma incompCompSet_self (a : L) : incompCompSet a a = ∅ := by
  ext; simp [mem_incompCompSet_iff]

/-- Being incomparable with `a` twice is just being incomparable with `a`: $I_{a,a} = I_a$. -/
@[simp, grind =] lemma incompPairSet_self (a : L) : incompPairSet a a = incompSet a := by
  ext; simp [mem_incompPairSet_iff]

/-- Symmetry of the joint incomparability set: $I_{a,b} = I_{b,a}$. -/
lemma incompPairSet_comm (a b : L) : incompPairSet a b = incompPairSet b a := by
  ext; simp [mem_incompPairSet_iff, and_comm]

/-- Decomposition $I_a = I_a^b \cup I_{a,b}$ for any reference element `b`. -/
lemma incompSet_eq_incompCompSet_union_incompPairSet (a b : L) :
    incompSet a = incompCompSet a b ∪ incompPairSet a b := by
  ext x
  simp only [mem_incompSet_iff, Set.mem_union, mem_incompCompSet_iff, mem_incompPairSet_iff]
  by_cases hxb : Incomp x b
  · exact ⟨fun hxa ↦ Or.inr ⟨hxa, hxb⟩, fun h ↦ h.elim And.left And.left⟩
  · exact ⟨fun hxa ↦ Or.inl ⟨hxa, hxb⟩, fun h ↦ h.elim And.left And.left⟩

@[grind =] lemma toDual_mem_incompSet_iff {x a : L} :
    OrderDual.toDual x ∈ incompSet (OrderDual.toDual a) ↔ x ∈ incompSet a := by
  simp [incomp_toDual_iff]

@[grind =] lemma toDual_mem_incompCompSet_iff {x a b : L} :
    OrderDual.toDual x ∈ incompCompSet (OrderDual.toDual a) (OrderDual.toDual b) ↔
      x ∈ incompCompSet a b := by
  simp [mem_incompCompSet_iff, incomp_toDual_iff]

@[grind =] lemma toDual_mem_incompPairSet_iff {x a b : L} :
    OrderDual.toDual x ∈ incompPairSet (OrderDual.toDual a) (OrderDual.toDual b) ↔
      x ∈ incompPairSet a b := by
  simp [mem_incompPairSet_iff, incomp_toDual_iff]

/-- If `e ≤ a` and $x \in I_e^a$, then `x` cannot satisfy `a ≤ x` (else `e ≤ x`), so `x < a`. -/
lemma lt_of_mem_incompCompSet {e a x : L} (hea : e ≤ a) (hx : x ∈ incompCompSet e a) : x < a := by
  rcases hx with ⟨hxe, hxa⟩
  rcases not_incomp_iff.mp hxa with hxa_le | hax_le
  · exact lt_of_le_of_ne hxa_le (fun h ↦ hxe.not_ge (h ▸ hea))
  · exact absurd (hea.trans hax_le) hxe.not_ge

/-- If `e ≤ a` and $z \in I_a^e$, then `z` cannot satisfy `z ≤ e` (else `z ≤ a`), so `e < z`. -/
lemma lt_of_mem_incompCompSet_swap {e a z : L} (hea : e ≤ a) (hz : z ∈ incompCompSet a e) :
    e < z := by
  rcases hz with ⟨hza, hze⟩
  rcases not_incomp_iff.mp hze with hze_le | hez_le
  · exact absurd (hze_le.trans hea) hza.not_le
  · exact lt_of_le_of_ne hez_le (fun h ↦ hza.not_le (h ▸ hea))

/-- Dual order bound: if `b ≤ e` and $x \in I_e^b$, then `b < x`. -/
lemma lt_of_mem_incompCompSet_of_le {b e x : L} (hbe : b ≤ e) (hx : x ∈ incompCompSet e b) :
    b < x :=
  lt_of_mem_incompCompSet (L := Lᵒᵈ) (OrderDual.toDual_le_toDual.mpr hbe)
    (toDual_mem_incompCompSet_iff.mpr hx)

/-- Dual order bound: if `b ≤ e` and $z \in I_b^e$, then `z < e`. -/
lemma lt_of_mem_incompCompSet_swap_of_le {b e z : L} (hbe : b ≤ e) (hz : z ∈ incompCompSet b e) :
    z < e :=
  lt_of_mem_incompCompSet_swap (L := Lᵒᵈ) (OrderDual.toDual_le_toDual.mpr hbe)
    (toDual_mem_incompCompSet_iff.mpr hz)

/-- For `e ≤ a`, the principal ideal `Set.Iic a` decomposes into
`Set.Iic e ∪ incompCompSet e a ∪ Set.Ioc e a`. -/
lemma Iic_eq_union_three {e a : L} (hea : e ≤ a) :
    Set.Iic a = Set.Iic e ∪ incompCompSet e a ∪ Set.Ioc e a := by
  ext x
  simp only [Set.mem_Iic, Set.mem_union, mem_incompCompSet_iff, Set.mem_Ioc]
  refine ⟨fun hxa ↦ ?_, ?_⟩
  · by_cases hxe : x ≤ e
    · exact Or.inl (Or.inl hxe)
    · by_cases hex : e ≤ x
      · exact Or.inr ⟨lt_of_le_of_ne hex (fun h ↦ hxe (h ▸ le_rfl)), hxa⟩
      · exact Or.inl (Or.inr ⟨incomp_iff.mpr ⟨hxe, hex⟩, not_incomp_iff.mpr (Or.inl hxa)⟩)
  · rintro ((hxe | hxI) | hxIoc)
    · exact hxe.trans hea
    · exact (lt_of_mem_incompCompSet hea hxI).le
    · exact hxIoc.2

/-- The complement `(Set.Iic a)ᶜ` decomposes into
`incompCompSet a e ∪ incompPairSet e a ∪ Set.Ioi a` relative to any element `e`. -/
lemma compl_Iic_eq_union_three (e a : L) :
    (Set.Iic a)ᶜ = incompCompSet a e ∪ incompPairSet e a ∪ Set.Ioi a := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_union, mem_incompCompSet_iff,
    mem_incompPairSet_iff, Set.mem_Ioi]
  refine ⟨fun hxa ↦ ?_, ?_⟩
  · by_cases hax : a ≤ x
    · exact Or.inr (lt_of_le_of_ne hax (fun h ↦ hxa (h ▸ le_rfl)))
    · have hIncompA : Incomp x a := incomp_iff.mpr ⟨hxa, hax⟩
      by_cases hIncompE : Incomp x e
      · exact Or.inl (Or.inr ⟨hIncompE, hIncompA⟩)
      · exact Or.inl (Or.inl ⟨hIncompA, hIncompE⟩)
  · rintro ((hxIae | hxIea) | hxIoi)
    · exact hxIae.1.not_le
    · exact hxIea.2.not_le
    · exact not_le_of_gt hxIoi

/-- Six-way partition of a poset `L` relative to `e ≤ a`: every element lies in one of
`Set.Iic e`, $I_e^a$, `Set.Ioc e a`, $I_a^e$, $I_{e,a}$, or `Set.Ioi a`. -/
lemma six_way_cases_of_le {e a : L} (hea : e ≤ a) (x : L) :
    x ∈ Set.Iic e ∨ x ∈ incompCompSet e a ∨ x ∈ Set.Ioc e a ∨
      x ∈ incompCompSet a e ∨ x ∈ incompPairSet e a ∨ x ∈ Set.Ioi a := by
  by_cases hxa : x ≤ a
  · have hmem : x ∈ Set.Iic e ∪ incompCompSet e a ∪ Set.Ioc e a :=
      Iic_eq_union_three hea ▸ hxa
    rcases hmem with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  · have hmem : x ∈ incompCompSet a e ∪ incompPairSet e a ∪ Set.Ioi a :=
      compl_Iic_eq_union_three e a ▸ hxa
    rcases hmem with (h4 | h5) | h6
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

/-- Disjointness of `Set.Iic e` and $I_e^a$. -/
lemma disjoint_Iic_incompCompSet (e a : L) : Disjoint (Set.Iic e) (incompCompSet e a) :=
  Set.disjoint_left.mpr fun _ hxe hxI ↦ hxI.1.not_le hxe

/-- Disjointness of `Set.Iic e` and $I_a^e$. -/
lemma disjoint_Iic_incompCompSet_swap {e a : L} (hea : e ≤ a) :
    Disjoint (Set.Iic e) (incompCompSet a e) :=
  Set.disjoint_left.mpr fun _ hxe hxIae ↦ hxIae.1.not_le (hxe.trans hea)

/-- Disjointness of `Set.Iic e` and $I_{e,a}$. -/
lemma disjoint_Iic_incompPairSet (e a : L) : Disjoint (Set.Iic e) (incompPairSet e a) :=
  Set.disjoint_left.mpr fun _ hxe hxIea ↦ hxIea.1.not_le hxe

/-- Disjointness of $I_e^a$ and `Set.Ioc e a`. -/
lemma disjoint_incompCompSet_Ioc (e a : L) : Disjoint (incompCompSet e a) (Set.Ioc e a) :=
  Set.disjoint_left.mpr fun _ hxI hxIoc ↦ hxI.1.not_ge hxIoc.1.le

/-- Disjointness of $I_e^a$ and $I_a^e$. -/
lemma disjoint_incompCompSet_swap {e a : L} (hea : e ≤ a) :
    Disjoint (incompCompSet e a) (incompCompSet a e) :=
  Set.disjoint_left.mpr fun _ hxIea hxIae ↦ hxIae.1.not_le (lt_of_mem_incompCompSet hea hxIea).le

/-- Disjointness of $I_e^a$ and $I_{e,a}$. -/
lemma disjoint_incompCompSet_incompPairSet_left (e a : L) :
    Disjoint (incompCompSet e a) (incompPairSet e a) :=
  Set.disjoint_left.mpr fun _ hxIea hxIpair ↦ hxIea.2 hxIpair.2

/-- Disjointness of $I_e^a$ and `Set.Ioi a`. -/
lemma disjoint_incompCompSet_Ioi_of_le {e a : L} (hea : e ≤ a) :
    Disjoint (incompCompSet e a) (Set.Ioi a) :=
  Set.disjoint_left.mpr fun _ hxIea hxIoi ↦
    not_lt_of_gt hxIoi (lt_of_mem_incompCompSet hea hxIea)

/-- Disjointness of `Set.Ioc e a` and $I_a^e$. -/
lemma disjoint_Ioc_incompCompSet (e a : L) : Disjoint (Set.Ioc e a) (incompCompSet a e) :=
  Set.disjoint_left.mpr fun _ hxIoc hxIae ↦ hxIae.1.not_le hxIoc.2

/-- Disjointness of `Set.Ioc e a` and $I_{e,a}$. -/
lemma disjoint_Ioc_incompPairSet (e a : L) : Disjoint (Set.Ioc e a) (incompPairSet e a) :=
  Set.disjoint_left.mpr fun _ hxIoc hxIea ↦ hxIea.1.not_ge hxIoc.1.le

/-- Disjointness of $I_a^e$ and $I_{e,a}$. -/
lemma disjoint_incompCompSet_incompPairSet (e a : L) :
    Disjoint (incompCompSet a e) (incompPairSet e a) :=
  Set.disjoint_left.mpr fun _ hxIae hxIea ↦ hxIae.2 hxIea.1

/-- Disjointness of $I_a^e$ and `Set.Ioi a`. -/
lemma disjoint_incompCompSet_Ioi (a e : L) : Disjoint (incompCompSet a e) (Set.Ioi a) :=
  Set.disjoint_left.mpr fun _ hxIae hxIoi ↦ hxIae.1.not_ge hxIoi.le

/-- Disjointness of $I_{e,a}$ and `Set.Ioi a`. -/
lemma disjoint_incompPairSet_Ioi (e a : L) : Disjoint (incompPairSet e a) (Set.Ioi a) :=
  Set.disjoint_left.mpr fun _ hxIea hxIoi ↦ hxIea.2.not_ge hxIoi.le

/-- Dual decomposition of `Set.Ici b` for `b ≤ e`:
`Set.Ici b = Set.Ici e ∪ incompCompSet e b ∪ Set.Ico b e`. -/
lemma Ici_eq_union_three {b e : L} (hbe : b ≤ e) :
    Set.Ici b = Set.Ici e ∪ incompCompSet e b ∪ Set.Ico b e := by
  ext x
  have h := Set.ext_iff.mp
    (Iic_eq_union_three (L := Lᵒᵈ) (OrderDual.toDual_le_toDual.mpr hbe)) (OrderDual.toDual x)
  simpa only [Set.mem_Iic, Set.mem_Ici, Set.mem_union, toDual_mem_incompCompSet_iff,
    Set.mem_Ioc, Set.mem_Ico, OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual,
    and_comm] using h

/-- Dual decomposition of `(Set.Ici b)ᶜ`:
`(Set.Ici b)ᶜ = incompCompSet b e ∪ incompPairSet e b ∪ Set.Iio b`. -/
lemma compl_Ici_eq_union_three (b e : L) :
    (Set.Ici b)ᶜ = incompCompSet b e ∪ incompPairSet e b ∪ Set.Iio b := by
  ext x
  have h := Set.ext_iff.mp
    (compl_Iic_eq_union_three (L := Lᵒᵈ) (OrderDual.toDual e) (OrderDual.toDual b))
    (OrderDual.toDual x)
  simpa only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_union,
    toDual_mem_incompCompSet_iff, toDual_mem_incompPairSet_iff, Set.mem_Ioi, Set.mem_Iio,
    OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual] using h

/-- Dual six-way partition of a poset `L` relative to `b ≤ e`: every element lies in one of
`Set.Ici e`, $I_e^b$, `Set.Ico b e`, $I_b^e$, $I_{e,b}$, or `Set.Iio b`. -/
lemma six_way_cases_dual_of_le {b e : L} (hbe : b ≤ e) (x : L) :
    x ∈ Set.Ici e ∨ x ∈ incompCompSet e b ∨ x ∈ Set.Ico b e ∨
      x ∈ incompCompSet b e ∨ x ∈ incompPairSet e b ∨ x ∈ Set.Iio b := by
  have h := six_way_cases_of_le (L := Lᵒᵈ) (OrderDual.toDual_le_toDual.mpr hbe)
    (OrderDual.toDual x)
  simpa only [Set.mem_Iic, Set.mem_Ici, toDual_mem_incompCompSet_iff,
    toDual_mem_incompPairSet_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioi, Set.mem_Iio,
    OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual, and_comm] using h

/-- Disjointness of `Set.Ici e` and $I_e^b$. -/
lemma disjoint_Ici_incompCompSet (e b : L) : Disjoint (Set.Ici e) (incompCompSet e b) :=
  Set.disjoint_left.mpr fun _ hex hxI ↦ hxI.1.not_ge hex

/-- Disjointness of `Set.Ici e` and $I_b^e$. -/
lemma disjoint_Ici_incompCompSet_swap {b e : L} (hbe : b ≤ e) :
    Disjoint (Set.Ici e) (incompCompSet b e) :=
  Set.disjoint_left.mpr fun _ hex hxIbe ↦ hxIbe.1.not_ge (hbe.trans hex)

/-- Disjointness of `Set.Ici e` and $I_{e,b}$. -/
lemma disjoint_Ici_incompPairSet (e b : L) : Disjoint (Set.Ici e) (incompPairSet e b) :=
  Set.disjoint_left.mpr fun _ hex hxIeb ↦ hxIeb.1.not_ge hex

/-- Disjointness of $I_e^b$ and `Set.Ico b e`. -/
lemma disjoint_incompCompSet_Ico (b e : L) : Disjoint (incompCompSet e b) (Set.Ico b e) :=
  Set.disjoint_left.mpr fun _ hxI hxIco ↦ hxI.1.not_le hxIco.2.le

/-- Disjointness of $I_e^b$ and $I_b^e$. -/
lemma disjoint_incompCompSet_swap_of_le {b e : L} (hbe : b ≤ e) :
    Disjoint (incompCompSet e b) (incompCompSet b e) :=
  Set.disjoint_left.mpr fun _ hxIeb hxIbe ↦
    hxIbe.1.not_ge (lt_of_mem_incompCompSet_of_le hbe hxIeb).le

/-- Disjointness of $I_e^b$ and $I_{e,b}$. -/
lemma disjoint_incompCompSet_incompPairSet_dual_left (e b : L) :
    Disjoint (incompCompSet e b) (incompPairSet e b) :=
  Set.disjoint_left.mpr fun _ hxIeb hxIpair ↦ hxIeb.2 hxIpair.2

/-- Disjointness of $I_e^b$ and `Set.Iio b`. -/
lemma disjoint_incompCompSet_Iio_of_le {b e : L} (hbe : b ≤ e) :
    Disjoint (incompCompSet e b) (Set.Iio b) :=
  Set.disjoint_left.mpr fun _ hxIeb hxIio ↦
    not_lt_of_gt hxIio (lt_of_mem_incompCompSet_of_le hbe hxIeb)

/-- Disjointness of `Set.Ico b e` and $I_b^e$. -/
lemma disjoint_Ico_incompCompSet (b e : L) : Disjoint (Set.Ico b e) (incompCompSet b e) :=
  Set.disjoint_left.mpr fun _ hxIco hxIbe ↦ hxIbe.1.not_ge hxIco.1

/-- Disjointness of `Set.Ico b e` and $I_{e,b}$. -/
lemma disjoint_Ico_incompPairSet (b e : L) : Disjoint (Set.Ico b e) (incompPairSet e b) :=
  Set.disjoint_left.mpr fun _ hxIco hxIeb ↦ hxIeb.1.not_le hxIco.2.le

/-- Disjointness of $I_b^e$ and $I_{e,b}$. -/
lemma disjoint_incompCompSet_incompPairSet_dual (b e : L) :
    Disjoint (incompCompSet b e) (incompPairSet e b) :=
  Set.disjoint_left.mpr fun _ hxIbe hxIeb ↦ hxIbe.2 hxIeb.1

/-- Disjointness of $I_b^e$ and `Set.Iio b`. -/
lemma disjoint_incompCompSet_Iio (b e : L) : Disjoint (incompCompSet b e) (Set.Iio b) :=
  Set.disjoint_left.mpr fun _ hxIbe hxIio ↦ hxIbe.1.not_le hxIio.le

/-- Disjointness of $I_{e,b}$ and `Set.Iio b`. -/
lemma disjoint_incompPairSet_Iio (e b : L) : Disjoint (incompPairSet e b) (Set.Iio b) :=
  Set.disjoint_left.mpr fun _ hxIeb hxIio ↦ hxIeb.2.not_le hxIio.le

end IncompPartialOrder

section IncompBot

variable {L : Type*} [PartialOrder L] [OrderBot L]

lemma not_incomp_bot_right (x : L) : ¬ Incomp x (⊥ : L) := fun h ↦ h.not_ge bot_le

lemma not_incomp_bot_left (x : L) : ¬ Incomp (⊥ : L) x := fun h ↦ h.not_le bot_le

/-- Every element is comparable with `⊥`: $I_\bot = \emptyset$. -/
@[simp, grind =] lemma incompSet_bot : incompSet (⊥ : L) = ∅ := by
  ext x; simp [not_incomp_bot_right x]

/-- Since $I_\bot = \emptyset$, $I_\bot^b = \emptyset$. -/
@[simp, grind =] lemma incompCompSet_bot_left (b : L) : incompCompSet (⊥ : L) b = ∅ := by
  ext x; simp [mem_incompCompSet_iff, not_incomp_bot_right x]

/-- Since $I_\bot = \emptyset$, $I_{\bot,b} = \emptyset$. -/
@[simp, grind =] lemma incompPairSet_bot_left (b : L) : incompPairSet (⊥ : L) b = ∅ := by
  ext x; simp [mem_incompPairSet_iff, not_incomp_bot_right x]

@[simp, grind =] lemma incompPairSet_bot_right (a : L) : incompPairSet a (⊥ : L) = ∅ := by
  ext x; simp [mem_incompPairSet_iff, not_incomp_bot_right x]

/-- Every element is comparable with `⊥`, so $I_a^\bot = I_a$. -/
@[simp, grind =]
lemma incompCompSet_bot_right_eq (a : L) : incompCompSet a (⊥ : L) = incompSet a := by
  ext x; simp [mem_incompCompSet_iff, not_incomp_bot_right x]

end IncompBot

section IncompTop

variable {L : Type*} [PartialOrder L] [OrderTop L]

lemma not_incomp_top_right (x : L) : ¬ Incomp x (⊤ : L) := fun h ↦ h.not_le le_top

lemma not_incomp_top_left (x : L) : ¬ Incomp (⊤ : L) x := fun h ↦ h.not_ge le_top

/-- Every element is comparable with `⊤`: $I_\top = \emptyset$. -/
@[simp, grind =] lemma incompSet_top : incompSet (⊤ : L) = ∅ := by
  ext x; simp [not_incomp_top_right x]

/-- Since $I_\top = \emptyset$, $I_\top^b = \emptyset$. -/
@[simp, grind =] lemma incompCompSet_top_left (b : L) : incompCompSet (⊤ : L) b = ∅ := by
  ext x; simp [mem_incompCompSet_iff, not_incomp_top_right x]

/-- Since $I_\top = \emptyset$, $I_{\top,b} = \emptyset$. -/
@[simp, grind =] lemma incompPairSet_top_left (b : L) : incompPairSet (⊤ : L) b = ∅ := by
  ext x; simp [mem_incompPairSet_iff, not_incomp_top_right x]

@[simp, grind =] lemma incompPairSet_top_right (a : L) : incompPairSet a (⊤ : L) = ∅ := by
  ext x; simp [mem_incompPairSet_iff, not_incomp_top_right x]

/-- Every element is comparable with `⊤`, so $I_a^\top = I_a$. -/
@[simp, grind =]
lemma incompCompSet_top_right_eq (a : L) : incompCompSet a (⊤ : L) = incompSet a := by
  ext x; simp [mem_incompCompSet_iff, not_incomp_top_right x]

end IncompTop

/-! ### 2. Uninorms, Triangular Norms, and Triangular Conorms on Bounded Lattices -/

section IdempotentPredicates

variable {L : Type*}

/-- An element `x : L` is an **idempotent element** of `U : L → L → L` if `U x x = x`. -/
@[expose] def IsIdempotentElem (U : L → L → L) (x : L) : Prop := U x x = x

@[simp, grind =] lemma isIdempotentElem_iff {U : L → L → L} {x : L} :
    IsIdempotentElem U x ↔ U x x = x := Iff.rfl

/-- A binary operation `U : L → L → L` is **idempotent** if `U x x = x` for every `x : L`. -/
@[expose] def IsIdempotent (U : L → L → L) : Prop := ∀ x, U x x = x

@[grind =] lemma isIdempotent_iff {U : L → L → L} : IsIdempotent U ↔ ∀ x, U x x = x :=
  Iff.rfl

end IdempotentPredicates

section LatticeUninormPredicates

variable {L : Type*} [Lattice L]

/-- A binary operation `U : L → L → L` on a lattice `L` is a **uninorm** with neutral element
`e : L` if it is associative, commutative, monotone (increasing) in both variables, and satisfies
`U e x = x` for all `x : L`. -/
@[expose] def IsUninorm (e : L) (U : L → L → L) : Prop :=
  (∀ x y z, U (U x y) z = U x (U y z)) ∧ (∀ x y, U x y = U y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧ (∀ x, U e x = x)

@[grind =] lemma isUninorm_iff {e : L} {U : L → L → L} :
    IsUninorm e U ↔ (∀ x y z, U (U x y) z = U x (U y z)) ∧ (∀ x y, U x y = U y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧ (∀ x, U e x = x) := Iff.rfl

/-- Constructor for `IsUninorm` from associativity, commutativity, monotonicity in the first
variable alone, and left neutrality of `e`: joint monotonicity follows automatically by
commutativity. -/
lemma isUninorm_of_comm_mono_left {e : L} {U : L → L → L}
    (hassoc : ∀ x y z, U (U x y) z = U x (U y z)) (hcomm : ∀ x y, U x y = U y x)
    (hmono_left : ∀ ⦃x₁ x₂⦄ (z : L), x₁ ≤ x₂ → U x₁ z ≤ U x₂ z)
    (hneutral : ∀ x, U e x = x) : IsUninorm e U := by
  refine ⟨hassoc, hcomm, fun {x₁ x₂ y₁ y₂} hx hy ↦ ?_, hneutral⟩
  exact (hmono_left y₁ hx).trans <| (hcomm x₂ y₁).le.trans <|
    (hmono_left x₂ hy).trans (hcomm y₂ x₂).le

/-- Membership in the class $\mathcal{U}_{\min}^*$ with respect to `e`:
`U x y = y` for all `x > e` and `y < e` (i.e., $(x, y) \in (e, \top] \times [\bot, e)$). -/
@[expose] def InUMinStar (e : L) (U : L → L → L) : Prop := ∀ x y, e < x → y < e → U x y = y

@[grind =] lemma inUMinStar_iff {e : L} {U : L → L → L} :
    InUMinStar e U ↔ ∀ x y, e < x → y < e → U x y = y := Iff.rfl

/-- Membership in the class $\mathcal{U}_{\max}^*$ with respect to `e`:
`U x y = y` for all `x < e` and `y > e` (i.e., $(x, y) \in [\bot, e) \times (e, \top]$). -/
@[expose] def InUMaxStar (e : L) (U : L → L → L) : Prop := ∀ x y, x < e → e < y → U x y = y

@[grind =] lemma inUMaxStar_iff {e : L} {U : L → L → L} :
    InUMaxStar e U ↔ ∀ x y, x < e → e < y → U x y = y := Iff.rfl

/-- Membership in the class $\mathcal{U}_\bot^*$ with respect to `e`:
$U(x, y) \in [\bot, e]$ if and only if $(x, y) \in [\bot, e]^2$. -/
@[expose] def InUBotStar (e : L) (U : L → L → L) : Prop := ∀ x y, U x y ≤ e ↔ x ≤ e ∧ y ≤ e

@[grind =] lemma inUBotStar_iff {e : L} {U : L → L → L} :
    InUBotStar e U ↔ ∀ x y, U x y ≤ e ↔ x ≤ e ∧ y ≤ e := Iff.rfl

/-- Membership in the class $\mathcal{U}_\top^*$ with respect to `e`:
$U(x, y) \in [e, \top]$ if and only if $(x, y) \in [e, \top]^2$. -/
@[expose] def InUTopStar (e : L) (U : L → L → L) : Prop := ∀ x y, e ≤ U x y ↔ e ≤ x ∧ e ≤ y

@[grind =] lemma inUTopStar_iff {e : L} {U : L → L → L} :
    InUTopStar e U ↔ ∀ x y, e ≤ U x y ↔ e ≤ x ∧ e ≤ y := Iff.rfl

namespace IsUninorm

/-- Associativity extracted from `IsUninorm e U`. -/
lemma assoc {e : L} {U : L → L → L} (hU : IsUninorm e U) (x y z : L) :
    U (U x y) z = U x (U y z) := hU.1 x y z

/-- Commutativity extracted from `IsUninorm e U`. -/
lemma comm {e : L} {U : L → L → L} (hU : IsUninorm e U) (x y : L) : U x y = U y x := hU.2.1 x y

/-- Joint monotonicity extracted from `IsUninorm e U`. -/
lemma mono {e : L} {U : L → L → L} (hU : IsUninorm e U) {x₁ x₂ y₁ y₂ : L}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : U x₁ y₁ ≤ U x₂ y₂ := hU.2.2.1 hx hy

/-- Monotonicity in the first argument for `IsUninorm e U`. -/
lemma mono_left {e : L} {U : L → L → L} (hU : IsUninorm e U) (y : L) : Monotone (fun x ↦ U x y) :=
  fun _ _ hx ↦ hU.mono hx le_rfl

/-- Monotonicity in the second argument for `IsUninorm e U`. -/
lemma mono_right {e : L} {U : L → L → L} (hU : IsUninorm e U) (x : L) : Monotone (fun y ↦ U x y) :=
  fun _ _ hy ↦ hU.mono le_rfl hy

/-- Left neutrality extracted from `IsUninorm e U`: `U e x = x`. -/
lemma neutral_left {e : L} {U : L → L → L} (hU : IsUninorm e U) (x : L) : U e x = x := hU.2.2.2 x

/-- Right neutrality for `IsUninorm e U`: `U x e = x`. -/
lemma neutral_right {e : L} {U : L → L → L} (hU : IsUninorm e U) (x : L) : U x e = x := by
  rw [hU.comm, hU.neutral_left]

/-- Uniqueness of the neutral element of a uninorm operation. -/
lemma neutral_unique {e₁ e₂ : L} {U : L → L → L} (h₁ : IsUninorm e₁ U) (h₂ : IsUninorm e₂ U) :
    e₁ = e₂ := (h₂.neutral_right e₁).symm.trans (h₁.neutral_left e₂)

/-- The neutral element `e` is idempotent under `U`. -/
lemma isIdempotentElem_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) :
    IsIdempotentElem U e := hU.neutral_left e

/-- When `y ≤ e`, `U x y ≤ x`. -/
lemma le_left_of_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L} (hy : y ≤ e) :
    U x y ≤ x := (hU.mono le_rfl hy).trans_eq (hU.neutral_right x)

/-- When `x ≤ e`, `U x y ≤ y`. -/
lemma le_right_of_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L} (hx : x ≤ e) :
    U x y ≤ y := (hU.mono hx le_rfl).trans_eq (hU.neutral_left y)

/-- On `Set.Iic e`, `U` is bounded above by meet: if `x ≤ e` and `y ≤ e`, then `U x y ≤ x ⊓ y`. -/
lemma le_inf_of_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L}
    (hx : x ≤ e) (hy : y ≤ e) : U x y ≤ x ⊓ y :=
  le_inf (hU.le_left_of_le_neutral hy) (hU.le_right_of_le_neutral hx)

/-- When `e ≤ y`, `x ≤ U x y`. -/
lemma left_le_of_neutral_le {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L} (hy : e ≤ y) :
    x ≤ U x y := (hU.neutral_right x).symm.trans_le (hU.mono le_rfl hy)

/-- When `e ≤ x`, `y ≤ U x y`. -/
lemma right_le_of_neutral_le {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L} (hx : e ≤ x) :
    y ≤ U x y := (hU.neutral_left y).symm.trans_le (hU.mono hx le_rfl)

/-- On `Set.Ici e`, `U` dominates join: if `e ≤ x` and `e ≤ y`, then `x ⊔ y ≤ U x y`. -/
lemma sup_le_of_neutral_le {e : L} {U : L → L → L} (hU : IsUninorm e U) {x y : L}
    (hx : e ≤ x) (hy : e ≤ y) : x ⊔ y ≤ U x y :=
  sup_le (hU.left_le_of_neutral_le hy) (hU.right_le_of_neutral_le hx)

/-- Restricting a uninorm `U` with neutral element `e` to the principal ideal `Set.Iic e` ($[0, e]$)
produces a binary operation on `Set.Iic e`. -/
@[expose] def restrictIic {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Iic e) : Set.Iic e :=
  ⟨U x y, (hU.le_left_of_le_neutral y.2).trans x.2⟩

@[simp, grind =] lemma coe_restrictIic {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Iic e) : (hU.restrictIic x y : L) = U x y := rfl

/-- Restricting a uninorm `U` with neutral element `e` to the principal filter `Set.Ici e`
($[e, 1]$) produces a binary operation on `Set.Ici e`. -/
@[expose] def restrictIci {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Ici e) : Set.Ici e :=
  ⟨U x y, x.2.trans (hU.left_le_of_neutral_le y.2)⟩

@[simp, grind =] lemma coe_restrictIci {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Ici e) : (hU.restrictIci x y : L) = U x y := rfl

end IsUninorm

end LatticeUninormPredicates

/-- Bundled structure of a **uninorm** on a bounded lattice `L`, carrying its underlying binary
operation and neutral element. -/
structure Uninorm (L : Type*) [Lattice L] [BoundedOrder L] where
  /-- The underlying curried binary operation `L → L → L`. -/
  toFun : L → L → L
  /-- The neutral element of the uninorm. -/
  neutral : L
  /-- Associativity: `U (U x y) z = U x (U y z)`. -/
  assoc' : ∀ x y z, toFun (toFun x y) z = toFun x (toFun y z)
  /-- Commutativity: `U x y = U y x`. -/
  comm' : ∀ x y, toFun x y = toFun y x
  /-- Joint monotonicity in both arguments. -/
  mono' : ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → toFun x₁ y₁ ≤ toFun x₂ y₂
  /-- Left neutrality: `U neutral x = x` for all `x : L`. -/
  neutral_left' : ∀ x, toFun neutral x = x

section BoundedLatticeUninorms

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A **triangular norm** (t-norm) on a bounded lattice `L` is a uninorm with neutral element
`⊤ : L`. -/
@[expose] def IsTNorm (T : L → L → L) : Prop := IsUninorm (⊤ : L) T

@[grind =] lemma isTNorm_iff {T : L → L → L} :
    IsTNorm T ↔ (∀ x y z, T (T x y) z = T x (T y z)) ∧ (∀ x y, T x y = T y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧ (∀ x, T ⊤ x = x) :=
  isUninorm_iff

/-- A **triangular conorm** (t-conorm) on a bounded lattice `L` is a uninorm with neutral element
`⊥ : L`. -/
@[expose] def IsTConorm (S : L → L → L) : Prop := IsUninorm (⊥ : L) S

@[grind =] lemma isTConorm_iff {S : L → L → L} :
    IsTConorm S ↔ (∀ x y z, S (S x y) z = S x (S y z)) ∧ (∀ x y, S x y = S y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧ (∀ x, S ⊥ x = x) :=
  isUninorm_iff

/-- A binary operation `U : L → L → L` on a bounded lattice is **conjunctive** if `U ⊥ ⊤ = ⊥`. -/
@[expose] def IsConjunctive (U : L → L → L) : Prop := U ⊥ ⊤ = ⊥

@[simp, grind =] lemma isConjunctive_iff {U : L → L → L} : IsConjunctive U ↔ U ⊥ ⊤ = ⊥ := Iff.rfl

/-- A binary operation `U : L → L → L` on a bounded lattice is **disjunctive** if `U ⊥ ⊤ = ⊤`. -/
@[expose] def IsDisjunctive (U : L → L → L) : Prop := U ⊥ ⊤ = ⊤

@[simp, grind =] lemma isDisjunctive_iff {U : L → L → L} : IsDisjunctive U ↔ U ⊥ ⊤ = ⊤ := Iff.rfl

namespace Uninorm

/-- Underlying binary function coercion of a bundled `PaperLib.Lattice.Uninorm`. -/
@[expose, coe] def coeFn (U : Uninorm L) : L → L → L := U.toFun

/-- Coercion of a bundled `PaperLib.Lattice.Uninorm` to `L → L → L`. -/
instance instCoeFun : CoeFun (Uninorm L) (fun _ ↦ L → L → L) where coe := coeFn

@[simp, grind =] lemma toFun_eq_coe (U : Uninorm L) : U.toFun = ⇑U := rfl

/-- The neutral element of a uninorm is uniquely determined by its underlying binary operation. -/
lemma neutral_unique {U₁ U₂ : Uninorm L} (h : U₁.toFun = U₂.toFun) : U₁.neutral = U₂.neutral := by
  calc U₁.neutral = U₂.toFun U₂.neutral U₁.neutral := (U₂.neutral_left' U₁.neutral).symm
    _ = U₁.toFun U₁.neutral U₂.neutral := by rw [← h, U₁.comm']
    _ = U₂.neutral := U₁.neutral_left' U₂.neutral

/-- Two bundled uninorms on `L` are equal if and only if they agree pointwise on all pairs. -/
@[ext] lemma ext {U₁ U₂ : Uninorm L} (h : ∀ x y, U₁ x y = U₂ x y) : U₁ = U₂ := by
  have hfun : U₁.toFun = U₂.toFun := funext fun x ↦ funext (h x)
  have hneut : U₁.neutral = U₂.neutral := neutral_unique hfun
  cases U₁; cases U₂; cases hfun; cases hneut; rfl

/-- Every bundled `Uninorm` satisfies `IsUninorm` with respect to its `neutral` element. -/
lemma isUninorm (U : Uninorm L) : IsUninorm U.neutral U :=
  ⟨U.assoc', U.comm', U.mono', U.neutral_left'⟩

/-- Construct a bundled `Uninorm` from `e : L` and `U : L → L → L` satisfying `IsUninorm e U`. -/
@[expose] def ofIsUninorm (e : L) (U : L → L → L) (hU : IsUninorm e U) : Uninorm L :=
  ⟨U, e, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2⟩

@[simp, grind =] lemma ofIsUninorm_apply (e : L) (U : L → L → L) (hU : IsUninorm e U) (x y : L) :
    ofIsUninorm e U hU x y = U x y := rfl

@[simp, grind =] lemma ofIsUninorm_neutral (e : L) (U : L → L → L) (hU : IsUninorm e U) :
    (ofIsUninorm e U hU).neutral = e := rfl

/-- Associativity of a bundled uninorm: `U (U x y) z = U x (U y z)`. -/
lemma assoc (U : Uninorm L) (x y z : L) : U (U x y) z = U x (U y z) := U.assoc' x y z

/-- Commutativity of a bundled uninorm: `U x y = U y x`. -/
lemma comm (U : Uninorm L) (x y : L) : U x y = U y x := U.comm' x y

/-- Joint monotonicity of a bundled uninorm in both arguments. -/
lemma mono (U : Uninorm L) {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    U x₁ y₁ ≤ U x₂ y₂ := U.mono' hx hy

/-- A bundled uninorm is monotone in its first argument. -/
lemma mono_left (U : Uninorm L) (y : L) : Monotone (fun x ↦ U x y) := fun _ _ hx ↦ U.mono hx le_rfl

/-- A bundled uninorm is monotone in its second argument. -/
lemma mono_right (U : Uninorm L) (x : L) : Monotone (fun y ↦ U x y) := fun _ _ hy ↦ U.mono le_rfl hy

/-- Left neutrality of `U.neutral`: `U U.neutral x = x`. -/
@[simp, grind =] lemma neutral_left (U : Uninorm L) (x : L) : U U.neutral x = x := U.neutral_left' x

/-- Right neutrality of `U.neutral`: `U x U.neutral = x`. -/
@[simp, grind =] lemma neutral_right (U : Uninorm L) (x : L) : U x U.neutral = x := by
  rw [U.comm, U.neutral_left]

end Uninorm

/-! ### 3. Structural Lemmas, Subinterval Restrictions, and Boundary Classes -/

namespace IsUninorm

/-- For any uninorm `U` on a bounded lattice, `⊥` is idempotent: `U ⊥ ⊥ = ⊥`. -/
lemma bot_bot {e : L} {U : L → L → L} (hU : IsUninorm e U) : U ⊥ ⊥ = ⊥ :=
  le_bot_iff.mp (hU.le_left_of_le_neutral bot_le)

/-- For any uninorm `U` on a bounded lattice, `⊤` is idempotent: `U ⊤ ⊤ = ⊤`. -/
lemma top_top {e : L} {U : L → L → L} (hU : IsUninorm e U) : U ⊤ ⊤ = ⊤ :=
  top_le_iff.mp (hU.left_le_of_neutral_le le_top)

/-- For `x ≤ e`, `⊥` absorbs `x`: `U ⊥ x = ⊥` and `U x ⊥ = ⊥`. -/
lemma bot_left_of_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {x : L} (hx : x ≤ e) :
    U ⊥ x = ⊥ := le_bot_iff.mp (hU.le_left_of_le_neutral hx)

lemma bot_right_of_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {x : L} (hx : x ≤ e) :
    U x ⊥ = ⊥ := by rw [hU.comm, hU.bot_left_of_le_neutral hx]

/-- For `e ≤ x`, `⊤` absorbs `x`: `U ⊤ x = ⊤` and `U x ⊤ = ⊤`. -/
lemma top_left_of_neutral_le {e : L} {U : L → L → L} (hU : IsUninorm e U) {x : L} (hx : e ≤ x) :
    U ⊤ x = ⊤ := top_le_iff.mp (hU.left_le_of_neutral_le hx)

lemma top_right_of_neutral_le {e : L} {U : L → L → L} (hU : IsUninorm e U) {x : L} (hx : e ≤ x) :
    U x ⊤ = ⊤ := by rw [hU.comm, hU.top_left_of_neutral_le hx]

/-- If `U ⊥ y ≤ e`, then `U ⊥ y = ⊥` (since `U ⊥ (U ⊥ y) = U (U ⊥ ⊥) y = U ⊥ y ≤ ⊥`). -/
lemma eq_bot_of_bot_le_neutral {e : L} {U : L → L → L} (hU : IsUninorm e U) {y : L}
    (h : U ⊥ y ≤ e) : U ⊥ y = ⊥ :=
  (congrArg (U · y) hU.bot_bot.symm).trans ((hU.assoc ⊥ ⊥ y).trans (hU.bot_left_of_le_neutral h))

/-- If `e ≤ U ⊤ y`, then `U ⊤ y = ⊤` (since `U ⊤ (U ⊤ y) = U (U ⊤ ⊤) y = U ⊤ y ≥ ⊤`). -/
lemma eq_top_of_neutral_le_top {e : L} {U : L → L → L} (hU : IsUninorm e U) {y : L}
    (h : e ≤ U ⊤ y) : U ⊤ y = ⊤ :=
  (congrArg (U · y) hU.top_top.symm).trans ((hU.assoc ⊤ ⊤ y).trans (hU.top_left_of_neutral_le h))

/-- The restriction $T_e = U|_{[0, e]^2}$ of a uninorm `U` with neutral element `e` is a t-norm on
`Set.Iic e`. -/
lemma isTNorm_restrictIic {e : L} {U : L → L → L} (hU : IsUninorm e U) : IsTNorm hU.restrictIic :=
  ⟨fun x y z ↦ Subtype.ext (hU.assoc x y z), fun x y ↦ Subtype.ext (hU.comm x y),
    fun {_ _ _ _} hx hy ↦ hU.mono hx hy, fun x ↦ Subtype.ext (hU.neutral_left x)⟩

/-- The restriction $S_e = U|_{[e, 1]^2}$ of a uninorm `U` with neutral element `e` is a t-conorm on
`Set.Ici e`. -/
lemma isTConorm_restrictIci {e : L} {U : L → L → L} (hU : IsUninorm e U) :
    IsTConorm hU.restrictIci :=
  ⟨fun x y z ↦ Subtype.ext (hU.assoc x y z), fun x y ↦ Subtype.ext (hU.comm x y),
    fun {_ _ _ _} hx hy ↦ hU.mono hx hy, fun x ↦ Subtype.ext (hU.neutral_left x)⟩

end IsUninorm

namespace Uninorm

@[simp, grind =] lemma bot_bot (U : Uninorm L) : U ⊥ ⊥ = ⊥ := U.isUninorm.bot_bot

@[simp, grind =] lemma top_top (U : Uninorm L) : U ⊤ ⊤ = ⊤ := U.isUninorm.top_top

lemma le_left_of_le_neutral (U : Uninorm L) {x y : L} (hy : y ≤ U.neutral) : U x y ≤ x :=
  U.isUninorm.le_left_of_le_neutral hy

lemma le_right_of_le_neutral (U : Uninorm L) {x y : L} (hx : x ≤ U.neutral) : U x y ≤ y :=
  U.isUninorm.le_right_of_le_neutral hx

lemma le_inf_of_le_neutral (U : Uninorm L) {x y : L} (hx : x ≤ U.neutral) (hy : y ≤ U.neutral) :
    U x y ≤ x ⊓ y := U.isUninorm.le_inf_of_le_neutral hx hy

lemma left_le_of_neutral_le (U : Uninorm L) {x y : L} (hy : U.neutral ≤ y) : x ≤ U x y :=
  U.isUninorm.left_le_of_neutral_le hy

lemma right_le_of_neutral_le (U : Uninorm L) {x y : L} (hx : U.neutral ≤ x) : y ≤ U x y :=
  U.isUninorm.right_le_of_neutral_le hx

lemma sup_le_of_neutral_le (U : Uninorm L) {x y : L} (hx : U.neutral ≤ x) (hy : U.neutral ≤ y) :
    x ⊔ y ≤ U x y := U.isUninorm.sup_le_of_neutral_le hx hy

lemma eq_bot_of_bot_le_neutral (U : Uninorm L) {y : L} (h : U ⊥ y ≤ U.neutral) : U ⊥ y = ⊥ :=
  U.isUninorm.eq_bot_of_bot_le_neutral h

lemma eq_top_of_neutral_le_top (U : Uninorm L) {y : L} (h : U.neutral ≤ U ⊤ y) : U ⊤ y = ⊤ :=
  U.isUninorm.eq_top_of_neutral_le_top h

/-- Restriction of a bundled uninorm `U` to `Set.Iic U.neutral` as a binary operation. -/
@[expose] def restrictIic (U : Uninorm L) :
    Set.Iic U.neutral → Set.Iic U.neutral → Set.Iic U.neutral :=
  U.isUninorm.restrictIic

@[simp, grind =] lemma coe_restrictIic (U : Uninorm L) (x y : Set.Iic U.neutral) :
    (U.restrictIic x y : L) = U x y := rfl

lemma isTNorm_restrictIic (U : Uninorm L) : IsTNorm U.restrictIic :=
  U.isUninorm.isTNorm_restrictIic

/-- Restriction of a bundled uninorm `U` to `Set.Ici U.neutral` as a binary operation. -/
@[expose] def restrictIci (U : Uninorm L) :
    Set.Ici U.neutral → Set.Ici U.neutral → Set.Ici U.neutral :=
  U.isUninorm.restrictIci

@[simp, grind =] lemma coe_restrictIci (U : Uninorm L) (x y : Set.Ici U.neutral) :
    (U.restrictIci x y : L) = U x y := rfl

lemma isTConorm_restrictIci (U : Uninorm L) : IsTConorm U.restrictIci :=
  U.isUninorm.isTConorm_restrictIci

end Uninorm

namespace IsTNorm

lemma le_left {T : L → L → L} (hT : IsTNorm T) (x y : L) : T x y ≤ x :=
  hT.le_left_of_le_neutral le_top

lemma le_right {T : L → L → L} (hT : IsTNorm T) (x y : L) : T x y ≤ y :=
  hT.le_right_of_le_neutral le_top

lemma le_inf {T : L → L → L} (hT : IsTNorm T) (x y : L) : T x y ≤ x ⊓ y :=
  hT.le_inf_of_le_neutral le_top le_top

lemma bot_left {T : L → L → L} (hT : IsTNorm T) (x : L) : T ⊥ x = ⊥ :=
  hT.bot_left_of_le_neutral le_top

lemma bot_right {T : L → L → L} (hT : IsTNorm T) (x : L) : T x ⊥ = ⊥ :=
  hT.bot_right_of_le_neutral le_top

/-- Every t-norm belongs to $\mathcal{U}_\top^*$ at its neutral element `⊤`: `T x y = ⊤` iff
`x = ⊤` and `y = ⊤`. -/
lemma inUTopStar {T : L → L → L} (hT : IsTNorm T) : InUTopStar (⊤ : L) T := fun x y ↦
  ⟨fun h ↦ ⟨h.trans (hT.le_left x y), h.trans (hT.le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ by rw [top_le_iff.mp hx, top_le_iff.mp hy, hT.top_top]⟩

/-- Every t-norm trivially belongs to $\mathcal{U}_\bot^*$ at its neutral element `⊤`, since
every element of `L` satisfies `z ≤ ⊤`. -/
lemma inUBotStar {T : L → L → L} (_hT : IsTNorm T) : InUBotStar (⊤ : L) T := fun _ _ ↦ by simp

/-- Every t-norm vacuously belongs to $\mathcal{U}_{\min}^*$ at its neutral element `⊤`, since
no element satisfies `⊤ < x`. -/
lemma inUMinStar {T : L → L → L} (_hT : IsTNorm T) : InUMinStar (⊤ : L) T := fun _ _ hx _ ↦
  absurd hx not_top_lt

/-- Every t-norm vacuously belongs to $\mathcal{U}_{\max}^*$ at its neutral element `⊤`, since
no element satisfies `⊤ < y`. -/
lemma inUMaxStar {T : L → L → L} (_hT : IsTNorm T) : InUMaxStar (⊤ : L) T := fun _ _ _ hy ↦
  absurd hy not_top_lt

end IsTNorm

namespace IsTConorm

lemma left_le {S : L → L → L} (hS : IsTConorm S) (x y : L) : x ≤ S x y :=
  hS.left_le_of_neutral_le bot_le

lemma right_le {S : L → L → L} (hS : IsTConorm S) (x y : L) : y ≤ S x y :=
  hS.right_le_of_neutral_le bot_le

lemma sup_le {S : L → L → L} (hS : IsTConorm S) (x y : L) : x ⊔ y ≤ S x y :=
  hS.sup_le_of_neutral_le bot_le bot_le

lemma top_left {S : L → L → L} (hS : IsTConorm S) (x : L) : S ⊤ x = ⊤ :=
  hS.top_left_of_neutral_le bot_le

lemma top_right {S : L → L → L} (hS : IsTConorm S) (x : L) : S x ⊤ = ⊤ :=
  hS.top_right_of_neutral_le bot_le

/-- Every t-conorm belongs to $\mathcal{U}_\bot^*$ at its neutral element `⊥`: `S x y = ⊥` iff
`x = ⊥` and `y = ⊥`. -/
lemma inUBotStar {S : L → L → L} (hS : IsTConorm S) : InUBotStar (⊥ : L) S := fun x y ↦
  ⟨fun h ↦ ⟨(hS.left_le x y).trans h, (hS.right_le x y).trans h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [le_bot_iff.mp hx, le_bot_iff.mp hy, hS.bot_bot]⟩

/-- Every t-conorm trivially belongs to $\mathcal{U}_\top^*$ at its neutral element `⊥`, since
every element of `L` satisfies `⊥ ≤ z`. -/
lemma inUTopStar {S : L → L → L} (_hS : IsTConorm S) : InUTopStar (⊥ : L) S := fun _ _ ↦ by simp

/-- Every t-conorm vacuously belongs to $\mathcal{U}_{\min}^*$ at its neutral element `⊥`, since
no element satisfies `y < ⊥`. -/
lemma inUMinStar {S : L → L → L} (_hS : IsTConorm S) : InUMinStar (⊥ : L) S := fun _ _ _ hy ↦
  absurd hy not_lt_bot

/-- Every t-conorm vacuously belongs to $\mathcal{U}_{\max}^*$ at its neutral element `⊥`, since
no element satisfies `x < ⊥`. -/
lemma inUMaxStar {S : L → L → L} (_hS : IsTConorm S) : InUMaxStar (⊥ : L) S := fun _ _ hx _ ↦
  absurd hx not_lt_bot

end IsTConorm

end BoundedLatticeUninorms

/-! ### 4. Order Duality and Order-Isomorphism Transport -/

section Duality

section TypeDuality

variable {L : Type*}

/-- The **order-dual binary operation** on `Lᵒᵈ` induced by `U : L → L → L`. -/
@[expose] def dualOp (U : L → L → L) : Lᵒᵈ → Lᵒᵈ → Lᵒᵈ :=
  fun x y ↦ OrderDual.toDual (U (OrderDual.ofDual x) (OrderDual.ofDual y))

@[grind =] lemma dualOp_apply (U : L → L → L) (x y : Lᵒᵈ) :
    dualOp U x y = OrderDual.toDual (U (OrderDual.ofDual x) (OrderDual.ofDual y)) := rfl

@[simp, grind =] lemma ofDual_dualOp (U : L → L → L) (x y : Lᵒᵈ) :
    OrderDual.ofDual (dualOp U x y) = U (OrderDual.ofDual x) (OrderDual.ofDual y) := rfl

/-- Applying `dualOp` twice recovers the original binary operation. -/
@[simp, grind =] lemma dualOp_dualOp (U : L → L → L) : dualOp (dualOp U) = U := rfl

/-- `dualOp U` is idempotent on `Lᵒᵈ` iff `U` is idempotent on `L`. -/
@[grind =] lemma isIdempotent_dualOp_iff {U : L → L → L} :
    IsIdempotent (dualOp U) ↔ IsIdempotent U :=
  ⟨fun h x ↦ OrderDual.toDual_inj.mp (h (OrderDual.toDual x)),
    fun h x ↦ OrderDual.toDual_inj.mpr (h (OrderDual.ofDual x))⟩

end TypeDuality

section LatticeDuality

variable {L : Type*} [Lattice L]

/-- Order-duality invariance of `IsUninorm`: `dualOp U` is a uninorm on `Lᵒᵈ` with neutral element
`toDual e` iff `U` is a uninorm on `L` with neutral element `e`. -/
@[grind =] lemma isUninorm_dualOp_iff {e : L} {U : L → L → L} :
    IsUninorm (OrderDual.toDual e) (dualOp U) ↔ IsUninorm e U := by
  refine ⟨fun ⟨ha, hc, hm, hn⟩ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun {x₁ x₂ y₁ y₂} hx hy ↦ ?_,
    fun x ↦ ?_⟩, fun ⟨ha, hc, hm, hn⟩ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_,
      fun {x₁ x₂ y₁ y₂} hx hy ↦ ?_, fun x ↦ ?_⟩⟩
  · exact OrderDual.toDual_inj.mp
      (ha (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z))
  · exact OrderDual.toDual_inj.mp (hc (OrderDual.toDual x) (OrderDual.toDual y))
  · exact hm (x₁ := OrderDual.toDual x₂) (x₂ := OrderDual.toDual x₁)
      (y₁ := OrderDual.toDual y₂) (y₂ := OrderDual.toDual y₁) hx hy
  · exact OrderDual.toDual_inj.mp (hn (OrderDual.toDual x))
  · exact OrderDual.toDual_inj.mpr
      (ha (OrderDual.ofDual x) (OrderDual.ofDual y) (OrderDual.ofDual z))
  · exact OrderDual.toDual_inj.mpr (hc (OrderDual.ofDual x) (OrderDual.ofDual y))
  · exact OrderDual.toDual_le_toDual.mpr
      (hm (OrderDual.ofDual_le_ofDual.mpr hx) (OrderDual.ofDual_le_ofDual.mpr hy))
  · exact OrderDual.toDual_inj.mpr (hn (OrderDual.ofDual x))

/-- Order duality swaps $\mathcal{U}_{\min}^*$ and $\mathcal{U}_{\max}^*$:
`InUMinStar (toDual e) (dualOp U) ↔ InUMaxStar e U`. -/
@[grind =] lemma inUMinStar_dualOp_iff {e : L} {U : L → L → L} :
    InUMinStar (OrderDual.toDual e) (dualOp U) ↔ InUMaxStar e U :=
  ⟨fun h x y hxe hey ↦ OrderDual.toDual_inj.mp (h (OrderDual.toDual x) (OrderDual.toDual y)
    (OrderDual.toDual_lt_toDual.mpr hxe) (OrderDual.toDual_lt_toDual.mpr hey)),
   fun h x y hex hye ↦ OrderDual.toDual_inj.mpr (h (OrderDual.ofDual x) (OrderDual.ofDual y)
    (OrderDual.ofDual_lt_ofDual.mpr hex) (OrderDual.ofDual_lt_ofDual.mpr hye))⟩

/-- Order duality swaps $\mathcal{U}_{\max}^*$ and $\mathcal{U}_{\min}^*$:
`InUMaxStar (toDual e) (dualOp U) ↔ InUMinStar e U`. -/
@[grind =] lemma inUMaxStar_dualOp_iff {e : L} {U : L → L → L} :
    InUMaxStar (OrderDual.toDual e) (dualOp U) ↔ InUMinStar e U :=
  ⟨fun h x y hex hye ↦ OrderDual.toDual_inj.mp (h (OrderDual.toDual x) (OrderDual.toDual y)
    (OrderDual.toDual_lt_toDual.mpr hex) (OrderDual.toDual_lt_toDual.mpr hye)),
   fun h x y hxe hey ↦ OrderDual.toDual_inj.mpr (h (OrderDual.ofDual x) (OrderDual.ofDual y)
    (OrderDual.ofDual_lt_ofDual.mpr hxe) (OrderDual.ofDual_lt_ofDual.mpr hey))⟩

/-- Order duality swaps $\mathcal{U}_\bot^*$ and $\mathcal{U}_\top^*$:
`InUBotStar (toDual e) (dualOp U) ↔ InUTopStar e U`. -/
@[grind =] lemma inUBotStar_dualOp_iff {e : L} {U : L → L → L} :
    InUBotStar (OrderDual.toDual e) (dualOp U) ↔ InUTopStar e U :=
  ⟨fun h x y ↦ h (OrderDual.toDual x) (OrderDual.toDual y),
    fun h x y ↦ h (OrderDual.ofDual x) (OrderDual.ofDual y)⟩

/-- Order duality swaps $\mathcal{U}_\top^*$ and $\mathcal{U}_\bot^*$:
`InUTopStar (toDual e) (dualOp U) ↔ InUBotStar e U`. -/
@[grind =] lemma inUTopStar_dualOp_iff {e : L} {U : L → L → L} :
    InUTopStar (OrderDual.toDual e) (dualOp U) ↔ InUBotStar e U :=
  ⟨fun h x y ↦ h (OrderDual.toDual x) (OrderDual.toDual y),
    fun h x y ↦ h (OrderDual.ofDual x) (OrderDual.ofDual y)⟩

end LatticeDuality

section BoundedLatticeDuality

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A binary operation `U` is a t-conorm on `L` iff `dualOp U` is a t-norm on `Lᵒᵈ`. -/
@[grind =] lemma isTNorm_dualOp_iff {U : L → L → L} : IsTNorm (dualOp U) ↔ IsTConorm U :=
  isUninorm_dualOp_iff (e := (⊥ : L))

/-- A binary operation `U` is a t-norm on `L` iff `dualOp U` is a t-conorm on `Lᵒᵈ`. -/
@[grind =] lemma isTConorm_dualOp_iff {U : L → L → L} : IsTConorm (dualOp U) ↔ IsTNorm U :=
  isUninorm_dualOp_iff (e := (⊤ : L))

/-- `(dualOp U) ⊥ ⊤ = ⊥` on `Lᵒᵈ` iff `U ⊤ ⊥ = ⊤` on `L`. -/
@[grind =] lemma isConjunctive_dualOp_iff {U : L → L → L} :
    IsConjunctive (dualOp U) ↔ U ⊤ ⊥ = ⊤ :=
  ⟨fun h ↦ OrderDual.toDual_inj.mp h, fun h ↦ OrderDual.toDual_inj.mpr h⟩

/-- `(dualOp U) ⊥ ⊤ = ⊤` on `Lᵒᵈ` iff `U ⊤ ⊥ = ⊥` on `L`. -/
@[grind =] lemma isDisjunctive_dualOp_iff {U : L → L → L} :
    IsDisjunctive (dualOp U) ↔ U ⊤ ⊥ = ⊥ :=
  ⟨fun h ↦ OrderDual.toDual_inj.mp h, fun h ↦ OrderDual.toDual_inj.mpr h⟩

/-- For any uninorm `U`, `dualOp U` is conjunctive iff `U` is disjunctive. -/
lemma IsUninorm.isConjunctive_dualOp_iff {e : L} {U : L → L → L} (hU : IsUninorm e U) :
    IsConjunctive (dualOp U) ↔ IsDisjunctive U := by
  rw [PaperLib.Lattice.isConjunctive_dualOp_iff, hU.comm ⊤ ⊥, isDisjunctive_iff]

/-- For any uninorm `U`, `dualOp U` is disjunctive iff `U` is conjunctive. -/
lemma IsUninorm.isDisjunctive_dualOp_iff {e : L} {U : L → L → L} (hU : IsUninorm e U) :
    IsDisjunctive (dualOp U) ↔ IsConjunctive U := by
  rw [PaperLib.Lattice.isDisjunctive_dualOp_iff, hU.comm ⊤ ⊥, isConjunctive_iff]

namespace Uninorm

/-- The order-dual bundled uninorm on `Lᵒᵈ` obtained from `U : Uninorm L`. -/
@[expose] def dual (U : Uninorm L) : Uninorm Lᵒᵈ :=
  ofIsUninorm (OrderDual.toDual U.neutral) (dualOp U) (isUninorm_dualOp_iff.mpr U.isUninorm)

@[simp, grind =] lemma dual_apply (U : Uninorm L) (x y : Lᵒᵈ) :
    U.dual x y = OrderDual.toDual (U (OrderDual.ofDual x) (OrderDual.ofDual y)) := rfl

@[simp, grind =] lemma dual_neutral (U : Uninorm L) :
    U.dual.neutral = OrderDual.toDual U.neutral := rfl

@[simp, grind =] lemma dual_dual (U : Uninorm L) : U.dual.dual = U := by ext; rfl

/-- Canonical involutive equivalence `Uninorm L ≃ Uninorm Lᵒᵈ` given by order duality. -/
@[expose] def dualEquiv : Uninorm L ≃ Uninorm Lᵒᵈ := ⟨dual, dual, dual_dual, dual_dual⟩

@[simp, grind =] lemma dualEquiv_apply (U : Uninorm L) : dualEquiv U = U.dual := rfl

@[simp, grind =] lemma dualEquiv_symm_apply (U : Uninorm Lᵒᵈ) : dualEquiv.symm U = U.dual := rfl

end Uninorm

end BoundedLatticeDuality

section IntervalOrderIso

variable {L : Type*} [Preorder L]

/-- Canonical order isomorphism `(Set.Iic a)ᵒᵈ ≃o Set.Ici (OrderDual.toDual a)` identifying the
order dual of a principal ideal $[0, a]$ in `L` with the principal filter $[a, 1]$ in `Lᵒᵈ`. -/
@[expose] def orderDualIicIsoIci (a : L) : (Set.Iic a)ᵒᵈ ≃o Set.Ici (OrderDual.toDual a) where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[grind =] lemma coe_orderDualIicIsoIci_apply (a : L) (x : (Set.Iic a)ᵒᵈ) :
    (orderDualIicIsoIci a x : Lᵒᵈ) = OrderDual.toDual (OrderDual.ofDual x).1 := rfl

@[grind =] lemma coe_ofDual_orderDualIicIsoIci_symm_apply (a : L)
    (y : Set.Ici (OrderDual.toDual a)) :
    ((OrderDual.ofDual ((orderDualIicIsoIci a).symm y) : Set.Iic a) : L) =
      OrderDual.ofDual y.1 := rfl

@[simp]
private lemma coe_orderDualIicIsoIci_apply_dsimp (a : L) (x : (Set.Iic a)ᵒᵈ) :
    ((@DFunLike.coe ((Set.Iic a)ᵒᵈ ≃o ↑(OrderDual.ofDual ⁻¹' Set.Iic a)) (Set.Iic a)ᵒᵈ
      (fun _ => ↑(OrderDual.ofDual ⁻¹' Set.Iic a))
      (instFunLikeOrderIso (Set.Iic a)ᵒᵈ ↑(Set.Ici (OrderDual.toDual a)))
      (orderDualIicIsoIci a) x) : Lᵒᵈ) = OrderDual.toDual (OrderDual.ofDual x).1 := rfl

@[simp]
private lemma coe_ofDual_orderDualIicIsoIci_symm_apply_dsimp (a : L)
    (y : Set.Ici (OrderDual.toDual a)) :
    ((OrderDual.ofDual
      (@DFunLike.coe (↑(OrderDual.ofDual ⁻¹' Set.Iic a) ≃o (Set.Iic a)ᵒᵈ)
        ↑(OrderDual.ofDual ⁻¹' Set.Iic a) (fun _ => (Set.Iic a)ᵒᵈ)
        (@instFunLikeOrderIso ↑(Set.Ici (OrderDual.toDual a)) (Set.Iic a)ᵒᵈ Subtype.instLE
          (OrderDual.instLE ↑(Set.Iic a)))
        (@OrderIso.symm (Set.Iic a)ᵒᵈ ↑(OrderDual.ofDual ⁻¹' Set.Iic a)
          (OrderDual.instLE ↑(Set.Iic a))
          (@Subtype.instLE Lᵒᵈ _ fun z => z ∈ Set.Ici (OrderDual.toDual a))
          (orderDualIicIsoIci a)) y) :
      Set.Iic a) : L) = OrderDual.ofDual y.1 := rfl

/-- Canonical order isomorphism `(Set.Ici b)ᵒᵈ ≃o Set.Iic (OrderDual.toDual b)` identifying the
order dual of a principal filter $[b, 1]$ in `L` with the principal ideal $[0, b]$ in `Lᵒᵈ`. -/
@[expose] def orderDualIciIsoIic (b : L) : (Set.Ici b)ᵒᵈ ≃o Set.Iic (OrderDual.toDual b) where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[grind =] lemma coe_orderDualIciIsoIic_apply (b : L) (x : (Set.Ici b)ᵒᵈ) :
    (orderDualIciIsoIic b x : Lᵒᵈ) = OrderDual.toDual (OrderDual.ofDual x).1 := rfl

@[grind =] lemma coe_ofDual_orderDualIciIsoIic_symm_apply (b : L)
    (y : Set.Iic (OrderDual.toDual b)) :
    ((OrderDual.ofDual ((orderDualIciIsoIic b).symm y) : Set.Ici b) : L) =
      OrderDual.ofDual y.1 := rfl

@[simp]
private lemma coe_orderDualIciIsoIic_apply_dsimp (b : L) (x : (Set.Ici b)ᵒᵈ) :
    ((@DFunLike.coe ((Set.Ici b)ᵒᵈ ≃o ↑(OrderDual.ofDual ⁻¹' Set.Ici b)) (Set.Ici b)ᵒᵈ
      (fun _ => ↑(OrderDual.ofDual ⁻¹' Set.Ici b))
      (instFunLikeOrderIso (Set.Ici b)ᵒᵈ ↑(Set.Iic (OrderDual.toDual b)))
      (orderDualIciIsoIic b) x) : Lᵒᵈ) = OrderDual.toDual (OrderDual.ofDual x).1 := rfl

@[simp]
private lemma coe_ofDual_orderDualIciIsoIic_symm_apply_dsimp (b : L)
    (y : Set.Iic (OrderDual.toDual b)) :
    ((OrderDual.ofDual
      (@DFunLike.coe (↑(OrderDual.ofDual ⁻¹' Set.Ici b) ≃o (Set.Ici b)ᵒᵈ)
        ↑(OrderDual.ofDual ⁻¹' Set.Ici b) (fun _ => (Set.Ici b)ᵒᵈ)
        (@instFunLikeOrderIso ↑(Set.Iic (OrderDual.toDual b)) (Set.Ici b)ᵒᵈ Subtype.instLE
          (OrderDual.instLE ↑(Set.Ici b)))
        (@OrderIso.symm (Set.Ici b)ᵒᵈ ↑(OrderDual.ofDual ⁻¹' Set.Ici b)
          (OrderDual.instLE ↑(Set.Ici b))
          (@Subtype.instLE Lᵒᵈ _ fun z => z ∈ Set.Iic (OrderDual.toDual b))
          (orderDualIciIsoIic b)) y) :
      Set.Ici b) : L) = OrderDual.ofDual y.1 := rfl

end IntervalOrderIso

section OrderIsoTransport

variable {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]

/-- Transporting a binary operation across an order isomorphism `f : L₁ ≃o L₂` preserves
`IsUninorm`. -/
lemma IsUninorm.orderIso_iff (f : L₁ ≃o L₂) {e : L₁} {U : L₁ → L₁ → L₁} :
    IsUninorm (f e) (fun x y ↦ f (U (f.symm x) (f.symm y))) ↔ IsUninorm e U := by
  simp only [isUninorm_iff]
  refine ⟨fun ⟨ha, hc, hm, hn⟩ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun {x₁ x₂ y₁ y₂} hx hy ↦ ?_,
    fun x ↦ ?_⟩, fun ⟨ha, hc, hm, hn⟩ ↦ ⟨fun x y z ↦ by simp [ha], fun x y ↦ by simp [hc],
      fun {_ _ _ _} hx hy ↦ f.monotone (hm (f.symm.monotone hx) (f.symm.monotone hy)),
      fun x ↦ by simp [hn]⟩⟩
  · exact f.injective (by simpa using ha (f x) (f y) (f z))
  · exact f.injective (by simpa using hc (f x) (f y))
  · rw [← f.le_iff_le]; simpa using hm (f.le_iff_le.mpr hx) (f.le_iff_le.mpr hy)
  · exact f.injective (by simpa using hn (f x))

end OrderIsoTransport

end Duality

/-! ### 5. Canonical Examples of t-Norms and t-Conorms on Bounded Lattices -/

section CanonicalExamples

section LatticeOps

variable {L : Type*} [Lattice L]

/-- The **minimum (meet) operation** $T_M(x, y) = x \wedge y$ on a lattice `L`. -/
@[expose] def infTNorm (x y : L) : L := x ⊓ y

@[grind =] lemma infTNorm_apply (x y : L) : infTNorm x y = x ⊓ y := rfl

/-- Lattice meet `(· ⊓ ·)` is an idempotent binary operation. -/
lemma isIdempotent_infTNorm : IsIdempotent (infTNorm (L := L)) := inf_idem

/-- The **maximum (join) operation** $S_M(x, y) = x \vee y$ on a lattice `L`. -/
@[expose] def supTConorm (x y : L) : L := x ⊔ y

@[grind =] lemma supTConorm_apply (x y : L) : supTConorm x y = x ⊔ y := rfl

/-- Lattice join `(· ⊔ ·)` is an idempotent binary operation. -/
lemma isIdempotent_supTConorm : IsIdempotent (supTConorm (L := L)) := sup_idem

end LatticeOps

section BoundedLatticeOps

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Lattice meet `(· ⊓ ·)` is a t-norm on every bounded lattice `L`. -/
lemma isTNorm_inf : IsTNorm (infTNorm (L := L)) :=
  ⟨inf_assoc, inf_comm, fun {_ _ _ _} hx hy ↦ inf_le_inf hx hy, top_inf_eq⟩

/-- Lattice meet `(· ⊓ ·)` is conjunctive on every bounded lattice `L`. -/
lemma isConjunctive_infTNorm : IsConjunctive (infTNorm (L := L)) := bot_inf_eq ⊤

/-- Lattice join `(· ⊔ ·)` is a t-conorm on every bounded lattice `L`. -/
lemma isTConorm_sup : IsTConorm (supTConorm (L := L)) :=
  ⟨sup_assoc, sup_comm, fun {_ _ _ _} hx hy ↦ sup_le_sup hx hy, bot_sup_eq⟩

/-- Lattice join `(· ⊔ ·)` is disjunctive on every bounded lattice `L`. -/
lemma isDisjunctive_supTConorm : IsDisjunctive (supTConorm (L := L)) := bot_sup_eq ⊤

/-- The **drastic t-norm** $T_D$ on a bounded lattice `L`:
$T_D(x, y) = y$ if $x = \top$, $x$ if $y = \top$, and $\bot$ otherwise. -/
@[expose] noncomputable def drasticTNorm (x y : L) : L := by
  classical exact if x = ⊤ then y else if y = ⊤ then x else ⊥

@[simp, grind =] lemma drasticTNorm_top_left (y : L) : drasticTNorm (⊤ : L) y = y := by
  classical simp [drasticTNorm]

@[simp, grind =] lemma drasticTNorm_top_right (x : L) : drasticTNorm x (⊤ : L) = x := by
  classical by_cases hx : x = ⊤ <;> simp [drasticTNorm, hx]

@[simp, grind =] lemma drasticTNorm_of_ne_top {x y : L} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    drasticTNorm x y = ⊥ := by
  classical simp [drasticTNorm, hx, hy]

/-- The drastic t-norm `drasticTNorm` is a t-norm on every bounded lattice `L`. -/
lemma isTNorm_drasticTNorm : IsTNorm (drasticTNorm (L := L)) := by
  classical
  have hcomm : ∀ x y : L, drasticTNorm x y = drasticTNorm y x := fun x y ↦ by
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> subst_vars <;> simp [drasticTNorm, *]
  refine isUninorm_of_comm_mono_left (fun x y z ↦ ?_) hcomm (fun x₁ x₂ z hx ↦ ?_)
    drasticTNorm_top_left
  · by_cases hx : x = ⊤
    · subst hx; simp
    · by_cases hy : y = ⊤
      · subst hy; simp
      · by_cases hz : z = ⊤
        · subst hz; simp
        · by_cases hbot : (⊥ : L) = ⊤
          · exact (subsingleton_of_bot_eq_top hbot).elim _ _
          · simp [hx, hy, hz, hbot]
  · by_cases hx₁ : x₁ = ⊤
    · subst hx₁; rw [top_le_iff.mp hx]
    · by_cases hz : z = ⊤
      · subst hz; simpa using hx
      · rw [drasticTNorm_of_ne_top hx₁ hz]; exact bot_le

/-- Pointwise minimality of `drasticTNorm`: `drasticTNorm` is the least t-norm on `L`. -/
lemma drasticTNorm_le_of_isTNorm {T : L → L → L} (hT : IsTNorm T) (x y : L) :
    drasticTNorm x y ≤ T x y := by
  classical
  by_cases hx : x = ⊤
  · subst hx; rw [drasticTNorm_top_left, hT.neutral_left]
  · by_cases hy : y = ⊤
    · subst hy; rw [drasticTNorm_top_right, hT.neutral_right]
    · rw [drasticTNorm_of_ne_top hx hy]; exact bot_le

/-- The **drastic t-conorm** $S_D$ on a bounded lattice `L`:
$S_D(x, y) = y$ if $x = \bot$, $x$ if $y = \bot$, and $\top$ otherwise. -/
@[expose] noncomputable def drasticTConorm (x y : L) : L := by
  classical exact if x = ⊥ then y else if y = ⊥ then x else ⊤

@[simp, grind =] lemma drasticTConorm_bot_left (y : L) : drasticTConorm (⊥ : L) y = y := by
  classical simp [drasticTConorm]

@[simp, grind =] lemma drasticTConorm_bot_right (x : L) : drasticTConorm x (⊥ : L) = x := by
  classical by_cases hx : x = ⊥ <;> simp [drasticTConorm, hx]

@[simp, grind =] lemma drasticTConorm_of_ne_bot {x y : L} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    drasticTConorm x y = ⊤ := by
  classical simp [drasticTConorm, hx, hy]

/-- Order duality exchanges `drasticTConorm` and `drasticTNorm`:
`dualOp drasticTConorm = drasticTNorm`. -/
lemma dualOp_drasticTConorm : dualOp (drasticTConorm (L := L)) = drasticTNorm (L := Lᵒᵈ) := by
  ext x y
  rw [dualOp_apply]
  by_cases hx : OrderDual.ofDual x = (⊥ : L)
  · have hx' : x = (⊤ : Lᵒᵈ) := hx; subst hx'; simp
  · by_cases hy : OrderDual.ofDual y = (⊥ : L)
    · have hy' : y = (⊤ : Lᵒᵈ) := hy; subst hy'; simp
    · have hx' : x ≠ (⊤ : Lᵒᵈ) := hx
      have hy' : y ≠ (⊤ : Lᵒᵈ) := hy
      simp [hx, hy, hx', hy']

/-- The drastic t-conorm `drasticTConorm` is a t-conorm on every bounded lattice `L`. -/
lemma isTConorm_drasticTConorm : IsTConorm (drasticTConorm (L := L)) := by
  rw [← isTNorm_dualOp_iff, dualOp_drasticTConorm]
  exact isTNorm_drasticTNorm (L := Lᵒᵈ)

/-- Pointwise maximality of `drasticTConorm`: `drasticTConorm` is the greatest t-conorm on `L`. -/
lemma le_drasticTConorm_of_isTConorm {S : L → L → L} (hS : IsTConorm S) (x y : L) :
    S x y ≤ drasticTConorm x y := by
  classical
  by_cases hx : x = ⊥
  · subst hx; rw [drasticTConorm_bot_left, hS.neutral_left]
  · by_cases hy : y = ⊥
    · subst hy; rw [drasticTConorm_bot_right, hS.neutral_right]
    · rw [drasticTConorm_of_ne_bot hx hy]; exact le_top

end BoundedLatticeOps

end CanonicalExamples

end PaperLib.Lattice
