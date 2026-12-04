module

public import PaperLib.RingTheory.NovikovSeries.HahnEmbedding

import TauCeti.Order.WellFounded.Set

/-!
# The Levi-Civita Ring and Field

For a coefficient ring or field `R`, a *Levi-Civita series* (`LeviCivita R`) is a formal series
`∑_{q ∈ ℚ} a_q d^q` with rational exponents whose support `{q ∈ ℚ | a_q ≠ 0}` is *left-finite*
(`Set.IsLeftFinite`), meaning that `{q ∈ s | q < r}` is finite for every cutoff `r`. This file
develops left-finite subsets in preorders, linear orders, and `ℚ`, constructs the algebraic,
involution, and functorial structures on `LeviCivita R` via a coefficient-preserving bridge to
`TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)` and `HahnSeries ℚ R`, establishes the valuation order
`orderTop`, Shamseddine--Berz equivalence relations, magnitude predicates, valuation subring
`atMostFiniteSubring R`, and proves the strict subfield hierarchy
`TauCeti.puiseuxField K < leviCivitaIntermediateField K < ⊤` inside `HahnSeries ℚ K`.

## Main declarations

- `Set.IsLeftFinite`, `Set.isLeftFinite_iff_finite_le`, `Set.IsLeftFinite.isPWO`,
  `Set.IsLeftFinite.isWF`, `Set.IsLeftFinite.add`, `Set.isLeftFinite_rat_iff_forall_real_lt`
- `LeviCivita`, `LeviCivita.support`, `LeviCivita.toNovikovSeries`, `LeviCivita.ofNovikovSeries`,
  `LeviCivita.equivNovikovSeries`, `LeviCivita.equivNovikovSeriesAlg`, `LeviCivita.instCommRing`,
  `LeviCivita.instAlgebra`, `LeviCivita.instField`
- `LeviCivita.single`, `LeviCivita.C`, `LeviCivita.d`, `LeviCivita.dPow`,
  `LeviCivita.instStarRing`, `LeviCivita.mapRingHom`, `LeviCivita.toHahnSeries`,
  `LeviCivita.toHahnSeriesAlg`
- `LeviCivita.orderTop`, `LeviCivita.ord`, `LeviCivita.leadingCoeff`, `LeviCivita.OrderEquiv`,
  `LeviCivita.AsymptoticEquiv`, `LeviCivita.TruncEquiv`, `LeviCivita.IsInfinitelySmall`,
  `LeviCivita.IsInfinitelyLarge`, `LeviCivita.IsAtMostFinite`, `LeviCivita.atMostFiniteSubring`,
  `LeviCivita.constPart`, `LeviCivita.constPartRingHom`
- `LeviCivita.leviCivitaIntermediateField`,
  `LeviCivita.puiseuxField_le_leviCivitaIntermediateField`, `LeviCivita.ofPuiseux`,
  `LeviCivita.ofPolynomial`, `LeviCivita.puiseuxField_lt_leviCivitaIntermediateField`,
  `LeviCivita.leviCivitaIntermediateField_lt_top`
-/

public section

noncomputable section

open Function Set
open scoped Pointwise Polynomial

namespace PaperLib

/-! ### 1. Left-finite subsets -/

namespace Set

section Preorder
variable {α : Type*} [Preorder α]

/-- A subset `s` of a preordered type `α` is **left-finite** if `{q ∈ s | q < r}` is finite for
every cutoff `r : α`. -/
@[expose] def IsLeftFinite (s : Set α) : Prop := ∀ r : α, {q ∈ s | q < r}.Finite
/-- Definitional unfolding of `PaperLib.Set.IsLeftFinite`. -/
theorem isLeftFinite_def (s : Set α) : IsLeftFinite s = ∀ r : α, {q ∈ s | q < r}.Finite := rfl
@[grind =] theorem isLeftFinite_iff {s : Set α} :
    IsLeftFinite s ↔ ∀ r : α, {q ∈ s | q < r}.Finite := Iff.rfl
/-- The empty set is left-finite. -/
@[simp] theorem isLeftFinite_empty : IsLeftFinite (∅ : Set α) := fun _ ↦ by simp
/-- Any subset of a left-finite set is left-finite. -/
theorem IsLeftFinite.subset {s t : Set α} (ht : IsLeftFinite t) (hst : s ⊆ t) : IsLeftFinite s :=
  fun r ↦ (ht r).subset fun _ hq ↦ ⟨hst hq.1, hq.2⟩
/-- The union of two left-finite sets is left-finite. -/
theorem IsLeftFinite.union {s t : Set α} (hs : IsLeftFinite s) (ht : IsLeftFinite t) :
    IsLeftFinite (s ∪ t) := fun r ↦ ((hs r).union (ht r)).subset fun _ hq ↦
    hq.1.elim (fun h ↦ Or.inl ⟨h, hq.2⟩) (fun h ↦ Or.inr ⟨h, hq.2⟩)
@[simp, grind =] theorem isLeftFinite_union {s t : Set α} :
    IsLeftFinite (s ∪ t) ↔ IsLeftFinite s ∧ IsLeftFinite t :=
  ⟨fun h ↦ ⟨h.subset subset_union_left, h.subset subset_union_right⟩, fun h ↦ h.1.union h.2⟩
/-- Every finite set is left-finite. -/
theorem Finite.isLeftFinite {s : Set α} (hs : s.Finite) : IsLeftFinite s :=
  fun _ ↦ hs.subset fun _ hq ↦ hq.1
/-- Every singleton is left-finite. -/
@[simp] theorem isLeftFinite_singleton (a : α) : IsLeftFinite ({a} : Set α) :=
  Finite.isLeftFinite (finite_singleton a)
/-- A finite bounded union of left-finite sets is left-finite. -/
theorem isLeftFinite_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {f : ι → Set α}
    (hf : ∀ i ∈ I, IsLeftFinite (f i)) : IsLeftFinite (⋃ i ∈ I, f i) :=
  fun r ↦ (hI.biUnion fun i hi ↦ hf i hi r).subset fun _ hq ↦ by
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hq.1; exact mem_biUnion hi ⟨hqi, hq.2⟩
/-- A `Finset`-indexed union of left-finite sets is left-finite. -/
theorem isLeftFinite_iUnion_finset {ι : Type*} (I : Finset ι) {f : ι → Set α}
    (hf : ∀ i ∈ I, IsLeftFinite (f i)) : IsLeftFinite (⋃ i ∈ I, f i) :=
  isLeftFinite_biUnion I.finite_toSet hf
/-- A union of left-finite sets indexed by a `Finite` type is left-finite. -/
theorem isLeftFinite_iUnion {ι : Type*} [Finite ι] {f : ι → Set α}
    (hf : ∀ i, IsLeftFinite (f i)) : IsLeftFinite (⋃ i, f i) :=
  fun r ↦ (finite_iUnion fun i ↦ hf i r).subset fun _ hq ↦ by
    obtain ⟨i, hqi⟩ := mem_iUnion.mp hq.1; exact mem_iUnion.mpr ⟨i, hqi, hq.2⟩
/-- In a preorder without maximal elements, left-finiteness with strict cutoffs `q < r` is
equivalent to finiteness with non-strict cutoffs `q ≤ r`. -/
theorem isLeftFinite_iff_finite_le [NoMaxOrder α] {s : Set α} :
    IsLeftFinite s ↔ ∀ r : α, {q ∈ s | q ≤ r}.Finite := by
  refine ⟨fun hs r ↦ ?_, fun hs r ↦ (hs r).subset fun _ hq ↦ ⟨hq.1, hq.2.le⟩⟩
  obtain ⟨r', hr'⟩ := exists_gt r
  exact (hs r').subset fun _ hq ↦ ⟨hq.1, hq.2.trans_lt hr'⟩
/-- In a preorder without maximal elements, a left-finite set has finitely many elements `≤ r`. -/
theorem IsLeftFinite.finite_le [NoMaxOrder α] {s : Set α} (hs : IsLeftFinite s) (r : α) :
    {q ∈ s | q ≤ r}.Finite := isLeftFinite_iff_finite_le.mp hs r
end Preorder

section LinearOrder
variable {α : Type*} [LinearOrder α]

/-- Every left-finite subset of a linear order is partially well-ordered. -/
theorem IsLeftFinite.isPWO {s : Set α} (hs : IsLeftFinite s) : s.IsPWO :=
  IsPWO.of_finite_inter_Iic fun a _ ↦ ((hs a).union (finite_singleton a)).subset fun _ ⟨hqs, hqa⟩ ↦
    hqa.lt_or_eq.imp (fun hlt ↦ ⟨hqs, hlt⟩) mem_singleton_iff.mpr
/-- Every left-finite subset of a linear order is well-founded. -/
theorem IsLeftFinite.isWF {s : Set α} (hs : IsLeftFinite s) : s.IsWF := hs.isPWO.isWF
end LinearOrder

section OrderedAddCommGroup
variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Pointwise addition preserves left-finiteness in any linearly ordered abelian group. -/
theorem IsLeftFinite.add {s t : Set α} (hs : IsLeftFinite s) (ht : IsLeftFinite t) :
    IsLeftFinite (s + t) := by
  intro r
  rcases s.eq_empty_or_nonempty with rfl | hs_ne; · simp
  rcases t.eq_empty_or_nonempty with rfl | ht_ne; · simp
  let ms := hs.isWF.min hs_ne
  let mt := ht.isWF.min ht_ne
  refine (((hs (r - mt)).prod (ht (r - ms))).image fun p : α × α ↦ p.1 + p.2).subset ?_
  rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hab⟩
  have hms : ms ≤ a := hs.isWF.min_le hs_ne ha
  have hmt : mt ≤ b := ht.isWF.min_le ht_ne hb
  refine ⟨(a, b), ⟨⟨ha, lt_sub_iff_add_lt.mpr ((add_le_add_right hmt a).trans_lt hab)⟩,
    ⟨hb, lt_sub_iff_add_lt'.mpr ((add_le_add_left hms b).trans_lt hab)⟩⟩, rfl⟩
/-- Left translation `(q₀ + ·) '' s` preserves left-finiteness in an ordered abelian group. -/
theorem IsLeftFinite.image_add_left {s : Set α} (hs : IsLeftFinite s) (q₀ : α) :
    IsLeftFinite ((q₀ + ·) '' s) := by
  intro r
  refine ((hs (-q₀ + r)).image (q₀ + ·)).subset ?_
  rintro _ ⟨⟨q, hqs, hq⟩, hlt⟩; subst hq
  exact ⟨q, ⟨hqs, lt_neg_add_iff_add_lt.mpr hlt⟩, rfl⟩
/-- Right translation `(· + q₀) '' s` preserves left-finiteness in an ordered abelian group. -/
theorem IsLeftFinite.image_add_right {s : Set α} (hs : IsLeftFinite s) (q₀ : α) :
    IsLeftFinite ((· + q₀) '' s) := by simpa only [add_comm _ q₀] using hs.image_add_left q₀
/-- Pointwise additive shift `q₀ +ᵥ s` preserves left-finiteness in an ordered abelian group. -/
theorem IsLeftFinite.vadd {s : Set α} (hs : IsLeftFinite s) (q₀ : α) :
    IsLeftFinite (q₀ +ᵥ s) := by rw [← image_vadd]; exact hs.image_add_left q₀
/-- Left translation `(q₀ + ·) '' s` is left-finite if and only if `s` is left-finite. -/
theorem isLeftFinite_image_add_left {s : Set α} (q₀ : α) :
    IsLeftFinite ((q₀ + ·) '' s) ↔ IsLeftFinite s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_left q₀⟩
  have heq : (-q₀ + ·) '' ((q₀ + ·) '' s) = s := by ext; simp
  exact heq ▸ h.image_add_left (-q₀)
/-- Right translation `(· + q₀) '' s` is left-finite if and only if `s` is left-finite. -/
theorem isLeftFinite_image_add_right {s : Set α} (q₀ : α) :
    IsLeftFinite ((· + q₀) '' s) ↔ IsLeftFinite s := by
  simpa only [add_comm _ q₀] using isLeftFinite_image_add_left (s := s) q₀
end OrderedAddCommGroup

/-- On `ℚ`, left-finiteness with rational cutoffs is equivalent to finiteness below every real
cutoff `C : ℝ`, bridging Levi-Civita supports and `TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
theorem isLeftFinite_rat_iff_forall_real_lt {s : Set ℚ} :
    IsLeftFinite s ↔ ∀ C : ℝ, {q ∈ s | (q : ℝ) < C}.Finite := by
  refine ⟨fun hs C ↦ ?_, fun h r ↦ (h r).subset fun _ hq ↦ ⟨hq.1, Rat.cast_lt.mpr hq.2⟩⟩
  obtain ⟨r, hr⟩ := exists_rat_gt C
  exact (hs r).subset fun _ hq ↦ ⟨hq.1, Rat.cast_lt.mp (hq.2.trans hr)⟩

end Set

/-! ### 2. The Levi-Civita carrier, Novikov bridge, and algebraic hierarchy -/

/-- A **Levi-Civita series** over `R` is a formal series `∑_{q ∈ ℚ} a_q d^q` with rational
exponents whose support `{q : ℚ | coeff q ≠ 0}` is left-finite (`PaperLib.Set.IsLeftFinite`). -/
@[ext]
structure LeviCivita (R : Type*) [Zero R] where
  /-- The coefficient of a Levi-Civita series at a rational exponent `q : ℚ`. -/
  coeff : ℚ → R
  /-- The support `{q : ℚ | coeff q ≠ 0}` is left-finite. -/
  isLeftFinite_support' : PaperLib.Set.IsLeftFinite (Function.support coeff)

namespace LeviCivita

section Zero
variable {R : Type*} [Zero R]

/-- A Levi-Civita series is uniquely determined by its coefficient function. -/
theorem coeff_injective : Injective (coeff : LeviCivita R → ℚ → R) := fun _ _ ↦ LeviCivita.ext
/-- The support `{q : ℚ | a.coeff q ≠ 0}` of a Levi-Civita series `a`. -/
@[expose] def support (a : LeviCivita R) : Set ℚ := Function.support a.coeff
/-- Definitional unfolding of `LeviCivita.support`. -/
theorem support_def (a : LeviCivita R) : a.support = Function.support a.coeff := rfl
@[simp, grind =] theorem mem_support {a : LeviCivita R} {q : ℚ} : q ∈ a.support ↔ a.coeff q ≠ 0 :=
  Iff.rfl
/-- The support of any Levi-Civita series is left-finite. -/
theorem isLeftFinite_support (a : LeviCivita R) : PaperLib.Set.IsLeftFinite a.support :=
  a.isLeftFinite_support'
/-- Below any rational cutoff `r`, a Levi-Civita series has finitely many nonzero coefficients. -/
theorem finite_support_lt (a : LeviCivita R) (r : ℚ) : {q ∈ a.support | q < r}.Finite :=
  a.isLeftFinite_support r
/-- At or below any rational cutoff `r`, a Levi-Civita series has finitely many nonzero
coefficients. -/
theorem finite_support_le (a : LeviCivita R) (r : ℚ) : {q ∈ a.support | q ≤ r}.Finite :=
  a.isLeftFinite_support.finite_le r
/-- The support of any Levi-Civita series is partially well-ordered. -/
theorem isPWO_support (a : LeviCivita R) : a.support.IsPWO := a.isLeftFinite_support.isPWO
/-- The support of any Levi-Civita series is well-founded. -/
theorem isWF_support (a : LeviCivita R) : a.support.IsWF := a.isLeftFinite_support.isWF

/-- Coefficient-preserving conversion from `LeviCivita R` to
`TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
@[expose] def toNovikovSeries (a : LeviCivita R) : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ) where
  coeff := a.coeff
  finite_lt := Set.isLeftFinite_rat_iff_forall_real_lt.mp a.isLeftFinite_support'
/-- Definitional unfolding of `toNovikovSeries` on coefficients. -/
theorem toNovikovSeries_def (a : LeviCivita R) : (toNovikovSeries a).coeff = a.coeff := rfl
/-- Coefficient-preserving conversion from `TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)` to
`LeviCivita R`. -/
@[expose] def ofNovikovSeries (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) : LeviCivita R where
  coeff := x.coeff
  isLeftFinite_support' := Set.isLeftFinite_rat_iff_forall_real_lt.mpr x.finite_lt
/-- Definitional unfolding of `ofNovikovSeries` on coefficients. -/
theorem ofNovikovSeries_def (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :
    (ofNovikovSeries x).coeff = x.coeff := rfl

@[simp, grind =] theorem coeff_toNovikovSeries (a : LeviCivita R) (q : ℚ) :
    (toNovikovSeries a).coeff q = a.coeff q := rfl
@[simp, grind =] theorem coeff_ofNovikovSeries
    (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) (q : ℚ) :
    (ofNovikovSeries x).coeff q = x.coeff q := rfl
@[simp, grind =] theorem ofNovikovSeries_toNovikovSeries (a : LeviCivita R) :
    ofNovikovSeries (toNovikovSeries a) = a := rfl
@[simp, grind =] theorem toNovikovSeries_ofNovikovSeries
    (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :
    toNovikovSeries (ofNovikovSeries x) = x := rfl

/-- `toNovikovSeries` is injective. -/
theorem toNovikovSeries_injective :
    Injective (toNovikovSeries : LeviCivita R → TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :=
  Function.LeftInverse.injective ofNovikovSeries_toNovikovSeries
/-- `ofNovikovSeries` is injective. -/
theorem ofNovikovSeries_injective :
    Injective (ofNovikovSeries : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ) → LeviCivita R) :=
  Function.LeftInverse.injective toNovikovSeries_ofNovikovSeries
/-- `toNovikovSeries` is bijective. -/
theorem toNovikovSeries_bijective :
    Bijective (toNovikovSeries : LeviCivita R → TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :=
  ⟨toNovikovSeries_injective, fun x ↦ ⟨ofNovikovSeries x, toNovikovSeries_ofNovikovSeries x⟩⟩
/-- `ofNovikovSeries` is bijective. -/
theorem ofNovikovSeries_bijective :
    Bijective (ofNovikovSeries : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ) → LeviCivita R) :=
  ⟨ofNovikovSeries_injective, fun a ↦ ⟨toNovikovSeries a, ofNovikovSeries_toNovikovSeries a⟩⟩

@[simp, grind =] theorem support_toNovikovSeries (a : LeviCivita R) :
    (toNovikovSeries a).support = a.support := by ext q; simp
@[simp, grind =] theorem support_ofNovikovSeries
    (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :
    (ofNovikovSeries x).support = x.support := by ext q; simp

/-- The zero Levi-Civita series. -/
instance instZero : Zero (LeviCivita R) := ⟨⟨0, by simp⟩⟩
/-- Default inhabitant `0` on `LeviCivita R`. -/
instance instInhabited : Inhabited (LeviCivita R) := ⟨0⟩
/-- `LeviCivita R` is subsingleton over a subsingleton coefficient type. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (LeviCivita R) where
  allEq _ _ := LeviCivita.ext (funext fun _ ↦ Subsingleton.elim _ _)

@[simp, grind =] theorem coeff_zero (q : ℚ) : (0 : LeviCivita R).coeff q = 0 := rfl
@[simp, grind =] theorem toNovikovSeries_zero : toNovikovSeries (0 : LeviCivita R) = 0 := rfl
@[simp, grind =] theorem ofNovikovSeries_zero :
    ofNovikovSeries (0 : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) = 0 := rfl
@[simp, grind =] theorem support_zero : (0 : LeviCivita R).support = ∅ := Function.support_zero
@[simp, grind =] theorem support_eq_empty_iff {a : LeviCivita R} : a.support = ∅ ↔ a = 0 := by
  rw [← support_toNovikovSeries, TauCeti.NovikovSeries.support_eq_empty,
    ← toNovikovSeries_zero, toNovikovSeries_injective.eq_iff]
/-- The support of a Levi-Civita series is nonempty if and only if the series is nonzero. -/
theorem support_nonempty_iff {a : LeviCivita R} : a.support.Nonempty ↔ a ≠ 0 := by
  rw [nonempty_iff_ne_empty, Ne, support_eq_empty_iff]

/-- The monomial `r d^q` in `LeviCivita R` with coefficient `r` at `q` and `0` elsewhere. -/
@[expose] def single (q : ℚ) (r : R) : LeviCivita R where
  coeff := Pi.single q r
  isLeftFinite_support' := (Set.isLeftFinite_singleton q).subset Pi.support_single_subset
/-- Definitional unfolding of `LeviCivita.single` on coefficients. -/
theorem single_def (q : ℚ) (r : R) : (single q r).coeff = Pi.single q r := rfl
@[grind =] theorem coeff_single (q : ℚ) (r : R) (p : ℚ) :
    (single q r).coeff p = if p = q then r else 0 := Pi.single_apply q r p
@[simp, grind =] theorem coeff_single_same (q : ℚ) (r : R) : (single q r).coeff q = r :=
  Pi.single_eq_same (M := fun _ ↦ R) q r
@[simp, grind =] theorem coeff_single_of_ne {p q : ℚ} (h : p ≠ q) (r : R) :
    (single q r).coeff p = 0 := Pi.single_eq_of_ne (M := fun _ ↦ R) h r
@[simp, grind =] theorem toNovikovSeries_single (q : ℚ) (r : R) :
    toNovikovSeries (single q r) = TauCeti.NovikovSeries.single q r := by
  ext p
  rw [coeff_toNovikovSeries, coeff_single, TauCeti.NovikovSeries.coeff_single, Pi.single_apply]
@[simp, grind =] theorem ofNovikovSeries_single (q : ℚ) (r : R) :
    ofNovikovSeries (TauCeti.NovikovSeries.single q r) = single q r :=
  toNovikovSeries_injective (by simp)
/-- The support of a monomial `single q r` is contained in `{q}`. -/
theorem support_single_subset (q : ℚ) (r : R) : (single q r).support ⊆ {q} :=
  Pi.support_single_subset
@[simp, grind =] theorem support_single_of_ne {q : ℚ} {r : R} (hr : r ≠ 0) :
    (single q r).support = {q} := Pi.support_single_of_ne hr
@[simp, grind =] theorem single_zero (q : ℚ) : (single q 0 : LeviCivita R) = 0 := by
  ext p; simp [coeff_single]
/-- `single q` is injective for every exponent `q : ℚ`. -/
theorem single_injective (q : ℚ) : Injective (single q : R → LeviCivita R) :=
  fun _ _ hrs ↦ by simpa using congrArg (fun a ↦ a.coeff q) hrs
@[simp, grind =] theorem single_eq_zero_iff {q : ℚ} {r : R} : single q r = 0 ↔ r = 0 :=
  ⟨fun h ↦ single_injective q (h.trans (single_zero q).symm), fun h ↦ h ▸ single_zero q⟩
/-- `LeviCivita R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (LeviCivita R) := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  exact ⟨⟨single 0 r, 0, single_eq_zero_iff.not.mpr hr⟩⟩
end Zero

section OneCast
variable {R : Type*} [Zero R]

/-- Multiplicative identity `1 = single 0 1` on `LeviCivita R`. -/
instance instOne [One R] : One (LeviCivita R) := ⟨single 0 1⟩
/-- Definitional unfolding of `1 : LeviCivita R`. -/
theorem one_def [One R] : (1 : LeviCivita R) = single 0 1 := rfl
@[simp, grind =] theorem single_zero_one [One R] : (single 0 1 : LeviCivita R) = 1 := rfl
@[simp, grind =] theorem coeff_one [One R] (q : ℚ) :
    (1 : LeviCivita R).coeff q = if q = 0 then 1 else 0 := coeff_single 0 1 q
@[simp, grind =] theorem toNovikovSeries_one [One R] : toNovikovSeries (1 : LeviCivita R) = 1 :=
  toNovikovSeries_single 0 1
/-- Natural-number cast `n ↦ single 0 n` on `LeviCivita R`. -/
instance instNatCast [NatCast R] : NatCast (LeviCivita R) := ⟨fun n ↦ single 0 (n : R)⟩
@[simp, grind =] theorem coeff_natCast [NatCast R] (n : ℕ) (q : ℚ) :
    (n : LeviCivita R).coeff q = if q = 0 then (n : R) else 0 := coeff_single 0 (n : R) q
/-- Integer cast `z ↦ single 0 z` on `LeviCivita R`. -/
instance instIntCast [IntCast R] : IntCast (LeviCivita R) := ⟨fun z ↦ single 0 (z : R)⟩
@[simp, grind =] theorem coeff_intCast [IntCast R] (z : ℤ) (q : ℚ) :
    (z : LeviCivita R).coeff q = if q = 0 then (z : R) else 0 := coeff_single 0 (z : R) q
/-- Nonnegative rational cast `q ↦ single 0 q` on `LeviCivita R`. -/
instance instNNRatCast [NNRatCast R] : NNRatCast (LeviCivita R) := ⟨fun q ↦ single 0 (q : R)⟩
@[simp, grind =] theorem coeff_nnratCast [NNRatCast R] (q : ℚ≥0) (p : ℚ) :
    (q : LeviCivita R).coeff p = if p = 0 then (q : R) else 0 := coeff_single 0 (q : R) p
/-- Rational cast `q ↦ single 0 q` on `LeviCivita R`. -/
instance instRatCast [RatCast R] : RatCast (LeviCivita R) := ⟨fun q ↦ single 0 (q : R)⟩
@[simp, grind =] theorem coeff_ratCast [RatCast R] (q p : ℚ) :
    (q : LeviCivita R).coeff p = if p = 0 then (q : R) else 0 := coeff_single 0 (q : R) p
end OneCast

section Additive
variable {S T R : Type*}

/-- Coefficientwise scalar multiplication on `LeviCivita R`. -/
instance instSMul [Zero R] [SMulZeroClass S R] : SMul S (LeviCivita R) where
  smul s a := ofNovikovSeries (s • toNovikovSeries a)
@[simp, grind =] theorem coeff_smul [Zero R] [SMulZeroClass S R] (s : S) (a : LeviCivita R)
    (q : ℚ) : (s • a).coeff q = s • a.coeff q := rfl
@[simp, grind =] theorem toNovikovSeries_smul [Zero R] [SMulZeroClass S R] (s : S)
    (a : LeviCivita R) : toNovikovSeries (s • a) = s • toNovikovSeries a := rfl
@[simp, grind =] theorem smul_single [Zero R] [SMulZeroClass S R] (s : S) (q : ℚ) (r : R) :
    s • single q r = single q (s • r) := by ext p; by_cases hp : p = q <;> simp [hp]

/-- Scalar-tower compatibility for coefficientwise actions on `LeviCivita R`. -/
instance instIsScalarTower [Zero R] [SMul S T] [SMulZeroClass S R] [SMulZeroClass T R]
    [IsScalarTower S T R] : IsScalarTower S T (LeviCivita R) where
  smul_assoc s t a := LeviCivita.ext (funext fun q ↦ smul_assoc s t (a.coeff q))
/-- Commuting scalar actions lift coefficientwise to `LeviCivita R`. -/
instance instSMulCommClass [Zero R] [SMulZeroClass S R] [SMulZeroClass T R]
    [SMulCommClass S T R] : SMulCommClass S T (LeviCivita R) where
  smul_comm s t a := LeviCivita.ext (funext fun q ↦ smul_comm s t (a.coeff q))
/-- Central scalar actions lift coefficientwise to `LeviCivita R`. -/
instance instIsCentralScalar [Zero R] [SMulZeroClass S R] [SMulZeroClass Sᵐᵒᵖ R]
    [IsCentralScalar S R] : IsCentralScalar S (LeviCivita R) where
  op_smul_eq_smul s a := LeviCivita.ext (funext fun q ↦ op_smul_eq_smul s (a.coeff q))

/-- Coefficientwise addition on `LeviCivita R`. -/
instance instAdd [AddZeroClass R] : Add (LeviCivita R) where
  add a b := ofNovikovSeries (toNovikovSeries a + toNovikovSeries b)
@[simp, grind =] theorem coeff_add [AddZeroClass R] (a b : LeviCivita R) (q : ℚ) :
    (a + b).coeff q = a.coeff q + b.coeff q := rfl
@[simp, grind =] theorem toNovikovSeries_add [AddZeroClass R] (a b : LeviCivita R) :
    toNovikovSeries (a + b) = toNovikovSeries a + toNovikovSeries b := rfl
@[simp, grind =] theorem single_add [AddZeroClass R] (q : ℚ) (r s : R) :
    single q (r + s) = single q r + single q s := by ext p; by_cases hp : p = q <;> simp [hp]
/-- Support of a sum is contained in the union of the supports. -/
theorem support_add_subset [AddZeroClass R] (a b : LeviCivita R) :
    (a + b).support ⊆ a.support ∪ b.support := Function.support_add a.coeff b.coeff

/-- Coefficientwise negation on `LeviCivita R`. -/
instance instNeg [NegZeroClass R] : Neg (LeviCivita R) where
  neg a := ofNovikovSeries (-toNovikovSeries a)
@[simp, grind =] theorem coeff_neg [NegZeroClass R] (a : LeviCivita R) (q : ℚ) :
    (-a).coeff q = -a.coeff q := rfl
@[simp, grind =] theorem toNovikovSeries_neg [NegZeroClass R] (a : LeviCivita R) :
    toNovikovSeries (-a) = -toNovikovSeries a := rfl
@[simp, grind =] theorem single_neg [NegZeroClass R] (q : ℚ) (r : R) :
    single q (-r) = -single q r := by ext p; by_cases hp : p = q <;> simp [hp]

/-- Coefficientwise subtraction on `LeviCivita R`. -/
instance instSub [AddGroup R] : Sub (LeviCivita R) where
  sub a b := ofNovikovSeries (toNovikovSeries a - toNovikovSeries b)
@[simp, grind =] theorem coeff_sub [AddGroup R] (a b : LeviCivita R) (q : ℚ) :
    (a - b).coeff q = a.coeff q - b.coeff q := rfl
@[simp, grind =] theorem toNovikovSeries_sub [AddGroup R] (a b : LeviCivita R) :
    toNovikovSeries (a - b) = toNovikovSeries a - toNovikovSeries b := rfl
@[simp, grind =] theorem support_neg [AddGroup R] (a : LeviCivita R) :
    (-a).support = a.support := Function.support_neg a.coeff

/-- Additive commutative monoid structure on `LeviCivita R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (LeviCivita R) :=
  toNovikovSeries_injective.addCommMonoid toNovikovSeries rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Additive commutative group structure on `LeviCivita R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (LeviCivita R) :=
  toNovikovSeries_injective.addCommGroup toNovikovSeries rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp, grind =] theorem single_sub [AddGroup R] (q : ℚ) (r s : R) :
    single q (r - s) = single q r - single q s := by ext p; by_cases hp : p = q <;> simp [hp]
/-- Coefficientwise module structure on `LeviCivita R`. -/
instance instModule [Semiring S] [AddCommMonoid R] [Module S R] : Module S (LeviCivita R) :=
  Function.Injective.module S
    { toFun := toNovikovSeries, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toNovikovSeries_injective (fun _ _ ↦ rfl)
@[simp, grind =] theorem coeff_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → LeviCivita R) (q : ℚ) :
    (∑ i ∈ s, f i).coeff q = ∑ i ∈ s, (f i).coeff q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, coeff_add, ih, Finset.sum_insert hi]
end Additive

section Multiplication
variable {S R : Type*}

/-- Cauchy convolution multiplication on `LeviCivita R`, transported from
`TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
instance instMul [NonUnitalNonAssocSemiring R] : Mul (LeviCivita R) where
  mul a b := ofNovikovSeries (toNovikovSeries a * toNovikovSeries b)
@[simp, grind =] theorem toNovikovSeries_mul [NonUnitalNonAssocSemiring R] (a b : LeviCivita R) :
    toNovikovSeries (a * b) = toNovikovSeries a * toNovikovSeries b := rfl

/-- Computing a product coefficient over any finite set of exponent pairs summing to `q` that
contains all pairs from the supports of `a` and `b`. -/
theorem coeff_mul_eq_sum [NonUnitalNonAssocSemiring R] {a b : LeviCivita R} {q : ℚ}
    {s : Finset (ℚ × ℚ)} (hs : ∀ p ∈ s, p.1 + p.2 = q)
    (hab : ∀ u v, u + v = q → a.coeff u ≠ 0 → b.coeff v ≠ 0 → (u, v) ∈ s) :
    (a * b).coeff q = ∑ p ∈ s, a.coeff p.1 * b.coeff p.2 :=
  TauCeti.NovikovSeries.coeff_mul_eq_sum hs hab

/-- Antidiagonal formula for the `q`-th coefficient of a product of Levi-Civita series. -/
@[grind =] theorem coeff_mul [NonUnitalNonAssocSemiring R] (a b : LeviCivita R) (q : ℚ) :
    (a * b).coeff q =
      ∑ p ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support q,
        a.coeff p.1 * b.coeff p.2 :=
  coeff_mul_eq_sum (fun _ hp ↦ (Finset.mem_antidiagonal.mp hp).2.2)
    fun _ _ huv hu hv ↦ Finset.mem_antidiagonal.mpr ⟨hu, hv, huv⟩

/-- The support of `a * b` is contained in the pointwise sum `a.support + b.support`. -/
theorem support_mul_subset [NonUnitalNonAssocSemiring R] (a b : LeviCivita R) :
    (a * b).support ⊆ a.support + b.support := by
  rw [← support_toNovikovSeries a, ← support_toNovikovSeries b, ← support_toNovikovSeries (a * b),
    toNovikovSeries_mul]
  exact TauCeti.NovikovSeries.support_mul_subset _ _

@[simp, grind =] theorem single_mul_single [NonUnitalNonAssocSemiring R] (p q : ℚ) (r s : R) :
    single p r * single q s = single (p + q) (r * s) :=
  toNovikovSeries_injective <| by simp [TauCeti.NovikovSeries.single_mul_single]

/-- Natural-number power operation on `LeviCivita R`. -/
instance instPow [Semiring R] : Pow (LeviCivita R) ℕ where
  pow a n := ofNovikovSeries (toNovikovSeries a ^ n)
@[simp, grind =] theorem toNovikovSeries_pow [Semiring R] (a : LeviCivita R) (n : ℕ) :
    toNovikovSeries (a ^ n) = toNovikovSeries a ^ n := rfl

@[simp, grind =] theorem toNovikovSeries_natCast [Semiring R] (n : ℕ) :
    toNovikovSeries (n : LeviCivita R) = (n : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) := by
  induction n with
  | zero =>
    change toNovikovSeries (single 0 ((0 : ℕ) : R)) = _
    rw [Nat.cast_zero, single_zero, toNovikovSeries_zero, Nat.cast_zero]
  | succ k ih =>
    change toNovikovSeries (single 0 ((k + 1 : ℕ) : R)) = _
    have hk0 : ((k : ℕ) : LeviCivita R) = single 0 (k : R) := rfl
    rw [Nat.cast_succ, single_add, toNovikovSeries_add, ← hk0, ih, toNovikovSeries_single,
      TauCeti.NovikovSeries.single_zero_one, Nat.cast_succ]

@[simp, grind =] theorem toNovikovSeries_intCast [Ring R] (z : ℤ) :
    toNovikovSeries (z : LeviCivita R) = (z : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) := by
  cases z with
  | ofNat n =>
    have hn : ((Int.ofNat n : ℤ) : LeviCivita R) = (n : LeviCivita R) := by
      change single 0 ((Int.ofNat n : ℤ) : R) = single 0 (n : R)
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [hn, Int.ofNat_eq_natCast, Int.cast_natCast, toNovikovSeries_natCast]
  | negSucc n =>
    have hn : ((Int.negSucc n : ℤ) : LeviCivita R) = -((n + 1 : ℕ) : LeviCivita R) := by
      change single 0 ((Int.negSucc n : ℤ) : R) = -single 0 ((n + 1 : ℕ) : R)
      rw [Int.cast_negSucc, single_neg]
    rw [hn, toNovikovSeries_neg, toNovikovSeries_natCast, Int.cast_negSucc]

/-- Semiring structure on `LeviCivita R`. -/
instance instSemiring [Semiring R] : Semiring (LeviCivita R) :=
  toNovikovSeries_injective.semiring toNovikovSeries rfl toNovikovSeries_one (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) toNovikovSeries_natCast
/-- Ring structure on `LeviCivita R`. -/
instance instRing [Ring R] : Ring (LeviCivita R) :=
  toNovikovSeries_injective.ring toNovikovSeries rfl toNovikovSeries_one (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    toNovikovSeries_natCast toNovikovSeries_intCast
/-- Commutative semiring structure on `LeviCivita R`. -/
instance instCommSemiring [CommSemiring R] : CommSemiring (LeviCivita R) :=
  toNovikovSeries_injective.commSemiring toNovikovSeries rfl toNovikovSeries_one (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) toNovikovSeries_natCast
/-- Commutative ring structure on `LeviCivita R`. -/
instance instCommRing [CommRing R] : CommRing (LeviCivita R) :=
  toNovikovSeries_injective.commRing toNovikovSeries rfl toNovikovSeries_one (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    toNovikovSeries_natCast toNovikovSeries_intCast

/-- Bundled ring isomorphism `LeviCivita R ≃+* TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
@[expose] def equivNovikovSeries [Semiring R] :
    LeviCivita R ≃+* TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ) where
  toFun := toNovikovSeries
  invFun := ofNovikovSeries
  left_inv := ofNovikovSeries_toNovikovSeries
  right_inv := toNovikovSeries_ofNovikovSeries
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
/-- Definitional unfolding of `equivNovikovSeries`. -/
theorem equivNovikovSeries_def [Semiring R] (a : LeviCivita R) :
    equivNovikovSeries a = toNovikovSeries a := rfl
@[simp, grind =] theorem equivNovikovSeries_apply [Semiring R] (a : LeviCivita R) :
    equivNovikovSeries a = toNovikovSeries a := rfl
@[simp, grind =] theorem equivNovikovSeries_symm_apply [Semiring R]
    (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :
    equivNovikovSeries.symm x = ofNovikovSeries x := rfl

@[simp, grind =] theorem single_pow [Semiring R] (q : ℚ) (r : R) (n : ℕ) :
    single q r ^ n = single (n • q) (r ^ n) :=
  toNovikovSeries_injective <| by simp [TauCeti.NovikovSeries.single_pow]

/-- Constant-series ring homomorphism `C : R →+* LeviCivita R` sending `r` to `single 0 r`. -/
@[expose] def C [Semiring R] : R →+* LeviCivita R where
  toFun := single 0
  map_one' := rfl
  map_mul' r s := by rw [single_mul_single, add_zero]
  map_zero' := single_zero 0
  map_add' := single_add 0
/-- Unfolding formula `C r = single 0 r`. -/
theorem C_apply [Semiring R] (r : R) : C r = single 0 r := rfl
@[simp, grind =] theorem coeff_C_zero [Semiring R] (r : R) : (C r).coeff 0 = r :=
  coeff_single_same 0 r
@[simp, grind =] theorem coeff_C_of_ne [Semiring R] (r : R) {q : ℚ} (hq : q ≠ 0) :
    (C r).coeff q = 0 := coeff_single_of_ne hq r
@[simp, grind =] theorem coeff_C_mul [Semiring R] (r : R) (a : LeviCivita R) (q : ℚ) :
    (C r * a).coeff q = r * a.coeff q := by
  rw [C_apply]
  change (toNovikovSeries (single 0 r * a)).coeff q = r * a.coeff q
  rw [toNovikovSeries_mul, toNovikovSeries_single, TauCeti.NovikovSeries.coeff_single_zero_mul,
    coeff_toNovikovSeries]
@[simp, grind =] theorem coeff_mul_C [Semiring R] (a : LeviCivita R) (r : R) (q : ℚ) :
    (a * C r).coeff q = a.coeff q * r := by
  rw [C_apply]
  change (toNovikovSeries (a * single 0 r)).coeff q = a.coeff q * r
  rw [toNovikovSeries_mul, toNovikovSeries_single, TauCeti.NovikovSeries.coeff_mul_single_zero,
    coeff_toNovikovSeries]
/-- The constant-series embedding `C : R →+* LeviCivita R` is injective. -/
theorem C_injective [Semiring R] : Injective (C : R → LeviCivita R) := single_injective 0
/-- Over a nontrivial semiring `R`, the constant embedding `C : R →+* LeviCivita R` is not
surjective (witnessed by `single 1 1`). -/
theorem not_surjective_C [Semiring R] [Nontrivial R] : ¬Surjective (C : R → LeviCivita R) :=
  fun h ↦ by
    obtain ⟨r, hr⟩ := h (single 1 1)
    have h1 := congrArg (fun a ↦ a.coeff 1) hr
    rw [coeff_C_of_ne r one_ne_zero, coeff_single_same] at h1
    exact zero_ne_one h1

/-- `S`-algebra structure on `LeviCivita R` for any `S`-algebra `R`. -/
instance instAlgebra [CommSemiring S] [Semiring R] [Algebra S R] : Algebra S (LeviCivita R) where
  smul := (· • ·)
  algebraMap := C.comp (algebraMap S R)
  commutes' s a := by ext q; rw [RingHom.comp_apply, coeff_C_mul, coeff_mul_C, Algebra.commutes]
  smul_def' s a := by ext q; rw [RingHom.comp_apply, coeff_smul, coeff_C_mul, Algebra.smul_def]
@[simp, grind =] theorem algebraMap_apply [CommSemiring S] [Semiring R] [Algebra S R] (s : S) :
    algebraMap S (LeviCivita R) s = C (algebraMap S R s) := by rfl

/-- Bundled `S`-algebra isomorphism between `LeviCivita R` and
`TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
@[expose] def equivNovikovSeriesAlg [CommSemiring S] [Semiring R] [Algebra S R] :
    LeviCivita R ≃ₐ[S] TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ) where
  __ := equivNovikovSeries
  commutes' s := by simp [algebraMap_apply, C_apply]
/-- Definitional unfolding of `equivNovikovSeriesAlg`. -/
theorem equivNovikovSeriesAlg_def [CommSemiring S] [Semiring R] [Algebra S R]
    (a : LeviCivita R) : equivNovikovSeriesAlg (S := S) a = toNovikovSeries a := rfl
@[simp, grind =] theorem equivNovikovSeriesAlg_apply [CommSemiring S] [Semiring R] [Algebra S R]
    (a : LeviCivita R) : equivNovikovSeriesAlg (S := S) a = toNovikovSeries a := rfl
@[simp, grind =] theorem equivNovikovSeriesAlg_symm_apply [CommSemiring S] [Semiring R]
    [Algebra S R] (x : TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)) :
    (equivNovikovSeriesAlg (S := S)).symm x = ofNovikovSeries x := rfl
end Multiplication

section Field
variable {K : Type*} [Field K]

/-- Multiplicative inverse on `LeviCivita K` over a field `K`, transported from
`TauCeti.NovikovSeries.invOfInjective`. -/
instance instInv : Inv (LeviCivita K) where
  inv a := ofNovikovSeries (TauCeti.NovikovSeries.invOfInjective
    (Rat.cast_injective : Injective ((Rat.castHom ℝ : ℚ →+ ℝ) : ℚ → ℝ)) (toNovikovSeries a))

private theorem toNovikovSeries_inv (a : LeviCivita K) :
    toNovikovSeries a⁻¹ = TauCeti.NovikovSeries.invOfInjective
      (Rat.cast_injective : Injective ((Rat.castHom ℝ : ℚ →+ ℝ) : ℚ → ℝ)) (toNovikovSeries a) :=
  rfl

private theorem inv_zero_lc : (0 : LeviCivita K)⁻¹ = 0 :=
  toNovikovSeries_injective <| by
    rw [toNovikovSeries_inv, toNovikovSeries_zero]
    exact TauCeti.NovikovSeries.invOfInjective_zero _

private theorem mul_inv_cancel_lc {a : LeviCivita K} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  toNovikovSeries_injective <| by
    have ha' : toNovikovSeries a ≠ 0 :=
      fun h ↦ ha (toNovikovSeries_injective (h.trans toNovikovSeries_zero.symm))
    rw [toNovikovSeries_mul, toNovikovSeries_inv, toNovikovSeries_one]
    exact TauCeti.NovikovSeries.mul_invOfInjective_cancel _ ha'

private theorem cast_div_eq_single_zero (n : ℤ) (d : ℕ) :
    single 0 ((n : K) / (d : K)) = (n : LeviCivita K) * (d : LeviCivita K)⁻¹ := by
  have hnum : (n : LeviCivita K) = single 0 (n : K) := rfl
  have hden : (d : LeviCivita K) = single 0 (d : K) := rfl
  rw [div_eq_mul_inv, hnum, hden]
  by_cases h0 : (d : K) = 0
  · rw [h0, inv_zero, mul_zero, single_zero, inv_zero_lc, mul_zero]
  · have hs0 : (single 0 (d : K) : LeviCivita K) ≠ 0 := single_eq_zero_iff.not.mpr h0
    let u : (LeviCivita K)ˣ :=
      ⟨single 0 (d : K), (single 0 (d : K))⁻¹, mul_inv_cancel_lc hs0,
        (mul_comm (single 0 (d : K)) (single 0 (d : K))⁻¹).symm.trans (mul_inv_cancel_lc hs0)⟩
    have hmul : (u : LeviCivita K) * single 0 (d : K)⁻¹ = 1 := by
      change single 0 (d : K) * single 0 (d : K)⁻¹ = 1
      rw [single_mul_single, add_zero, mul_inv_cancel₀ h0, single_zero_one]
    have hinv : (single 0 (d : K)⁻¹ : LeviCivita K) = (single 0 (d : K))⁻¹ :=
      u.isUnit.mul_left_cancel (hmul.trans (mul_inv_cancel_lc hs0).symm)
    rw [← hinv, single_mul_single, add_zero]

/-- Global `Field` structure on `LeviCivita K` over any field `K`, transported from
`TauCeti.NovikovSeries.fieldOfInjective` while extending `instCommRing` definitionally with zero
typeclass diamonds. -/
instance instField : Field (LeviCivita K) :=
  { (inferInstance : CommRing (LeviCivita K)) with
    inv := Inv.inv
    inv_zero := by exact inv_zero_lc
    mul_inv_cancel := fun _ ha ↦ by exact mul_inv_cancel_lc ha
    nnqsmul := (· • ·)
    qsmul := (· • ·)
    nnqsmul_def := fun q a ↦ by
      ext p
      change (q • a).coeff p = (C (q : K) * a).coeff p
      rw [coeff_smul, coeff_C_mul, NNRat.smul_def]
    qsmul_def := fun q a ↦ by
      ext p
      change (q • a).coeff p = (C (q : K) * a).coeff p
      rw [coeff_smul, coeff_C_mul, Rat.smul_def]
    nnratCast_def := fun q ↦ by
      change single 0 (q : K) = (q.num : LeviCivita K) * (q.den : LeviCivita K)⁻¹
      rw [NNRat.cast_def]
      simpa using cast_div_eq_single_zero (K := K) (q.num : ℤ) q.den
    ratCast_def := fun q ↦ by
      change single 0 (q : K) = (q.num : LeviCivita K) * (q.den : LeviCivita K)⁻¹
      rw [Rat.cast_def]
      exact cast_div_eq_single_zero (K := K) q.num q.den }

/-- The underlying `CommRing` of `LeviCivita.instField` is definitionally `instCommRing`. -/
theorem instField_toCommRing :
    (instField (K := K)).toCommRing = (inferInstance : CommRing (LeviCivita K)) := rfl

@[simp, grind =] theorem inv_single (q : ℚ) (r : K) : (single q r)⁻¹ = single (-q) r⁻¹ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hs : (single q r : LeviCivita K) ≠ 0 := single_eq_zero_iff.not.mpr hr
    refine mul_left_cancel₀ hs ?_
    rw [mul_inv_cancel₀ hs, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hr, single_zero_one]
end Field

/-! ### 3. Infinitesimal `d`, rational powers, involution, functoriality, and Hahn bridge -/

section Infinitesimal
variable {R : Type*} [Semiring R]

/-- The fundamental positive infinitesimal `d = single 1 1` in `LeviCivita R`. -/
@[expose] def d : LeviCivita R := single 1 1
/-- Definitional unfolding `d = single 1 1`. -/
theorem d_def : (d : LeviCivita R) = single 1 1 := rfl
/-- The rational-exponent monomial `d^q = single q 1` in `LeviCivita R`. -/
@[expose] def dPow (q : ℚ) : LeviCivita R := single q 1
/-- Definitional unfolding `dPow q = single q 1`. -/
theorem dPow_def (q : ℚ) : (dPow q : LeviCivita R) = single q 1 := rfl

@[simp, grind =] theorem coeff_d (q : ℚ) : (d : LeviCivita R).coeff q = if q = 1 then 1 else 0 :=
  coeff_single 1 1 q
@[simp, grind =] theorem coeff_dPow (q p : ℚ) :
    (dPow q : LeviCivita R).coeff p = if p = q then 1 else 0 := coeff_single q 1 p
@[simp, grind =] theorem dPow_zero : (dPow 0 : LeviCivita R) = 1 := rfl
@[simp, grind =] theorem dPow_one : (dPow 1 : LeviCivita R) = d := rfl
@[simp, grind =] theorem dPow_add (p q : ℚ) : (dPow (p + q) : LeviCivita R) = dPow p * dPow q := by
  rw [dPow_def, dPow_def, dPow_def, single_mul_single, one_mul]
@[simp, grind =] theorem dPow_natCast (n : ℕ) : (dPow (n : ℚ) : LeviCivita R) = d ^ n := by
  rw [dPow_def, d_def, single_pow, nsmul_eq_mul, mul_one, one_pow]
@[simp, grind =] theorem coeff_dPow_mul (q₀ : ℚ) (a : LeviCivita R) (q : ℚ) :
    (dPow q₀ * a).coeff q = a.coeff (q - q₀) := by
  change (toNovikovSeries (single q₀ 1 * a)).coeff q = a.coeff (q - q₀)
  rw [toNovikovSeries_mul, toNovikovSeries_single, TauCeti.NovikovSeries.coeff_single_mul,
    one_mul, neg_add_eq_sub, coeff_toNovikovSeries]
@[simp, grind =] theorem coeff_mul_dPow (a : LeviCivita R) (q₀ q : ℚ) :
    (a * dPow q₀).coeff q = a.coeff (q - q₀) := by
  change (toNovikovSeries (a * single q₀ 1)).coeff q = a.coeff (q - q₀)
  rw [toNovikovSeries_mul, toNovikovSeries_single, TauCeti.NovikovSeries.coeff_mul_single,
    mul_one, coeff_toNovikovSeries]
end Infinitesimal

section InfinitesimalField
variable {K : Type*} [Field K]

@[simp, grind =] theorem dPow_neg (q : ℚ) : (dPow (-q) : LeviCivita K) = (dPow q)⁻¹ := by
  rw [dPow_def, dPow_def, inv_single, inv_one]
@[simp, grind =] theorem dPow_intCast (z : ℤ) : (dPow (z : ℚ) : LeviCivita K) = d ^ z := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, dPow_natCast]
  | negSucc n => rw [Int.cast_negSucc, zpow_negSucc, dPow_neg, dPow_natCast]
end InfinitesimalField

section Star
variable {R : Type*} [Semiring R] [StarRing R]

/-- Coefficientwise `Star` operation on `LeviCivita R`. -/
instance instStar : Star (LeviCivita R) where
  star a :=
    { coeff q := star (a.coeff q)
      isLeftFinite_support' := a.isLeftFinite_support'.subset fun q hq ha0 ↦
        hq (by change star (a.coeff q) = 0; rw [ha0, star_zero]) }
@[simp, grind =] theorem coeff_star (a : LeviCivita R) (q : ℚ) :
    (star a).coeff q = star (a.coeff q) := rfl
@[simp, grind =] theorem support_star (a : LeviCivita R) : (star a).support = a.support := by
  ext q; simp

/-- Coefficientwise `StarRing` structure on `LeviCivita R`. -/
instance instStarRing : StarRing (LeviCivita R) where
  star_involutive a := by ext q; exact star_star (a.coeff q)
  star_mul a b := by
    ext q
    let s := Finset.antidiagonal a.isPWO_support b.isPWO_support q
    have h1 : (star (a * b)).coeff q = ∑ p ∈ s, star (b.coeff p.2) * star (a.coeff p.1) := by
      rw [coeff_star, coeff_mul, star_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ star_mul _ _
    have h2 : (star b * star a).coeff q =
        ∑ p ∈ s.image Prod.swap, (star b).coeff p.1 * (star a).coeff p.2 := by
      refine coeff_mul_eq_sum (fun p hp ↦ ?_) fun u v huv hu hv ↦ ?_
      · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
        rw [Prod.fst_swap, Prod.snd_swap, add_comm]
        exact (Finset.mem_antidiagonal.mp hp').2.2
      · refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_antidiagonal.mpr ⟨?_, ?_, ?_⟩, rfl⟩
        · simpa using hv
        · simpa using hu
        · rwa [add_comm]
    rw [h1, h2, Finset.sum_image Prod.swap_injective.injOn]
    rfl
  star_add a b := by ext q; exact star_add (a.coeff q) (b.coeff q)

@[simp, grind =] theorem star_single (q : ℚ) (r : R) : star (single q r) = single q (star r) := by
  ext p; by_cases hp : p = q <;> simp [hp]
@[simp, grind =] theorem star_C (r : R) : star (C r) = C (star r) := star_single 0 r
@[simp, grind =] theorem star_d : star (d : LeviCivita R) = d := by
  rw [d_def, star_single, star_one]
@[simp, grind =] theorem star_dPow (q : ℚ) : star (dPow q : LeviCivita R) = dPow q := by
  rw [dPow_def, star_single, star_one]
end Star

section Functoriality
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Functorial coefficientwise ring homomorphism `LeviCivita R →+* LeviCivita S` induced by a ring
homomorphism `f : R →+* S`. -/
@[expose] def mapRingHom (f : R →+* S) : LeviCivita R →+* LeviCivita S where
  toFun a :=
    { coeff q := f (a.coeff q)
      isLeftFinite_support' :=
        a.isLeftFinite_support'.subset (Function.support_comp_subset f.map_zero a.coeff) }
  map_one' := by ext q; by_cases hq : q = 0 <;> simp [hq]
  map_mul' a b := by
    ext q
    let s := Finset.antidiagonal a.isPWO_support b.isPWO_support q
    change f ((a * b).coeff q) = _
    rw [coeff_mul, map_sum]
    symm
    refine (coeff_mul_eq_sum (s := s) (fun _ hp ↦ (Finset.mem_antidiagonal.mp hp).2.2)
      fun u v huv hu hv ↦ Finset.mem_antidiagonal.mpr
        ⟨fun ha0 ↦ hu (by simp [ha0]), fun hb0 ↦ hv (by simp [hb0]), huv⟩).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ (f.map_mul _ _).symm
  map_zero' := by ext; exact f.map_zero
  map_add' a b := by ext q; exact f.map_add (a.coeff q) (b.coeff q)

/-- Definitional unfolding of `mapRingHom` on coefficients. -/
theorem mapRingHom_def (f : R →+* S) (a : LeviCivita R) (q : ℚ) :
    (mapRingHom f a).coeff q = f (a.coeff q) := rfl
@[simp, grind =] theorem coeff_mapRingHom (f : R →+* S) (a : LeviCivita R) (q : ℚ) :
    (mapRingHom f a).coeff q = f (a.coeff q) := rfl
@[simp, grind =] theorem mapRingHom_id : mapRingHom (RingHom.id R) = RingHom.id (LeviCivita R) := by
  ext; rfl
/-- Functoriality of `mapRingHom` under composition of ring homomorphisms. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) :
    (mapRingHom g).comp (mapRingHom f) = mapRingHom (g.comp f) := by ext; rfl
@[simp, grind =] theorem mapRingHom_single (f : R →+* S) (q : ℚ) (r : R) :
    mapRingHom f (single q r) = single q (f r) := by ext p; by_cases hp : p = q <;> simp [hp]
@[simp, grind =] theorem mapRingHom_C (f : R →+* S) (r : R) : mapRingHom f (C r) = C (f r) :=
  mapRingHom_single f 0 r
@[simp, grind =] theorem mapRingHom_d (f : R →+* S) : mapRingHom f (d : LeviCivita R) = d := by
  rw [d_def, d_def, mapRingHom_single, map_one]
@[simp, grind =] theorem mapRingHom_dPow (f : R →+* S) (q : ℚ) :
    mapRingHom f (dPow q) = dPow q := by rw [dPow_def, dPow_def, mapRingHom_single, map_one]
/-- `mapRingHom f` is injective whenever `f` is injective. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Injective f) : Injective (mapRingHom f) :=
  fun _ _ hab ↦ LeviCivita.ext (funext fun q ↦ hf (congrArg (fun x ↦ x.coeff q) hab))
/-- When `f` is injective, `mapRingHom f` preserves supports. -/
theorem support_mapRingHom_of_injective {f : R →+* S} (hf : Injective f) (a : LeviCivita R) :
    (mapRingHom f a).support = a.support := by ext q; simp [map_eq_zero_iff f hf]
end Functoriality

section HahnBridge
variable {S R : Type*}

/-- Underlying rational-exponent Hahn series of a Levi-Civita series over `[Zero R]`. -/
@[expose] def toHahnSeriesZero [Zero R] (a : LeviCivita R) : HahnSeries ℚ R where
  coeff := a.coeff
  isPWO_support' := a.isPWO_support
@[simp, grind =] theorem coeff_toHahnSeriesZero [Zero R] (a : LeviCivita R) (q : ℚ) :
    (toHahnSeriesZero a).coeff q = a.coeff q := rfl
@[simp, grind =] theorem support_toHahnSeriesZero [Zero R] (a : LeviCivita R) :
    (toHahnSeriesZero a).support = a.support := rfl
private theorem toHahnSeriesZero_injective [Zero R] : Injective (toHahnSeriesZero (R := R)) :=
  fun _ _ h ↦ LeviCivita.ext (congrArg HahnSeries.coeff h)

/-- Canonical coefficient-preserving ring embedding `LeviCivita R →+* HahnSeries ℚ R`. -/
@[expose] def toHahnSeries [Semiring R] : LeviCivita R →+* HahnSeries ℚ R where
  toFun := toHahnSeriesZero
  map_one' := HahnSeries.ext <| funext fun q ↦ by simp [coeff_one, HahnSeries.coeff_one]
  map_mul' a b := HahnSeries.ext <| funext fun q ↦ by simp [coeff_mul, HahnSeries.coeff_mul]
  map_zero' := HahnSeries.ext rfl
  map_add' _ _ := HahnSeries.ext rfl
/-- Definitional unfolding of `toHahnSeries` on coefficients. -/
theorem toHahnSeries_def [Semiring R] (a : LeviCivita R) : (toHahnSeries a).coeff = a.coeff := rfl
@[simp, grind =] theorem coeff_toHahnSeries [Semiring R] (a : LeviCivita R) (q : ℚ) :
    (toHahnSeries a).coeff q = a.coeff q := rfl
@[simp, grind =] theorem support_toHahnSeries [Semiring R] (a : LeviCivita R) :
    (toHahnSeries a).support = a.support := rfl
@[simp, grind =] theorem toHahnSeries_single [Semiring R] (q : ℚ) (r : R) :
    toHahnSeries (single q r) = HahnSeries.single q r := by
  ext p; simp [coeff_single, HahnSeries.coeff_single]
@[simp, grind =] theorem toHahnSeries_C [Semiring R] (r : R) :
    toHahnSeries (C r) = HahnSeries.C r := toHahnSeries_single 0 r
@[simp, grind =] theorem toHahnSeries_d [Semiring R] :
    toHahnSeries (d : LeviCivita R) = HahnSeries.single 1 1 := toHahnSeries_single 1 1
@[simp, grind =] theorem toHahnSeries_dPow [Semiring R] (q : ℚ) :
    toHahnSeries (dPow q : LeviCivita R) = HahnSeries.single q 1 := toHahnSeries_single q 1
/-- The embedding `toHahnSeries : LeviCivita R →+* HahnSeries ℚ R` is injective. -/
theorem toHahnSeries_injective [Semiring R] : Injective (toHahnSeries (R := R)) :=
  fun _ _ hab ↦ LeviCivita.ext (funext fun q ↦ congrArg (fun x : HahnSeries ℚ R ↦ x.coeff q) hab)
/-- A Hahn series in `HahnSeries ℚ R` lies in the range of `toHahnSeries` if and only if its
support is left-finite. -/
theorem mem_range_toHahnSeries_iff [Semiring R] {x : HahnSeries ℚ R} :
    x ∈ Set.range (toHahnSeries (R := R)) ↔ PaperLib.Set.IsLeftFinite x.support :=
  ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLeftFinite_support, fun hx ↦ ⟨⟨x.coeff, hx⟩, HahnSeries.ext rfl⟩⟩

/-- Canonical `S`-algebra embedding `LeviCivita R →ₐ[S] HahnSeries ℚ R`. -/
@[expose] def toHahnSeriesAlg [CommSemiring S] [Semiring R] [Algebra S R] :
    LeviCivita R →ₐ[S] HahnSeries ℚ R where
  __ := toHahnSeries
  commutes' s := by
    rw [RingHom.toFun_eq_coe, algebraMap_apply, toHahnSeries_C, HahnSeries.algebraMap_apply]
/-- Definitional unfolding of `toHahnSeriesAlg`. -/
theorem toHahnSeriesAlg_def [CommSemiring S] [Semiring R] [Algebra S R] (a : LeviCivita R) :
    toHahnSeriesAlg (S := S) a = toHahnSeries a := rfl
@[simp, grind =] theorem coeff_toHahnSeriesAlg [CommSemiring S] [Semiring R] [Algebra S R]
    (a : LeviCivita R) (q : ℚ) : (toHahnSeriesAlg (S := S) a).coeff q = a.coeff q := rfl
@[simp, grind =] theorem toHahnSeriesAlg_single [CommSemiring S] [Semiring R] [Algebra S R]
    (q : ℚ) (r : R) : toHahnSeriesAlg (S := S) (single q r) = HahnSeries.single q r :=
  toHahnSeries_single q r
/-- `toHahnSeriesAlg` is injective. -/
theorem toHahnSeriesAlg_injective [CommSemiring S] [Semiring R] [Algebra S R] :
    Injective (toHahnSeriesAlg (S := S) (R := R)) := toHahnSeries_injective

/-- `LeviCivita R` has no zero divisors whenever `R` has no zero divisors. -/
instance instNoZeroDivisors [Semiring R] [NoZeroDivisors R] : NoZeroDivisors (LeviCivita R) :=
  toHahnSeries_injective.noZeroDivisors toHahnSeries (map_zero _) (map_mul _)
/-- `LeviCivita R` is an integral domain whenever `R` is an integral domain. -/
instance instIsDomain [CommRing R] [IsDomain R] : IsDomain (LeviCivita R) :=
  NoZeroDivisors.to_isDomain _
end HahnBridge

/-! ### 4. Valuation order `orderTop`, `ord`, `leadingCoeff`, and Shamseddine--Berz relations -/

section OrderTop
variable {R : Type*}

section Zero
variable [Zero R]

/-- Extended valuation order `orderTop a : WithTop ℚ` of a Levi-Civita series (`⊤` on `0`, and the
minimum of `a.support` on nonzero `a`). -/
@[expose] def orderTop (a : LeviCivita R) : WithTop ℚ := (toHahnSeriesZero a).orderTop
/-- Untopped valuation order `ord a : ℚ` of a Levi-Civita series (`0` on `0`, and the minimum of
`a.support` on nonzero `a`). -/
@[expose] def ord (a : LeviCivita R) : ℚ := (toHahnSeriesZero a).order
/-- Leading coefficient `a.coeff a.ord` of a Levi-Civita series (`0` on `0`). -/
@[expose] def leadingCoeff (a : LeviCivita R) : R := (toHahnSeriesZero a).leadingCoeff

private theorem toHahnSeriesZero_single (q : ℚ) (r : R) :
    toHahnSeriesZero (single q r) = HahnSeries.single q r := by
  ext p; simp [coeff_single, HahnSeries.coeff_single]

@[simp, grind =] theorem orderTop_zero : (0 : LeviCivita R).orderTop = ⊤ :=
  HahnSeries.orderTop_zero
@[simp, grind =] theorem orderTop_eq_top_iff {a : LeviCivita R} : a.orderTop = ⊤ ↔ a = 0 := by
  rw [orderTop, HahnSeries.orderTop_eq_top, ← toHahnSeriesZero_injective.eq_iff]; rfl
/-- `a.orderTop ≠ ⊤` if and only if `a ≠ 0`. -/
theorem orderTop_ne_top_iff {a : LeviCivita R} : a.orderTop ≠ ⊤ ↔ a ≠ 0 := orderTop_eq_top_iff.not
/-- For a nonzero Levi-Civita series `a`, `a.orderTop` is the coerced rational `a.ord`. -/
theorem orderTop_of_ne_zero {a : LeviCivita R} (ha : a ≠ 0) :
    a.orderTop = (a.ord : WithTop ℚ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero fun h ↦ ha (toHahnSeriesZero_injective h)).symm
@[simp, grind =] theorem ord_zero : (0 : LeviCivita R).ord = 0 := HahnSeries.order_zero
/-- For a nonzero Levi-Civita series `a`, `a.ord` lies in `a.support`. -/
theorem ord_mem_support {a : LeviCivita R} (ha : a ≠ 0) : a.ord ∈ a.support :=
  HahnSeries.coeff_order_eq_zero.not.mpr fun h ↦ ha (toHahnSeriesZero_injective h)
/-- Every exponent `q` with `a.coeff q ≠ 0` satisfies `a.ord ≤ q`. -/
theorem ord_le_of_coeff_ne_zero {a : LeviCivita R} {q : ℚ} (hq : a.coeff q ≠ 0) : a.ord ≤ q :=
  HahnSeries.order_le_of_coeff_ne_zero (x := toHahnSeriesZero a) hq
/-- Every exponent `q` with `a.coeff q ≠ 0` satisfies `a.orderTop ≤ q`. -/
theorem orderTop_le_of_coeff_ne_zero {a : LeviCivita R} {q : ℚ} (hq : a.coeff q ≠ 0) :
    a.orderTop ≤ q := HahnSeries.orderTop_le_of_coeff_ne_zero (x := toHahnSeriesZero a) hq
/-- Coefficients strictly below `a.orderTop` vanish. -/
theorem coeff_eq_zero_of_lt_orderTop {a : LeviCivita R} {q : ℚ}
    (hq : (q : WithTop ℚ) < a.orderTop) : a.coeff q = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (x := toHahnSeriesZero a) hq
/-- Coefficients strictly below `a.ord` vanish. -/
theorem coeff_eq_zero_of_lt_ord {a : LeviCivita R} {q : ℚ} (hq : q < a.ord) : a.coeff q = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (x := toHahnSeriesZero a) hq
/-- For `r : WithTop ℚ`, `r ≤ a.orderTop` if and only if `a.coeff q = 0` for all `q < r`. -/
theorem le_orderTop_iff_forall {a : LeviCivita R} {r : WithTop ℚ} :
    r ≤ a.orderTop ↔ ∀ q : ℚ, (q : WithTop ℚ) < r → a.coeff q = 0 :=
  HahnSeries.le_orderTop_iff_forall (x := toHahnSeriesZero a)
/-- The leading coefficient of `a` equals `a.coeff a.ord`. -/
theorem leadingCoeff_eq (a : LeviCivita R) : a.leadingCoeff = a.coeff a.ord :=
  HahnSeries.leadingCoeff_eq (x := toHahnSeriesZero a)

@[simp, grind =] theorem leadingCoeff_zero : (0 : LeviCivita R).leadingCoeff = 0 :=
  HahnSeries.leadingCoeff_zero
@[simp, grind =] theorem leadingCoeff_eq_zero_iff {a : LeviCivita R} :
    a.leadingCoeff = 0 ↔ a = 0 := by
  rw [leadingCoeff, HahnSeries.leadingCoeff_eq_zero, ← toHahnSeriesZero_injective.eq_iff]; rfl
@[simp, grind =] theorem orderTop_single {q : ℚ} {r : R} (hr : r ≠ 0) :
    (single q r).orderTop = q := by
  rw [orderTop, toHahnSeriesZero_single, HahnSeries.orderTop_single hr]
@[simp, grind =] theorem ord_single {q : ℚ} {r : R} (hr : r ≠ 0) : (single q r).ord = q := by
  rw [ord, toHahnSeriesZero_single, HahnSeries.order_single hr]
@[simp, grind =] theorem leadingCoeff_single (q : ℚ) (r : R) :
    (single q r).leadingCoeff = r := by
  rw [leadingCoeff, toHahnSeriesZero_single, HahnSeries.leadingCoeff_of_single]
end Zero

section SemiringOrder
variable [Semiring R]

/-- Compatibility `a.orderTop = (toHahnSeries a).orderTop`. -/
theorem orderTop_def (a : LeviCivita R) : a.orderTop = (toHahnSeries a).orderTop := rfl
/-- Compatibility `a.ord = (toHahnSeries a).order`. -/
theorem ord_def (a : LeviCivita R) : a.ord = (toHahnSeries a).order := rfl
/-- Compatibility `a.leadingCoeff = (toHahnSeries a).leadingCoeff`. -/
theorem leadingCoeff_def (a : LeviCivita R) : a.leadingCoeff = (toHahnSeries a).leadingCoeff := rfl

@[simp, grind =] theorem orderTop_C {r : R} (hr : r ≠ 0) : (C r).orderTop = 0 := orderTop_single hr
@[simp, grind =] theorem orderTop_one [Nontrivial R] : (1 : LeviCivita R).orderTop = 0 :=
  orderTop_single one_ne_zero
@[simp, grind =] theorem orderTop_d [Nontrivial R] : (d : LeviCivita R).orderTop = 1 :=
  orderTop_single one_ne_zero
@[simp, grind =] theorem orderTop_dPow [Nontrivial R] (q : ℚ) :
    (dPow q : LeviCivita R).orderTop = q := orderTop_single one_ne_zero
@[simp, grind =] theorem ord_d [Nontrivial R] : (d : LeviCivita R).ord = 1 :=
  ord_single one_ne_zero
@[simp, grind =] theorem ord_dPow [Nontrivial R] (q : ℚ) : (dPow q : LeviCivita R).ord = q :=
  ord_single one_ne_zero

/-- Ultrametric inequality `min a.orderTop b.orderTop ≤ (a + b).orderTop`. -/
theorem min_orderTop_le_orderTop_add (a b : LeviCivita R) :
    min a.orderTop b.orderTop ≤ (a + b).orderTop := by
  rw [orderTop_def, orderTop_def, orderTop_def, RingHom.map_add]
  exact HahnSeries.min_orderTop_le_orderTop_add
/-- Strict-dominance equality `(a + b).orderTop = a.orderTop` when `a.orderTop < b.orderTop`. -/
theorem orderTop_add_eq_left {a b : LeviCivita R} (h : a.orderTop < b.orderTop) :
    (a + b).orderTop = a.orderTop := by
  rw [orderTop_def, RingHom.map_add]; exact HahnSeries.orderTop_add_eq_left h
/-- Submultiplicative bound `a.orderTop + b.orderTop ≤ (a * b).orderTop`. -/
theorem orderTop_add_le_mul (a b : LeviCivita R) :
    a.orderTop + b.orderTop ≤ (a * b).orderTop := by
  rw [orderTop_def, orderTop_def, orderTop_def, RingHom.map_mul]
  exact HahnSeries.orderTop_add_le_mul

@[simp, grind =] theorem orderTop_mul [NoZeroDivisors R] (a b : LeviCivita R) :
    (a * b).orderTop = a.orderTop + b.orderTop := by
  rw [orderTop_def, orderTop_def, orderTop_def, RingHom.map_mul, HahnSeries.orderTop_mul]
@[simp, grind =] theorem leadingCoeff_mul [NoZeroDivisors R] (a b : LeviCivita R) :
    (a * b).leadingCoeff = a.leadingCoeff * b.leadingCoeff := by
  rw [leadingCoeff_def, leadingCoeff_def, leadingCoeff_def, RingHom.map_mul,
    HahnSeries.leadingCoeff_mul]
@[simp, grind =] theorem orderTop_pow [Nontrivial R] [NoZeroDivisors R] (a : LeviCivita R)
    (n : ℕ) : (a ^ n).orderTop = n • a.orderTop := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, orderTop_mul, ih, succ_nsmul]
@[simp, grind =] theorem ord_pow [NoZeroDivisors R] (a : LeviCivita R) (n : ℕ) :
    (a ^ n).ord = n • a.ord := by
  rw [ord_def, ord_def, RingHom.map_pow, HahnSeries.order_pow]

@[simp, grind =] theorem orderTop_star [StarRing R] (a : LeviCivita R) :
    (star a).orderTop = a.orderTop := by
  refine le_antisymm ?_ ?_
  · rw [le_orderTop_iff_forall]; intro q hq
    simpa using congrArg star (coeff_eq_zero_of_lt_orderTop (a := star a) hq)
  · rw [le_orderTop_iff_forall]; intro q hq
    rw [coeff_star, coeff_eq_zero_of_lt_orderTop hq, star_zero]

/-- An injective ring homomorphism `f : R →+* S` preserves `orderTop`. -/
theorem orderTop_mapRingHom {S : Type*} [Semiring S] {f : R →+* S} (hf : Injective f)
    (a : LeviCivita R) : (mapRingHom f a).orderTop = a.orderTop := by
  refine le_antisymm ?_ ?_
  · rw [le_orderTop_iff_forall]; intro q hq
    have h0 : f (a.coeff q) = 0 := coeff_eq_zero_of_lt_orderTop (a := mapRingHom f a) hq
    exact (map_eq_zero_iff f hf).mp h0
  · rw [le_orderTop_iff_forall]; intro q hq
    rw [coeff_mapRingHom, coeff_eq_zero_of_lt_orderTop hq, map_zero]
end SemiringOrder

section RingOrder
variable [Ring R]

@[simp, grind =] theorem orderTop_neg (a : LeviCivita R) : (-a).orderTop = a.orderTop := by
  rw [orderTop_def, orderTop_def, RingHom.map_neg, HahnSeries.orderTop_neg]
end RingOrder
end OrderTop

section FieldOrder
variable {K : Type*} [Field K]

/-- For a nonzero series `a : LeviCivita K`, `(a⁻¹).ord = -a.ord`. -/
theorem ord_inv {a : LeviCivita K} (ha : a ≠ 0) : (a⁻¹).ord = -a.ord := by
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hmul : (a * a⁻¹).orderTop = 0 := by rw [mul_inv_cancel₀ ha, orderTop_one]
  rw [orderTop_mul, orderTop_of_ne_zero ha, orderTop_of_ne_zero hinv, ← WithTop.coe_add,
    ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

/-- If `0 ≤ a.orderTop` and `a.coeff 0 ≠ 0`, then `(a⁻¹).orderTop = 0`. -/
theorem orderTop_inv_eq_zero_of_nonneg {a : LeviCivita K} (ha : 0 ≤ a.orderTop)
    (ha0 : a.coeff 0 ≠ 0) : (a⁻¹).orderTop = 0 := by
  have hne : a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero hne
  have hord0 : a.orderTop = 0 :=
    (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg (x := toHahnSeriesZero a) ha).mpr
      ha0
  have ha_ord : a.ord = 0 := WithTop.coe_injective ((orderTop_of_ne_zero hne).symm.trans hord0)
  rw [orderTop_of_ne_zero hinv, ord_inv hne, ha_ord, neg_zero, WithTop.coe_zero]

@[simp, grind =] theorem leadingCoeff_inv (a : LeviCivita K) :
    (a⁻¹).leadingCoeff = (a.leadingCoeff)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, leadingCoeff_zero, inv_zero]
  · have hla : a.leadingCoeff ≠ 0 := leadingCoeff_eq_zero_iff.not.mpr ha
    apply mul_left_cancel₀ hla
    rw [← leadingCoeff_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hla, one_def, leadingCoeff_single]
end FieldOrder

section EquivalenceRelations
variable {R : Type*} [Zero R]

/-- Shamseddine--Berz **equal-order equivalence** `a.orderTop = b.orderTop` on `LeviCivita R`. -/
@[expose] def OrderEquiv (a b : LeviCivita R) : Prop := a.orderTop = b.orderTop
/-- Definitional unfolding of `OrderEquiv`. -/
theorem orderEquiv_def (a b : LeviCivita R) : OrderEquiv a b = (a.orderTop = b.orderTop) := rfl
@[simp, grind =] theorem orderEquiv_iff {a b : LeviCivita R} :
    OrderEquiv a b ↔ a.orderTop = b.orderTop := Iff.rfl
/-- `OrderEquiv` is an equivalence relation on `LeviCivita R`. -/
theorem equivalence_orderEquiv : Equivalence (OrderEquiv (R := R)) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Shamseddine--Berz **asymptotic equivalence** (`a ~ b`): equal `orderTop` and equal
`leadingCoeff`. -/
@[expose] def AsymptoticEquiv (a b : LeviCivita R) : Prop :=
  a.orderTop = b.orderTop ∧ a.leadingCoeff = b.leadingCoeff
/-- Definitional unfolding of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_def (a b : LeviCivita R) :
    AsymptoticEquiv a b = (a.orderTop = b.orderTop ∧ a.leadingCoeff = b.leadingCoeff) := rfl
@[simp, grind =] theorem asymptoticEquiv_iff {a b : LeviCivita R} :
    AsymptoticEquiv a b ↔ a.orderTop = b.orderTop ∧ a.leadingCoeff = b.leadingCoeff := Iff.rfl
/-- `AsymptoticEquiv` is an equivalence relation on `LeviCivita R`. -/
theorem equivalence_asymptoticEquiv : Equivalence (AsymptoticEquiv (R := R)) :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

/-- Shamseddine--Berz **truncation equivalence** (`a =_r b`) up to rational cutoff `r : ℚ`. -/
@[expose] def TruncEquiv (r : ℚ) (a b : LeviCivita R) : Prop := ∀ q ≤ r, a.coeff q = b.coeff q
/-- Definitional unfolding of `TruncEquiv`. -/
theorem truncEquiv_def (r : ℚ) (a b : LeviCivita R) :
    TruncEquiv r a b = ∀ q ≤ r, a.coeff q = b.coeff q := rfl
@[grind =] theorem truncEquiv_iff {r : ℚ} {a b : LeviCivita R} :
    TruncEquiv r a b ↔ ∀ q ≤ r, a.coeff q = b.coeff q := Iff.rfl
/-- Monotonicity of `TruncEquiv` under decreasing the truncation level. -/
theorem TruncEquiv.mono {r₁ r₂ : ℚ} (hr : r₁ ≤ r₂) {a b : LeviCivita R}
    (h : TruncEquiv r₂ a b) : TruncEquiv r₁ a b := fun q hq ↦ h q (hq.trans hr)
/-- `TruncEquiv r` is an equivalence relation on `LeviCivita R` for every cutoff `r : ℚ`. -/
theorem equivalence_truncEquiv (r : ℚ) : Equivalence (TruncEquiv (R := R) r) :=
  ⟨fun _ _ _ ↦ rfl, fun h q hq ↦ (h q hq).symm, fun h₁ h₂ q hq ↦ (h₁ q hq).trans (h₂ q hq)⟩
end EquivalenceRelations

/-! ### 5. Magnitude predicates, valuation subring `atMostFiniteSubring`, and `constPart` -/

section MagnitudeAndValuationSubring

/-- A Levi-Civita series `a` is **infinitely small** if `0 < a.orderTop` (including `a = 0`). -/
@[expose] def IsInfinitelySmall {R : Type*} [Zero R] (a : LeviCivita R) : Prop := 0 < a.orderTop
/-- Definitional unfolding of `IsInfinitelySmall`. -/
theorem isInfinitelySmall_def {R : Type*} [Zero R] (a : LeviCivita R) :
    IsInfinitelySmall a = (0 < a.orderTop) := rfl
@[grind =] theorem isInfinitelySmall_iff {R : Type*} [Zero R] {a : LeviCivita R} :
    IsInfinitelySmall a ↔ 0 < a.orderTop := Iff.rfl
/-- Characterization of infinitely small series by vanishing coefficients at `q ≤ 0`. -/
theorem isInfinitelySmall_iff_forall_nonpos {R : Type*} [Zero R] {a : LeviCivita R} :
    IsInfinitelySmall a ↔ ∀ q ≤ 0, a.coeff q = 0 :=
  HahnSeries.zero_lt_orderTop_iff_coeff_eq_zero (x := toHahnSeriesZero a)

/-- A Levi-Civita series `a` is **infinitely large** if `a.orderTop < 0`. -/
@[expose] def IsInfinitelyLarge {R : Type*} [Zero R] (a : LeviCivita R) : Prop := a.orderTop < 0
/-- Definitional unfolding of `IsInfinitelyLarge`. -/
theorem isInfinitelyLarge_def {R : Type*} [Zero R] (a : LeviCivita R) :
    IsInfinitelyLarge a = (a.orderTop < 0) := rfl
@[grind =] theorem isInfinitelyLarge_iff {R : Type*} [Zero R] {a : LeviCivita R} :
    IsInfinitelyLarge a ↔ a.orderTop < 0 := Iff.rfl

/-- A Levi-Civita series `a` is **at most finite** (bounded in valuation) if `0 ≤ a.orderTop`. -/
@[expose] def IsAtMostFinite {R : Type*} [Zero R] (a : LeviCivita R) : Prop := 0 ≤ a.orderTop
/-- Definitional unfolding of `IsAtMostFinite`. -/
theorem isAtMostFinite_def {R : Type*} [Zero R] (a : LeviCivita R) :
    IsAtMostFinite a = (0 ≤ a.orderTop) := rfl
@[grind =] theorem isAtMostFinite_iff {R : Type*} [Zero R] {a : LeviCivita R} :
    IsAtMostFinite a ↔ 0 ≤ a.orderTop := Iff.rfl
/-- A Levi-Civita series is at most finite if and only if all of its strictly negative-exponent
coefficients vanish. -/
theorem isAtMostFinite_iff_forall_neg {R : Type*} [Zero R] {a : LeviCivita R} :
    IsAtMostFinite a ↔ ∀ q < 0, a.coeff q = 0 :=
  HahnSeries.zero_le_orderTop_iff_coeff_eq_zero (x := toHahnSeriesZero a)
/-- A Levi-Civita series is infinitely large if and only if it has a nonzero coefficient at some
strictly negative exponent. -/
theorem isInfinitelyLarge_iff_exists_neg {R : Type*} [Zero R] {a : LeviCivita R} :
    IsInfinitelyLarge a ↔ ∃ q < 0, a.coeff q ≠ 0 := by
  rw [IsInfinitelyLarge, ← not_le, ← isAtMostFinite_iff, isAtMostFinite_iff_forall_neg]
  push Not; rfl
/-- Every infinitely small series is at most finite. -/
theorem IsInfinitelySmall.isAtMostFinite {R : Type*} [Zero R] {a : LeviCivita R}
    (ha : IsInfinitelySmall a) : IsAtMostFinite a := ha.le

@[simp] theorem isInfinitelySmall_zero {R : Type*} [Zero R] :
    IsInfinitelySmall (0 : LeviCivita R) := by simp [IsInfinitelySmall]
@[simp] theorem isAtMostFinite_zero {R : Type*} [Zero R] :
    IsAtMostFinite (0 : LeviCivita R) := by simp [IsAtMostFinite]
@[simp] theorem isInfinitelySmall_d {R : Type*} [Semiring R] :
    IsInfinitelySmall (d : LeviCivita R) := by
  rw [isInfinitelySmall_iff_forall_nonpos]; intro q hq; rw [coeff_d, ite_eq_right (by linarith)]
@[simp] theorem isAtMostFinite_C {R : Type*} [Semiring R] (r : R) :
    IsAtMostFinite (C r) := by
  rw [isAtMostFinite_iff_forall_neg]; exact fun _ hq ↦ coeff_C_of_ne r hq.ne

/-- The valuation subring of at-most-finite Levi-Civita series (`0 ≤ a.orderTop`). -/
@[expose] def atMostFiniteSubring (R : Type*) [CommRing R] : Subring (LeviCivita R) where
  carrier := {a : LeviCivita R | IsAtMostFinite a}
  zero_mem' := isAtMostFinite_zero
  one_mem' := isAtMostFinite_C 1
  add_mem' {a b} ha hb := (le_min ha hb).trans (min_orderTop_le_orderTop_add a b)
  mul_mem' {a b} ha hb := (add_nonneg ha hb).trans (orderTop_add_le_mul a b)
  neg_mem' {a} ha := by change 0 ≤ (-a).orderTop; rwa [orderTop_neg]
/-- Carrier-set unfolding of `atMostFiniteSubring R`. -/
theorem atMostFiniteSubring_def (R : Type*) [CommRing R] :
    (atMostFiniteSubring R : Set (LeviCivita R)) = {a | IsAtMostFinite a} := rfl
@[simp, grind =] theorem mem_atMostFiniteSubring_iff {R : Type*} [CommRing R]
    {a : LeviCivita R} : a ∈ atMostFiniteSubring R ↔ IsAtMostFinite a := Iff.rfl

/-- The constant part `a.coeff 0` ("standard part" / residue projection) of a Levi-Civita series. -/
@[expose] def constPart {R : Type*} [Zero R] (a : LeviCivita R) : R := a.coeff 0
/-- Definitional unfolding of `constPart`. -/
theorem constPart_def {R : Type*} [Zero R] (a : LeviCivita R) : constPart a = a.coeff 0 := rfl
@[simp, grind =] theorem constPart_zero {R : Type*} [Zero R] :
    constPart (0 : LeviCivita R) = 0 := rfl
@[simp, grind =] theorem constPart_one {R : Type*} [Zero R] [One R] :
    constPart (1 : LeviCivita R) = 1 := coeff_single_same 0 1
@[simp, grind =] theorem constPart_C {R : Type*} [Semiring R] (r : R) : constPart (C r) = r :=
  coeff_C_zero r
@[simp, grind =] theorem constPart_d {R : Type*} [Semiring R] :
    constPart (d : LeviCivita R) = 0 := coeff_single_of_ne zero_ne_one 1
@[simp, grind =] theorem constPart_add {R : Type*} [AddZeroClass R] (a b : LeviCivita R) :
    constPart (a + b) = constPart a + constPart b := rfl

/-- `constPart` is multiplicative on at-most-finite Levi-Civita series. -/
theorem constPart_mul_of_isAtMostFinite {R : Type*} [Semiring R] {a b : LeviCivita R}
    (ha : IsAtMostFinite a) (hb : IsAtMostFinite b) :
    constPart (a * b) = constPart a * constPart b := by
  change (toHahnSeries (a * b)).coeff 0 = (toHahnSeries a).coeff 0 * (toHahnSeries b).coeff 0
  rw [RingHom.map_mul]; exact HahnSeries.coeff_zero_mul_of_nonneg ha hb

/-- Constant-part ring homomorphism `atMostFiniteSubring R →+* R` sending `a` to `a.coeff 0`. -/
@[expose] def constPartRingHom (R : Type*) [CommRing R] : atMostFiniteSubring R →+* R where
  toFun a := constPart (a : LeviCivita R)
  map_one' := constPart_one
  map_mul' a b := constPart_mul_of_isAtMostFinite a.2 b.2
  map_zero' := constPart_zero
  map_add' a b := constPart_add (a : LeviCivita R) (b : LeviCivita R)
/-- Definitional unfolding of `constPartRingHom`. -/
theorem constPartRingHom_def (R : Type*) [CommRing R] (a : atMostFiniteSubring R) :
    constPartRingHom R a = constPart (a : LeviCivita R) := rfl
@[simp, grind =] theorem constPartRingHom_apply {R : Type*} [CommRing R]
    (a : atMostFiniteSubring R) : constPartRingHom R a = constPart (a : LeviCivita R) := rfl
/-- `constPartRingHom R` is surjective, split by `r ↦ ⟨C r, isAtMostFinite_C r⟩`. -/
theorem constPartRingHom_surjective (R : Type*) [CommRing R] : Surjective (constPartRingHom R) :=
  fun r ↦ ⟨⟨C r, isAtMostFinite_C r⟩, constPart_C r⟩
end MagnitudeAndValuationSubring

/-! ### 6. Subfield hierarchy, Puiseux/polynomial embeddings, and strict separation -/

section PolynomialEmbedding
variable (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra embedding `R[X] →ₐ[R] LeviCivita R` evaluating `X` at `d`. -/
@[expose] def ofPolynomial : R[X] →ₐ[R] LeviCivita R := Polynomial.aeval (d : LeviCivita R)
/-- Definitional unfolding of `ofPolynomial`. -/
theorem ofPolynomial_def : ofPolynomial R = Polynomial.aeval (d : LeviCivita R) := rfl
@[simp, grind =] theorem ofPolynomial_X : ofPolynomial R Polynomial.X = d := Polynomial.aeval_X d
@[simp, grind =] theorem ofPolynomial_C (r : R) : ofPolynomial R (Polynomial.C r) = C r := by
  rw [ofPolynomial_def, Polynomial.aeval_C, algebraMap_apply, Algebra.algebraMap_self_apply]
@[simp, grind =] theorem ofPolynomial_monomial (n : ℕ) (r : R) :
    ofPolynomial R (Polynomial.monomial n r) = single (n : ℚ) r := by
  rw [ofPolynomial_def, Polynomial.aeval_monomial, algebraMap_apply, Algebra.algebraMap_self_apply,
    ← dPow_natCast (R := R) n, C_apply, dPow_def, single_mul_single, zero_add, mul_one]

@[simp, grind =] theorem coeff_ofPolynomial_natCast (p : R[X]) (n : ℕ) :
    (ofPolynomial R p).coeff (n : ℚ) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial m r =>
    rw [ofPolynomial_monomial, coeff_single, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · have hq : (n : ℚ) ≠ (m : ℚ) := Nat.cast_injective.ne (Ne.symm h)
      simp [h, hq]

/-- The polynomial embedding `ofPolynomial R : R[X] →ₐ[R] LeviCivita R` is injective over every
commutative semiring `R`. -/
theorem ofPolynomial_injective : Injective (ofPolynomial R) := fun p q hpq ↦ by
  ext n
  rw [← coeff_ofPolynomial_natCast R p n, hpq, coeff_ofPolynomial_natCast R q n]
end PolynomialEmbedding

section SubfieldHierarchy

/-- Canonical `K`-algebra embedding `LeviCivita K →ₐ[K] HahnSeries ℚ K` over a field `K` (for the
`powerSeriesAlgebra` instance used by `IntermediateField K (HahnSeries ℚ K)`). -/
@[expose] def toHahnFieldAlgHom (K : Type*) [Field K] : LeviCivita K →ₐ[K] HahnSeries ℚ K where
  __ := toHahnSeries (R := K)
  commutes' c := by
    rw [RingHom.toFun_eq_coe, algebraMap_apply, Algebra.algebraMap_self_apply, toHahnSeries_C,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      HahnSeries.ofPowerSeries_C]

/-- The **Levi-Civita intermediate field** inside `HahnSeries ℚ K`, consisting of rational-exponent
Hahn series with left-finite support (the `AlgHom.fieldRange` of `toHahnFieldAlgHom K`). -/
@[expose]
def leviCivitaIntermediateField (K : Type*) [Field K] : IntermediateField K (HahnSeries ℚ K) where
  carrier := {x : HahnSeries ℚ K | PaperLib.Set.IsLeftFinite x.support}
  mul_mem' {x y} hx hy := (hx.add hy).subset HahnSeries.support_mul_subset
  add_mem' {x y} hx hy := (hx.union hy).subset (HahnSeries.support_add_subset x y)
  algebraMap_mem' c := by
    change PaperLib.Set.IsLeftFinite (algebraMap K (HahnSeries ℚ K) c).support
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    exact (PaperLib.Set.isLeftFinite_singleton 0).subset HahnSeries.support_single_subset
  inv_mem' x hx := by
    let a : LeviCivita K := ⟨x.coeff, hx⟩
    have ha : toHahnSeries a = x := HahnSeries.ext rfl
    have hinv : toHahnSeries a⁻¹ = x⁻¹ := by
      rcases eq_or_ne x 0 with rfl | hx0
      · have ha0 : a = 0 := toHahnSeries_injective (ha.trans (RingHom.map_zero toHahnSeries).symm)
        rw [ha0, inv_zero, inv_zero, RingHom.map_zero]
      · have ha0 : a ≠ 0 := fun h ↦ hx0 (ha ▸ h ▸ RingHom.map_zero toHahnSeries)
        refine mul_left_cancel₀ hx0 ?_
        rw [← ha, ← RingHom.map_mul, mul_inv_cancel₀ ha0, RingHom.map_one, ha,
          mul_inv_cancel₀ hx0]
    exact hinv ▸ a⁻¹.isLeftFinite_support

/-- Carrier-set unfolding of `leviCivitaIntermediateField K`. -/
theorem leviCivitaIntermediateField_def (K : Type*) [Field K] :
    (leviCivitaIntermediateField K : Set (HahnSeries ℚ K)) =
      {x | PaperLib.Set.IsLeftFinite x.support} := rfl
@[simp, grind =] theorem mem_leviCivitaIntermediateField_iff {K : Type*} [Field K]
    {x : HahnSeries ℚ K} :
    x ∈ leviCivitaIntermediateField K ↔ PaperLib.Set.IsLeftFinite x.support := Iff.rfl

/-- `leviCivitaIntermediateField K` equals `(toHahnFieldAlgHom K).fieldRange`. -/
theorem leviCivitaIntermediateField_eq_fieldRange (K : Type*) [Field K] :
    leviCivitaIntermediateField K =
      AlgHom.fieldRange (K := K) (L := LeviCivita K) (L' := HahnSeries ℚ K)
        (toHahnFieldAlgHom K) := by
  ext x; exact mem_range_toHahnSeries_iff.symm

/-- Every Puiseux series over `K` has left-finite rational support, so
`TauCeti.puiseuxField K ≤ leviCivitaIntermediateField K`. -/
theorem puiseuxField_le_leviCivitaIntermediateField (K : Type*) [Field K] :
    TauCeti.puiseuxField K ≤ leviCivitaIntermediateField K := by
  intro x hx
  obtain ⟨n, f, rfl⟩ := TauCeti.mem_puiseuxField_iff.mp hx
  rw [mem_leviCivitaIntermediateField_iff]
  change PaperLib.Set.IsLeftFinite (LaurentSeries.ramifiedEmbedding K n f).support
  rw [LaurentSeries.support_ramifiedEmbedding]
  intro r
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · refine ((Set.finite_Icc f.order ⌈r * n⌉).image fun k : ℤ ↦ (k : ℚ) / n).subset ?_
    rintro _ ⟨⟨k, hk, rfl⟩, hlt⟩
    have hn : (0 : ℚ) < n := by exact_mod_cast n.pos
    have hkr : (k : ℚ) < r * n := (div_lt_iff₀ hn).mp hlt
    exact ⟨k, ⟨HahnSeries.order_le_of_coeff_ne_zero hk,
      Int.cast_le.mp (hkr.le.trans (Int.le_ceil _))⟩, rfl⟩

/-- Canonical `K`-algebra embedding `TauCeti.puiseuxField K →ₐ[K] LeviCivita K`. -/
@[expose] def ofPuiseux (K : Type*) [Field K] : TauCeti.puiseuxField K →ₐ[K] LeviCivita K where
  toFun x := ⟨(x : HahnSeries ℚ K).coeff, puiseuxField_le_leviCivitaIntermediateField K x.2⟩
  map_one' := toHahnSeries_injective <| by
    change ((1 : TauCeti.puiseuxField K) : HahnSeries ℚ K) = toHahnSeries 1
    rw [IntermediateField.coe_one, RingHom.map_one]
  map_mul' x y := toHahnSeries_injective <| by
    change ((x * y : TauCeti.puiseuxField K) : HahnSeries ℚ K) =
      toHahnSeries (⟨(x : HahnSeries ℚ K).coeff, _⟩ * ⟨(y : HahnSeries ℚ K).coeff, _⟩)
    rw [IntermediateField.coe_mul, RingHom.map_mul]; rfl
  map_zero' := toHahnSeries_injective <| by
    change ((0 : TauCeti.puiseuxField K) : HahnSeries ℚ K) = toHahnSeries 0
    rw [IntermediateField.coe_zero, RingHom.map_zero]
  map_add' x y := toHahnSeries_injective <| by
    change ((x + y : TauCeti.puiseuxField K) : HahnSeries ℚ K) =
      toHahnSeries (⟨(x : HahnSeries ℚ K).coeff, _⟩ + ⟨(y : HahnSeries ℚ K).coeff, _⟩)
    rw [IntermediateField.coe_add, RingHom.map_add]; rfl
  commutes' c := toHahnSeries_injective <| by
    change ((algebraMap K (TauCeti.puiseuxField K) c : TauCeti.puiseuxField K) : HahnSeries ℚ K) =
      toHahnFieldAlgHom K (algebraMap K (LeviCivita K) c)
    rw [AlgHom.commutes]; rfl

/-- Definitional unfolding of `ofPuiseux` on coefficients. -/
theorem ofPuiseux_def (K : Type*) [Field K] (x : TauCeti.puiseuxField K) (q : ℚ) :
    (ofPuiseux K x).coeff q = (x : HahnSeries ℚ K).coeff q := rfl
@[simp, grind =] theorem coeff_ofPuiseux {K : Type*} [Field K] (x : TauCeti.puiseuxField K)
    (q : ℚ) : (ofPuiseux K x).coeff q = (x : HahnSeries ℚ K).coeff q := rfl
@[simp, grind =] theorem toHahnSeries_ofPuiseux {K : Type*} [Field K]
    (x : TauCeti.puiseuxField K) : toHahnSeries (ofPuiseux K x) = (x : HahnSeries ℚ K) :=
  HahnSeries.ext rfl
/-- The Puiseux embedding `ofPuiseux K : TauCeti.puiseuxField K →ₐ[K] LeviCivita K` is injective. -/
theorem ofPuiseux_injective (K : Type*) [Field K] : Injective (ofPuiseux K) :=
  fun x y h ↦ Subtype.ext <| by rw [← toHahnSeries_ofPuiseux x, ← toHahnSeries_ofPuiseux y, h]
@[simp, grind =] theorem ofPuiseux_single {K : Type*} [Field K] (q : ℚ) (c : K) :
    ofPuiseux K (TauCeti.puiseuxField.single K q c) = single q c :=
  toHahnSeries_injective (by simp)
@[simp, grind =] theorem orderTop_ofPuiseux {K : Type*} [Field K] (x : TauCeti.puiseuxField K) :
    (ofPuiseux K x).orderTop = (x : HahnSeries ℚ K).orderTop := by
  rw [orderTop_def, toHahnSeries_ofPuiseux]

/-! ### 7. Concrete separation witnesses (`Puiseux < LeviCivita < HahnSeries ℚ K`) -/

private def sepPuiseuxExp (n : ℕ) : ℚ := (n : ℕ) + 1 / (n + 2 : ℕ)

private theorem den_sepPuiseuxExp (n : ℕ) : (sepPuiseuxExp n).den = n + 2 := by
  rw [sepPuiseuxExp, Rat.natCast_add_den, one_div, Rat.inv_natCast_den_of_pos (by omega)]

private theorem isLeftFinite_range_sepPuiseuxExp :
    PaperLib.Set.IsLeftFinite (Set.range sepPuiseuxExp) := by
  intro r
  refine ((Finset.range ⌈r⌉₊).finite_toSet.image sepPuiseuxExp).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hlt⟩
  have hle : (n : ℚ) ≤ sepPuiseuxExp n := by
    simp only [sepPuiseuxExp]
    have hpos : (0 : ℚ) ≤ 1 / (n + 2 : ℕ) := by positivity
    linarith
  exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr (hle.trans_lt hlt))), rfl⟩

/-- **Strict separation of Puiseux and Levi-Civita fields**: `TauCeti.puiseuxField K` is a strict
subfield of `leviCivitaIntermediateField K`, witnessed by the series supported on
`{(n : ℚ) + 1 / (n + 2 : ℚ) | n : ℕ}` with coefficient `1`. -/
theorem puiseuxField_lt_leviCivitaIntermediateField (K : Type*) [Field K] :
    TauCeti.puiseuxField K < leviCivitaIntermediateField K := by
  refine lt_of_le_of_ne (puiseuxField_le_leviCivitaIntermediateField K) fun hEq ↦ ?_
  let S : Set ℚ := Set.range sepPuiseuxExp
  have hsub : Function.support (S.indicator fun _ ↦ (1 : K)) ⊆ S := Set.support_indicator_subset
  let x : HahnSeries ℚ K :=
    { coeff := S.indicator fun _ ↦ 1
      isPWO_support' := (isLeftFinite_range_sepPuiseuxExp.subset hsub).isPWO }
  have hx_lc : x ∈ leviCivitaIntermediateField K := isLeftFinite_range_sepPuiseuxExp.subset hsub
  obtain ⟨N, hN⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp (hEq ▸ hx_lc)
  have hmem : sepPuiseuxExp N ∈ x.support := by
    have hS : sepPuiseuxExp N ∈ S := ⟨N, rfl⟩
    change S.indicator (fun _ ↦ (1 : K)) (sepPuiseuxExp N) ≠ 0
    rw [Set.indicator_of_mem hS]; exact one_ne_zero
  have hdvd : (N : ℕ) + 2 ∣ (N : ℕ) := den_sepPuiseuxExp N ▸ hN (sepPuiseuxExp N) hmem
  exact absurd (Nat.le_of_dvd N.pos hdvd) (by omega)

private def sepHahnExp (n : ℕ) : ℚ := 1 - 1 / (n + 1 : ℚ)

private theorem strictMono_sepHahnExp : StrictMono sepHahnExp := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [sepHahnExp]
  have h1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have h2 : (n : ℚ) + 1 < ((n + 1 : ℕ) : ℚ) + 1 := by push_cast; linarith
  linarith [one_div_lt_one_div_of_lt h1 h2]

private theorem isPWO_range_sepHahnExp : (Set.range sepHahnExp).IsPWO := by
  have huniv : PaperLib.Set.IsLeftFinite (Set.univ : Set ℕ) := fun r ↦
    (Set.finite_lt_nat r).subset fun _ hn ↦ hn.2
  rw [← Set.image_univ]
  exact huniv.isPWO.image_of_monotone strictMono_sepHahnExp.monotone

/-- **Strict separation of Levi-Civita and Hahn series fields**: `leviCivitaIntermediateField K`
is a proper subfield of `HahnSeries ℚ K`, witnessed by the well-ordered series supported on
`{1 - 1 / (n + 1 : ℚ) | n : ℕ}` with coefficient `1`. -/
theorem leviCivitaIntermediateField_lt_top (K : Type*) [Field K] :
    leviCivitaIntermediateField K < (⊤ : IntermediateField K (HahnSeries ℚ K)) := by
  refine lt_top_iff_ne_top.mpr fun hEq ↦ ?_
  let T : Set ℚ := Set.range sepHahnExp
  have hsub : Function.support (T.indicator fun _ ↦ (1 : K)) ⊆ T := Set.support_indicator_subset
  let y : HahnSeries ℚ K :=
    { coeff := T.indicator fun _ ↦ 1
      isPWO_support' := isPWO_range_sepHahnExp.mono hsub }
  have hy_lc : PaperLib.Set.IsLeftFinite y.support :=
    mem_leviCivitaIntermediateField_iff.mp (hEq.symm ▸ IntermediateField.mem_top)
  have hinf : {q ∈ y.support | q < 1}.Infinite := by
    refine Set.infinite_of_injective_forall_mem strictMono_sepHahnExp.injective fun n ↦ ⟨?_, ?_⟩
    · have hT : sepHahnExp n ∈ T := ⟨n, rfl⟩
      change T.indicator (fun _ ↦ (1 : K)) (sepHahnExp n) ≠ 0
      rw [Set.indicator_of_mem hT]; exact one_ne_zero
    · simp only [sepHahnExp]
      have hpos : (0 : ℚ) < 1 / (n + 1 : ℚ) := by positivity
      linarith
  exact hinf (hy_lc 1)

end SubfieldHierarchy

end LeviCivita

end PaperLib
