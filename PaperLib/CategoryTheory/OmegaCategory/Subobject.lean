module

public import PaperLib.CategoryTheory.OmegaCategory.Basic

/-!
# Closed Subobjects, Truncations, and Functors of Single-Sorted $\omega^+$-Categories

This module develops closed subsets, cellular and $n$-truncated subobjects, and structure-preserving
functors of Street's single-sorted $\omega^+$-categories (`CategoryTheory.StreetOmegaPlusCat`),
together with the functorial total-arrow bridge from Mathlib categories:
1. **Closed Subobjects, Cellular Coreflection, and $n$-Truncation**:
   Closed subsets `StreetOmegaPlusCat.IsSubClosed`, levelwise and full restricted
   $\omega^+$-categories (`StreetOmegaPlusCat.restrictLevel`, `StreetOmegaPlusCat.restrict`),
   the cellular locus `StreetOmegaPlusCat.CellSub` with its induced strict $\omega$-category
   `StreetOmegaPlusCat.cellSubCat`, and the $n$-truncation `StreetOmegaPlusCat.TruncSub n` with
   its induced strict $n$-category `StreetOmegaPlusCat.truncSubCat n`.
2. **$\omega^+$-Functors and the Mathlib Arrow Functor Bridge**:
   The levelwise functoriality predicate `CategoryTheory.IsOmegaPlusFunctor`, preservation of
   $n$-cells and finite-dimensional cells, promotions from discrete, $1$-categorical, and
   $2$-categorical functors, subtype inclusion, codomain restriction to closed subsets, automatic
   functoriality of set-theoretic inverses (`IsOmegaPlusFunctor.of_bijective_inv`), the bundled
   functor type `CategoryTheory.StreetOmegaPlusFunctor`, and the total-arrow functorial bridge
   (`IsOmegaPlusFunctor.mapArrow`, `StreetOmegaPlusFunctor.ofFunctor`).
3. **Non-Vacuity and Non-Tautology Witnesses**:
   Domain-authentic positive and negative witnesses for `StreetOmegaPlusCat.IsSubClosed` and
   `CategoryTheory.IsOmegaPlusFunctor` instantiated on `StreetOmegaPlusCat.withTopNat` and
   `StreetOmegaPlusCat.ofArrow ℕ`.

## Main declarations

- `CategoryTheory.StreetOmegaPlusCat.IsSubClosed`,
  `CategoryTheory.StreetOmegaPlusCat.restrictLevel`,
  `CategoryTheory.StreetOmegaPlusCat.restrict`
- `CategoryTheory.StreetOmegaPlusCat.CellSub`,
  `CategoryTheory.StreetOmegaPlusCat.cellSubCat`,
  `CategoryTheory.StreetOmegaPlusCat.instIsOmegaCatCellSub`
- `CategoryTheory.StreetOmegaPlusCat.TruncSub`,
  `CategoryTheory.StreetOmegaPlusCat.truncSubCat`,
  `CategoryTheory.StreetOmegaPlusCat.instIsStrictNCatTruncSub`,
  `CategoryTheory.StreetOmegaPlusCat.instIsOmegaCatTruncSub`
- `CategoryTheory.IsOmegaPlusFunctor`,
  `CategoryTheory.IsOmegaPlusFunctor.subtypeVal`,
  `CategoryTheory.IsOmegaPlusFunctor.codRestrict`,
  `CategoryTheory.IsOmegaPlusFunctor.of_bijective_inv`,
  `CategoryTheory.IsOmegaPlusFunctor.mapArrow`
- `CategoryTheory.StreetOmegaPlusFunctor`,
  `CategoryTheory.StreetOmegaPlusFunctor.levelFunctor`,
  `CategoryTheory.StreetOmegaPlusFunctor.ofFunctor`
-/

@[expose] public section

section ClosedSubobjects

namespace CategoryTheory

namespace StreetOmegaPlusCat

variable {C : Type*}

/-- Predicate asserting that a subset $S \subseteq C$ is closed under all level-$n$ sources,
targets, and defined partial compositions of `D : StreetOmegaPlusCat C`. -/
def IsSubClosed (D : StreetOmegaPlusCat C) (S : Set C) : Prop :=
  (∀ (n : ℕ) {x : C}, x ∈ S → D.src n x ∈ S) ∧
  (∀ (n : ℕ) {x : C}, x ∈ S → D.tgt n x ∈ S) ∧
  (∀ (n : ℕ) {a b : C}, a ∈ S → b ∈ S → ∀ (h : D.src n a = D.tgt n b), D.comp n a b h ∈ S)

/-- Unfolding characterization of `StreetOmegaPlusCat.IsSubClosed`. -/
@[grind =]
lemma isSubClosed_iff (D : StreetOmegaPlusCat C) (S : Set C) :
    D.IsSubClosed S ↔
      (∀ (n : ℕ) {x : C}, x ∈ S → D.src n x ∈ S) ∧
      (∀ (n : ℕ) {x : C}, x ∈ S → D.tgt n x ∈ S) ∧
      (∀ (n : ℕ) {a b : C}, a ∈ S → b ∈ S → ∀ (h : D.src n a = D.tgt n b),
        D.comp n a b h ∈ S) :=
  Iff.rfl

/-- The ambient carrier `Set.univ` is a closed subset of any single-sorted $\omega^+$-category. -/
lemma isSubClosed_univ (D : StreetOmegaPlusCat C) : D.IsSubClosed Set.univ :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- The intersection of two closed subsets of a single-sorted $\omega^+$-category is closed. -/
lemma IsSubClosed.inter {D : StreetOmegaPlusCat C} {S T : Set C}
    (hS : D.IsSubClosed S) (hT : D.IsSubClosed T) :
    D.IsSubClosed (S ∩ T) :=
  ⟨fun n _ hx ↦ ⟨hS.1 n hx.1, hT.1 n hx.2⟩,
   fun n _ hx ↦ ⟨hS.2.1 n hx.1, hT.2.1 n hx.2⟩,
   fun n _ _ ha hb h ↦ ⟨hS.2.2 n ha.1 hb.1 h, hT.2.2 n ha.2 hb.2 h⟩⟩

/-- Restricted single-sorted $1$-category structure at level `n` on a closed subset `S : Set C` of
`D : StreetOmegaPlusCat C`. -/
def restrictLevel (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) (n : ℕ) :
    StreetOneCat S where
  src x := ⟨D.src n x.1, hS.1 n x.2⟩
  tgt x := ⟨D.tgt n x.1, hS.2.1 n x.2⟩
  comp a b h := ⟨D.comp n a.1 b.1 (congrArg Subtype.val h), hS.2.2 n a.2 b.2 _⟩
  src_src a := Subtype.ext (D.src_src n a.1)
  tgt_src a := Subtype.ext (D.tgt_src n a.1)
  tgt_tgt a := Subtype.ext (D.tgt_tgt n a.1)
  src_tgt a := Subtype.ext (D.src_tgt n a.1)
  src_comp h := Subtype.ext (D.src_comp n (congrArg Subtype.val h))
  tgt_comp_eq h := Subtype.ext (D.tgt_comp_eq n (congrArg Subtype.val h))
  comp_right_id hv h := Subtype.ext (D.comp_right_id n (congrArg Subtype.val hv)
    (congrArg Subtype.val h))
  comp_left_id hu h := Subtype.ext (D.comp_left_id n (congrArg Subtype.val hu)
    (congrArg Subtype.val h))
  comp_assoc' hab hbc _ _ := Subtype.ext (D.comp_assoc' n (congrArg Subtype.val hab)
    (congrArg Subtype.val hbc) _ _)

/-- Unfolding equation for `StreetOmegaPlusCat.restrictLevel`. -/
lemma restrictLevel_def (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) (n : ℕ) :
    D.restrictLevel hS n =
      { src := fun x ↦ ⟨D.src n x.1, hS.1 n x.2⟩
        tgt := fun x ↦ ⟨D.tgt n x.1, hS.2.1 n x.2⟩
        comp := fun a b h ↦ ⟨D.comp n a.1 b.1 (congrArg Subtype.val h), hS.2.2 n a.2 b.2 _⟩
        src_src := (D.restrictLevel hS n).src_src
        tgt_src := (D.restrictLevel hS n).tgt_src
        tgt_tgt := (D.restrictLevel hS n).tgt_tgt
        src_tgt := (D.restrictLevel hS n).src_tgt
        src_comp := (D.restrictLevel hS n).src_comp
        tgt_comp_eq := (D.restrictLevel hS n).tgt_comp_eq
        comp_right_id := (D.restrictLevel hS n).comp_right_id
        comp_left_id := (D.restrictLevel hS n).comp_left_id
        comp_assoc' := (D.restrictLevel hS n).comp_assoc' } := rfl

/-- Underlying value of the source map in `D.restrictLevel hS n`. -/
@[simp, grind =]
lemma restrictLevel_src_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (x : S) :
    ((D.restrictLevel hS n).src x).1 = D.src n x.1 := rfl

/-- Underlying value of the target map in `D.restrictLevel hS n`. -/
@[simp, grind =]
lemma restrictLevel_tgt_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (x : S) :
    ((D.restrictLevel hS n).tgt x).1 = D.tgt n x.1 := rfl

/-- Underlying value of partial composition in `D.restrictLevel hS n`. -/
@[simp, grind =]
lemma restrictLevel_comp_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (a b : S) (h : (D.restrictLevel hS n).src a = (D.restrictLevel hS n).tgt b) :
    ((D.restrictLevel hS n).comp a b h).1 = D.comp n a.1 b.1 (congrArg Subtype.val h) := rfl

/-- For any pair of levels $m < n$, the restricted $1$-category structures on a closed subset `S`
satisfy `IsStreetTwoCat`. -/
lemma isStreetTwoCat_restrictLevel (D : StreetOmegaPlusCat C) {S : Set C}
    (hS : D.IsSubClosed S) {m n : ℕ} (hmn : m < n) :
    IsStreetTwoCat (D.restrictLevel hS m) (D.restrictLevel hS n) := by
  have h2 := D.twoCat hmn
  rw [isStreetTwoCat_iff]
  refine ⟨fun x hx ↦ ?_,
    fun a ↦ Subtype.ext (h2.src_low_src_high a.1),
    fun a ↦ Subtype.ext (h2.src_high_src_low a.1),
    fun a ↦ Subtype.ext (h2.tgt_low_tgt_high a.1),
    fun a ↦ Subtype.ext (h2.tgt_high_tgt_low a.1),
    fun a ↦ Subtype.ext (h2.src_low_tgt_high a.1),
    fun a ↦ Subtype.ext (h2.tgt_high_src_low a.1),
    fun a ↦ Subtype.ext (h2.tgt_low_src_high a.1),
    fun a ↦ Subtype.ext (h2.src_high_tgt_low a.1),
    ?_, ?_, ?_⟩
  · rw [StreetOneCat.isZeroCell_iff] at hx ⊢
    exact Subtype.ext (h2.isZeroCell_high_of_low
      ((StreetOneCat.isZeroCell_iff (D.level m) x.1).mpr (congrArg Subtype.val hx)))
  · intro a b h
    have hab : D.src m a.1 = D.tgt m b.1 := congrArg Subtype.val h
    have h' : D.src m (D.src n a.1) = D.tgt m (D.src n b.1) := by
      rw [D.src_low_src_high hmn, D.tgt_low_src_high hmn, hab]
    exact ⟨Subtype.ext h', Subtype.ext (D.src_high_comp_low hmn hab h')⟩
  · intro a b h
    have hab : D.src m a.1 = D.tgt m b.1 := congrArg Subtype.val h
    have h' : D.src m (D.tgt n a.1) = D.tgt m (D.tgt n b.1) := by
      rw [D.src_low_tgt_high hmn, D.tgt_low_tgt_high hmn, hab]
    exact ⟨Subtype.ext h', Subtype.ext (D.tgt_high_comp_low hmn hab h')⟩
  · intro a b c d hab hcd hac hbd
    have hab' : D.src n a.1 = D.tgt n b.1 := congrArg Subtype.val hab
    have hcd' : D.src n c.1 = D.tgt n d.1 := congrArg Subtype.val hcd
    have hac' : D.src m a.1 = D.tgt m c.1 := congrArg Subtype.val hac
    have hbd' : D.src m b.1 = D.tgt m d.1 := congrArg Subtype.val hbd
    have ho₀ : D.src m (D.comp n a.1 b.1 hab') = D.tgt m (D.comp n c.1 d.1 hcd') := by
      rw [D.src_low_comp_high hmn hab', D.tgt_low_comp_high hmn hcd', hac']
    have ho₁ : D.src n (D.comp m a.1 c.1 hac') = D.tgt n (D.comp m b.1 d.1 hbd') := by
      have hs : D.src m (D.src n a.1) = D.tgt m (D.src n c.1) := by
        rw [D.src_low_src_high hmn, D.tgt_low_src_high hmn, hac']
      have ht : D.src m (D.tgt n b.1) = D.tgt m (D.tgt n d.1) := by
        rw [D.src_low_tgt_high hmn, D.tgt_low_tgt_high hmn, hbd']
      rw [D.src_high_comp_low hmn hac' hs, D.tgt_high_comp_low hmn hbd' ht]
      exact D.comp_congr_cells hab' hcd' hs ht
    exact ⟨Subtype.ext ho₀, Subtype.ext ho₁,
      Subtype.ext (D.interchange hmn hab' hcd' hac' hbd' ho₀ ho₁)⟩

/-- Restricted single-sorted $\omega^+$-category on a closed subset `S : Set C`. -/
def restrict (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) :
    StreetOmegaPlusCat S where
  level := D.restrictLevel hS
  twoCat {_ _} hmn := D.isStreetTwoCat_restrictLevel hS hmn

/-- Unfolding equation for `StreetOmegaPlusCat.restrict`. -/
lemma restrict_def (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) :
    D.restrict hS =
      { level := D.restrictLevel hS
        twoCat := fun {_ _} hmn ↦ D.isStreetTwoCat_restrictLevel hS hmn } := rfl

/-- Level-`n` single-sorted $1$-category of `D.restrict hS`. -/
@[simp, grind =]
lemma restrict_level (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) (n : ℕ) :
    (D.restrict hS).level n = D.restrictLevel hS n := rfl

/-- Underlying value of the level-`n` source in `D.restrict hS`. -/
@[simp, grind =]
lemma restrict_src_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (x : S) :
    ((D.restrict hS).src n x).1 = D.src n x.1 := rfl

/-- Underlying value of the level-`n` target in `D.restrict hS`. -/
@[simp, grind =]
lemma restrict_tgt_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (x : S) :
    ((D.restrict hS).tgt n x).1 = D.tgt n x.1 := rfl

/-- Underlying value of partial level-`n` composition in `D.restrict hS`. -/
@[simp, grind =]
lemma restrict_comp_val (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (a b : S) (h : (D.restrict hS).src n a = (D.restrict hS).tgt n b) :
    ((D.restrict hS).comp n a b h).1 = D.comp n a.1 b.1 (congrArg Subtype.val h) := rfl

/-- On a closed subset `S`, being an $n$-cell of `D.restrict hS` is equivalent to being an $n$-cell
of `D`. -/
@[grind =]
lemma restrict_isNCell_iff (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S)
    (n : ℕ) (x : S) :
    (D.restrict hS).IsNCell n x ↔ D.IsNCell n x.1 :=
  Subtype.ext_iff

/-- On a closed subset `S`, being a finite-dimensional cell of `D.restrict hS` is equivalent to
being a finite-dimensional cell of `D`. -/
@[grind =]
lemma restrict_isCell_iff (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) (x : S) :
    (D.restrict hS).IsCell x ↔ D.IsCell x.1 :=
  exists_congr fun n ↦ D.restrict_isNCell_iff hS n x

/-- Carrier subtype of finite-dimensional cells $\mathrm{Cell}(C)$ of a single-sorted
$\omega^+$-category `D`. -/
def CellSub (D : StreetOmegaPlusCat C) : Type _ :=
  { x : C // D.IsCell x }

/-- Unfolding equation for `StreetOmegaPlusCat.CellSub`. -/
lemma cellSub_def (D : StreetOmegaPlusCat C) :
    D.CellSub = { x : C // D.IsCell x } := rfl

/-- Carrier subtype of $n$-cells $|C|_n$ ($n$-categorical truncation) of a single-sorted
$\omega^+$-category `D`. -/
def TruncSub (D : StreetOmegaPlusCat C) (n : ℕ) : Type _ :=
  { x : C // D.IsNCell n x }

/-- Unfolding equation for `StreetOmegaPlusCat.TruncSub`. -/
lemma truncSub_def (D : StreetOmegaPlusCat C) (n : ℕ) :
    D.TruncSub n = { x : C // D.IsNCell n x } := rfl

/-- The cellular locus `{ x : C | D.IsCell x }` is a closed subset of `D`. -/
lemma isSubClosed_isCell (D : StreetOmegaPlusCat C) :
    D.IsSubClosed { x : C | D.IsCell x } :=
  ⟨fun k x _ ↦ D.isCell_src k x, fun k x _ ↦ D.isCell_tgt k x,
    fun k _ _ ha hb h ↦ D.isCell_comp k ha hb h⟩

/-- The subset `{ x : C | D.IsNCell n x }` of $n$-cells is a closed subset of `D`. -/
lemma isSubClosed_isNCell (D : StreetOmegaPlusCat C) (n : ℕ) :
    D.IsSubClosed { x : C | D.IsNCell n x } :=
  ⟨fun k _ hx ↦ D.isNCell_src k hx, fun k _ hx ↦ D.isNCell_tgt k hx,
    fun k _ _ ha hb h ↦ D.isNCell_comp k ha hb h⟩

/-- Induced single-sorted $\omega^+$-category on `D.CellSub`, the maximal cellular
sub-$\omega$-category $\mathrm{Cell}(D)$ of `D`. -/
def cellSubCat (D : StreetOmegaPlusCat C) : StreetOmegaPlusCat D.CellSub :=
  D.restrict D.isSubClosed_isCell

/-- Unfolding equation for `StreetOmegaPlusCat.cellSubCat`. -/
lemma cellSubCat_def (D : StreetOmegaPlusCat C) :
    D.cellSubCat = D.restrict D.isSubClosed_isCell := rfl

/-- Underlying value of the level-`n` source in `D.cellSubCat`. -/
@[simp, grind =]
lemma cellSubCat_src_val (D : StreetOmegaPlusCat C) (n : ℕ) (x : D.CellSub) :
    (D.cellSubCat.src n x).1 = D.src n x.1 := rfl

/-- Underlying value of the level-`n` target in `D.cellSubCat`. -/
@[simp, grind =]
lemma cellSubCat_tgt_val (D : StreetOmegaPlusCat C) (n : ℕ) (x : D.CellSub) :
    (D.cellSubCat.tgt n x).1 = D.tgt n x.1 := rfl

/-- Underlying value of partial level-`n` composition in `D.cellSubCat`. -/
@[simp, grind =]
lemma cellSubCat_comp_val (D : StreetOmegaPlusCat C) (n : ℕ) (a b : D.CellSub)
    (h : D.cellSubCat.src n a = D.cellSubCat.tgt n b) :
    (D.cellSubCat.comp n a b h).1 = D.comp n a.1 b.1 (congrArg Subtype.val h) := rfl

/-- An element of `D.CellSub` is an $n$-cell of `D.cellSubCat` if and only if its underlying
element is an $n$-cell of `D`. -/
@[grind =]
lemma cellSubCat_isNCell_iff (D : StreetOmegaPlusCat C) (n : ℕ) (x : D.CellSub) :
    D.cellSubCat.IsNCell n x ↔ D.IsNCell n x.1 :=
  Subtype.ext_iff

/-- `D.cellSubCat` is a strict $\omega$-category. -/
instance instIsOmegaCatCellSub (D : StreetOmegaPlusCat C) : IsOmegaCat D.cellSubCat where
  isCell x := by
    rcases x.2 with ⟨n, hn⟩
    exact ⟨n, Subtype.ext hn⟩

/-- Induced single-sorted $\omega^+$-category on `D.TruncSub n`, the $n$-categorical truncation
$|D|_n$ of `D`. -/
def truncSubCat (D : StreetOmegaPlusCat C) (n : ℕ) : StreetOmegaPlusCat (D.TruncSub n) :=
  D.restrict (D.isSubClosed_isNCell n)

/-- Unfolding equation for `StreetOmegaPlusCat.truncSubCat`. -/
lemma truncSubCat_def (D : StreetOmegaPlusCat C) (n : ℕ) :
    D.truncSubCat n = D.restrict (D.isSubClosed_isNCell n) := rfl

/-- Underlying value of the level-`k` source in `D.truncSubCat n`. -/
@[simp, grind =]
lemma truncSubCat_src_val (D : StreetOmegaPlusCat C) (n k : ℕ) (x : D.TruncSub n) :
    ((D.truncSubCat n).src k x).1 = D.src k x.1 := rfl

/-- Underlying value of the level-`k` target in `D.truncSubCat n`. -/
@[simp, grind =]
lemma truncSubCat_tgt_val (D : StreetOmegaPlusCat C) (n k : ℕ) (x : D.TruncSub n) :
    ((D.truncSubCat n).tgt k x).1 = D.tgt k x.1 := rfl

/-- Underlying value of partial level-`k` composition in `D.truncSubCat n`. -/
@[simp, grind =]
lemma truncSubCat_comp_val (D : StreetOmegaPlusCat C) (n k : ℕ) (a b : D.TruncSub n)
    (h : (D.truncSubCat n).src k a = (D.truncSubCat n).tgt k b) :
    ((D.truncSubCat n).comp k a b h).1 = D.comp k a.1 b.1 (congrArg Subtype.val h) := rfl

/-- An element of `D.TruncSub n` is a $k$-cell of `D.truncSubCat n` if and only if its underlying
element is a $k$-cell of `D`. -/
@[grind =]
lemma truncSubCat_isNCell_iff (D : StreetOmegaPlusCat C) (n k : ℕ) (x : D.TruncSub n) :
    (D.truncSubCat n).IsNCell k x ↔ D.IsNCell k x.1 :=
  Subtype.ext_iff

/-- `D.truncSubCat n` is a strict $n$-category. -/
instance instIsStrictNCatTruncSub (D : StreetOmegaPlusCat C) (n : ℕ) :
    IsStrictNCat n (D.truncSubCat n) where
  isNCell x := Subtype.ext x.2

/-- `D.truncSubCat n` is a cellular strict $\omega$-category. -/
instance instIsOmegaCatTruncSub (D : StreetOmegaPlusCat C) (n : ℕ) :
    IsOmegaCat (D.truncSubCat n) :=
  (instIsStrictNCatTruncSub D n).isOmegaCat

end StreetOmegaPlusCat

end CategoryTheory

end ClosedSubobjects

section OmegaPlusFunctors

namespace CategoryTheory

/-- Predicate asserting that `f : C → E` is an $\omega^+$-functor from `D₁` to `D₂`, i.e., `f` is a
single-sorted $1$-functor at every level $n \in \mathbb{N}$. -/
def IsOmegaPlusFunctor {C E : Type*} (D₁ : StreetOmegaPlusCat C) (D₂ : StreetOmegaPlusCat E)
    (f : C → E) : Prop :=
  ∀ n : ℕ, IsStreetOneFunctor (D₁.level n) (D₂.level n) f

/-- Unfolding characterization of `IsOmegaPlusFunctor`. -/
@[grind =]
lemma isOmegaPlusFunctor_iff {C E : Type*} (D₁ : StreetOmegaPlusCat C) (D₂ : StreetOmegaPlusCat E)
    (f : C → E) :
    IsOmegaPlusFunctor D₁ D₂ f ↔ ∀ n : ℕ, IsStreetOneFunctor (D₁.level n) (D₂.level n) f :=
  Iff.rfl

namespace IsOmegaPlusFunctor

variable {C E F : Type*} {D₁ : StreetOmegaPlusCat C} {D₂ : StreetOmegaPlusCat E}
  {D₃ : StreetOmegaPlusCat F} {f : C → E} {g : E → F}

/-- An $\omega^+$-functor preserves $n$-sources: $f(s_n(x)) = s_n(f(x))$. -/
lemma map_src (hf : IsOmegaPlusFunctor D₁ D₂ f) (n : ℕ) (x : C) :
    f (D₁.src n x) = D₂.src n (f x) :=
  (hf n).map_src x

/-- An $\omega^+$-functor preserves $n$-targets: $f(t_n(x)) = t_n(f(x))$. -/
lemma map_tgt (hf : IsOmegaPlusFunctor D₁ D₂ f) (n : ℕ) (x : C) :
    f (D₁.tgt n x) = D₂.tgt n (f x) :=
  (hf n).map_tgt x

/-- An $\omega^+$-functor preserves level-$n$ composability and partial $n$-composites. -/
lemma exists_map_comp (hf : IsOmegaPlusFunctor D₁ D₂ f) (n : ℕ) {a b : C}
    (h : D₁.src n a = D₁.tgt n b) :
    ∃ h' : D₂.src n (f a) = D₂.tgt n (f b),
      f (D₁.comp n a b h) = D₂.comp n (f a) (f b) h' :=
  (hf n).exists_map_comp h

/-- An $\omega^+$-functor preserves partial $n$-composites for any target composability witness. -/
lemma map_comp (hf : IsOmegaPlusFunctor D₁ D₂ f) (n : ℕ) {a b : C}
    (h : D₁.src n a = D₁.tgt n b) (h' : D₂.src n (f a) = D₂.tgt n (f b)) :
    f (D₁.comp n a b h) = D₂.comp n (f a) (f b) h' :=
  (hf n).map_comp h h'

/-- An $\omega^+$-functor maps $n$-cells to $n$-cells. -/
lemma map_isNCell (hf : IsOmegaPlusFunctor D₁ D₂ f) {n : ℕ} {x : C} (hx : D₁.IsNCell n x) :
    D₂.IsNCell n (f x) := by
  rw [StreetOmegaPlusCat.isNCell_iff_isZeroCell] at hx ⊢
  exact (hf n).map_isZeroCell hx

/-- An $\omega^+$-functor maps finite-dimensional cells to finite-dimensional cells. -/
lemma map_isCell (hf : IsOmegaPlusFunctor D₁ D₂ f) {x : C} (hx : D₁.IsCell x) :
    D₂.IsCell (f x) := by
  rcases hx with ⟨n, hn⟩
  exact ⟨n, hf.map_isNCell hn⟩

/-- The identity map on `C` is an $\omega^+$-functor. -/
lemma id (D₁ : StreetOmegaPlusCat C) : IsOmegaPlusFunctor D₁ D₁ _root_.id :=
  fun n ↦ IsStreetOneFunctor.id (D₁.level n)

/-- Composition of $\omega^+$-functors is an $\omega^+$-functor. -/
lemma comp (hf : IsOmegaPlusFunctor D₁ D₂ f) (hg : IsOmegaPlusFunctor D₂ D₃ g) :
    IsOmegaPlusFunctor D₁ D₃ (g ∘ f) :=
  fun n ↦ (hf n).comp (hg n)

/-- Every map between discrete $\omega^+$-categories is an $\omega^+$-functor. -/
lemma of_discrete (f : C → E) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.discrete C) (StreetOmegaPlusCat.discrete E) f :=
  fun _ ↦ (isStreetOneFunctor_iff _ _ _).mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg f h, rfl⟩⟩

/-- Promote a single-sorted $1$-functor `f` to an $\omega^+$-functor between `ofOneCat`
promotions. -/
lemma ofOneCat {L₁ : StreetOneCat C} {L₂ : StreetOneCat E} {f : C → E}
    (hf : IsStreetOneFunctor L₁ L₂ f) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.ofOneCat L₁) (StreetOmegaPlusCat.ofOneCat L₂) f
  | 0 => hf
  | _ + 1 => (isStreetOneFunctor_iff _ _ _).mpr
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg f h, rfl⟩⟩

/-- Promote compatible level-$0$ and level-$1$ single-sorted $1$-functors to an $\omega^+$-functor
between `ofTwoCat` promotions. -/
lemma ofTwoCat {A₀ A₁ : StreetOneCat C} {B₀ B₁ : StreetOneCat E}
    (hA : IsStreetTwoCat A₀ A₁) (hB : IsStreetTwoCat B₀ B₁) {f : C → E}
    (hf₀ : IsStreetOneFunctor A₀ B₀ f) (hf₁ : IsStreetOneFunctor A₁ B₁ f) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.ofTwoCat hA) (StreetOmegaPlusCat.ofTwoCat hB) f
  | 0 => hf₀
  | 1 => hf₁
  | _ + 2 => (isStreetOneFunctor_iff _ _ _).mpr
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg f h, rfl⟩⟩

/-- Subtype inclusion from a closed subset `D.restrict hS` into `D` is an $\omega^+$-functor. -/
lemma subtypeVal (D : StreetOmegaPlusCat C) {S : Set C} (hS : D.IsSubClosed S) :
    IsOmegaPlusFunctor (D.restrict hS) D Subtype.val :=
  fun _ ↦ (isStreetOneFunctor_iff _ _ _).mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg Subtype.val h, rfl⟩⟩

/-- An $\omega^+$-functor `f : C → E` whose image lies in a closed subset `S ⊆ E` factors as an
$\omega^+$-functor into `D₂.restrict hS`. -/
lemma codRestrict (hf : IsOmegaPlusFunctor D₁ D₂ f) {S : Set E} (hS : D₂.IsSubClosed S)
    (hmem : ∀ x : C, f x ∈ S) :
    IsOmegaPlusFunctor D₁ (D₂.restrict hS) (fun x ↦ ⟨f x, hmem x⟩) := by
  intro n
  rw [isStreetOneFunctor_iff]
  refine ⟨fun x ↦ Subtype.ext (hf.map_src n x),
    fun x ↦ Subtype.ext (hf.map_tgt n x), fun a b h ↦ ?_⟩
  obtain ⟨h', heq⟩ := hf.exists_map_comp n h
  exact ⟨Subtype.ext h', Subtype.ext heq⟩

/-- The set-theoretic inverse of a bijective $\omega^+$-functor is automatically an
$\omega^+$-functor. -/
lemma of_bijective_inv {f : C → E} {g : E → C} (hg : IsOmegaPlusFunctor D₂ D₁ g)
    (hfg : ∀ x : C, g (f x) = x) (hgf : ∀ y : E, f (g y) = y) :
    IsOmegaPlusFunctor D₁ D₂ f := by
  have hinj : Function.Injective g := fun y₁ y₂ h ↦ by rw [← hgf y₁, ← hgf y₂, h]
  intro n
  let L₁ := D₁.level n
  let L₂ := D₂.level n
  have hg_n : IsStreetOneFunctor L₂ L₁ g := hg n
  have hsrc : ∀ x : C, f (L₁.src x) = L₂.src (f x) := fun x ↦ hinj (by
    rw [hfg, hg_n.map_src (f x), hfg])
  have htgt : ∀ x : C, f (L₁.tgt x) = L₂.tgt (f x) := fun x ↦ hinj (by
    rw [hfg, hg_n.map_tgt (f x), hfg])
  rw [isStreetOneFunctor_iff]
  refine ⟨hsrc, htgt, fun a b h ↦ ?_⟩
  have h' : L₂.src (f a) = L₂.tgt (f b) := by
    rw [← hsrc a, ← htgt b, h]
  refine ⟨h', hinj ?_⟩
  have h'' : L₁.src (g (f a)) = L₁.tgt (g (f b)) := by
    rw [hfg a, hfg b]
    exact h
  rw [hfg, hg_n.map_comp h' h'']
  exact StreetOneCat.comp_congr_cells (hfg a).symm (hfg b).symm h h''

/-- Every Mathlib functor `F : C ⥤ D` induces an $\omega^+$-functor between
`StreetOmegaPlusCat.ofArrow C` and `StreetOmegaPlusCat.ofArrow D` via `F.mapArrow.obj`. -/
lemma mapArrow {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.ofArrow C) (StreetOmegaPlusCat.ofArrow D)
      F.mapArrow.obj :=
  IsOmegaPlusFunctor.ofOneCat (IsStreetOneFunctor.mapArrow F)

end IsOmegaPlusFunctor

/-- Bundled $\omega^+$-functor between single-sorted $\omega^+$-categories `D₁` and `D₂`. -/
@[ext]
structure StreetOmegaPlusFunctor {C E : Type*} (D₁ : StreetOmegaPlusCat C)
    (D₂ : StreetOmegaPlusCat E) where
  /-- Underlying function between cells. -/
  toFun : C → E
  /-- Preservation of $n$-sources: $f(s_n(x)) = s_n(f(x))$. -/
  map_src' : ∀ (n : ℕ) (x : C), toFun (D₁.src n x) = D₂.src n (toFun x)
  /-- Preservation of $n$-targets: $f(t_n(x)) = t_n(f(x))$. -/
  map_tgt' : ∀ (n : ℕ) (x : C), toFun (D₁.tgt n x) = D₂.tgt n (toFun x)
  /-- Preservation of partial $n$-composites. -/
  map_comp' : ∀ (n : ℕ) {a b : C} (h : D₁.src n a = D₁.tgt n b)
    (h' : D₂.src n (toFun a) = D₂.tgt n (toFun b)),
    toFun (D₁.comp n a b h) = D₂.comp n (toFun a) (toFun b) h'

namespace StreetOmegaPlusFunctor

variable {C E F : Type*} {D₁ : StreetOmegaPlusCat C} {D₂ : StreetOmegaPlusCat E}
  {D₃ : StreetOmegaPlusCat F}

/-- Projection of `StreetOmegaPlusFunctor.mk` onto its underlying function. -/
@[simp]
lemma mk_toFun (f : C → E)
    (hs : ∀ (n : ℕ) (x : C), f (D₁.src n x) = D₂.src n (f x))
    (ht : ∀ (n : ℕ) (x : C), f (D₁.tgt n x) = D₂.tgt n (f x))
    (hm : ∀ (n : ℕ) {a b : C} (h : D₁.src n a = D₁.tgt n b)
      (h' : D₂.src n (f a) = D₂.tgt n (f b)),
      f (D₁.comp n a b h) = D₂.comp n (f a) (f b) h') :
    (StreetOmegaPlusFunctor.mk f hs ht hm).toFun = f := rfl

/-- The underlying map of a bundled `StreetOmegaPlusFunctor` satisfies `IsOmegaPlusFunctor`. -/
lemma isOmegaPlusFunctor (F : StreetOmegaPlusFunctor D₁ D₂) :
    IsOmegaPlusFunctor D₁ D₂ F.toFun := by
  intro n
  rw [isStreetOneFunctor_iff]
  refine ⟨F.map_src' n, F.map_tgt' n, fun a b h ↦ ?_⟩
  have h' : D₂.src n (F.toFun a) = D₂.tgt n (F.toFun b) :=
    (F.map_src' n a).symm.trans ((congrArg F.toFun h).trans (F.map_tgt' n b))
  exact ⟨h', F.map_comp' n h h'⟩

/-- Construct a bundled `StreetOmegaPlusFunctor` from a map satisfying `IsOmegaPlusFunctor`. -/
def ofIsOmegaPlusFunctor (f : C → E) (hf : IsOmegaPlusFunctor D₁ D₂ f) :
    StreetOmegaPlusFunctor D₁ D₂ where
  toFun := f
  map_src' := hf.map_src
  map_tgt' := hf.map_tgt
  map_comp' n {_ _} h h' := hf.map_comp n h h'

/-- Underlying function of `StreetOmegaPlusFunctor.ofIsOmegaPlusFunctor`. -/
@[simp, grind =]
lemma ofIsOmegaPlusFunctor_toFun (f : C → E) (hf : IsOmegaPlusFunctor D₁ D₂ f) :
    (ofIsOmegaPlusFunctor f hf).toFun = f := rfl

/-- Unfolding equation for `StreetOmegaPlusFunctor.ofIsOmegaPlusFunctor`. -/
lemma ofIsOmegaPlusFunctor_def (f : C → E) (hf : IsOmegaPlusFunctor D₁ D₂ f) :
    ofIsOmegaPlusFunctor f hf =
      { toFun := f
        map_src' := hf.map_src
        map_tgt' := hf.map_tgt
        map_comp' := fun n {_ _} h h' ↦ hf.map_comp n h h' } := rfl

/-- Identity bundled `StreetOmegaPlusFunctor` on `D₁`. -/
def id (D₁ : StreetOmegaPlusCat C) : StreetOmegaPlusFunctor D₁ D₁ :=
  ofIsOmegaPlusFunctor _root_.id (IsOmegaPlusFunctor.id D₁)

/-- Underlying function of `StreetOmegaPlusFunctor.id`. -/
@[simp, grind =]
lemma id_toFun (D₁ : StreetOmegaPlusCat C) : (id D₁).toFun = _root_.id := rfl

/-- Unfolding equation for `StreetOmegaPlusFunctor.id`. -/
lemma id_def (D₁ : StreetOmegaPlusCat C) :
    id D₁ = ofIsOmegaPlusFunctor _root_.id (IsOmegaPlusFunctor.id D₁) := rfl

/-- Composition of bundled `StreetOmegaPlusFunctor`s. -/
def comp (F : StreetOmegaPlusFunctor D₁ D₂) (G : StreetOmegaPlusFunctor D₂ D₃) :
    StreetOmegaPlusFunctor D₁ D₃ :=
  ofIsOmegaPlusFunctor (G.toFun ∘ F.toFun) (F.isOmegaPlusFunctor.comp G.isOmegaPlusFunctor)

/-- Underlying function of `StreetOmegaPlusFunctor.comp`. -/
@[simp, grind =]
lemma comp_toFun (F : StreetOmegaPlusFunctor D₁ D₂) (G : StreetOmegaPlusFunctor D₂ D₃) :
    (F.comp G).toFun = G.toFun ∘ F.toFun := rfl

/-- Unfolding equation for `StreetOmegaPlusFunctor.comp`. -/
lemma comp_def (F : StreetOmegaPlusFunctor D₁ D₂) (G : StreetOmegaPlusFunctor D₂ D₃) :
    F.comp G =
      ofIsOmegaPlusFunctor (G.toFun ∘ F.toFun)
        (F.isOmegaPlusFunctor.comp G.isOmegaPlusFunctor) := rfl

/-- Extract the level-$n$ bundled `StreetOneFunctor` of a `StreetOmegaPlusFunctor`. -/
def levelFunctor (F : StreetOmegaPlusFunctor D₁ D₂) (n : ℕ) :
    StreetOneFunctor (D₁.level n) (D₂.level n) :=
  StreetOneFunctor.ofIsStreetOneFunctor F.toFun (F.isOmegaPlusFunctor n)

/-- Underlying function of `StreetOmegaPlusFunctor.levelFunctor`. -/
@[simp, grind =]
lemma levelFunctor_toFun (F : StreetOmegaPlusFunctor D₁ D₂) (n : ℕ) :
    (F.levelFunctor n).toFun = F.toFun := rfl

/-- Unfolding equation for `StreetOmegaPlusFunctor.levelFunctor`. -/
lemma levelFunctor_def (F : StreetOmegaPlusFunctor D₁ D₂) (n : ℕ) :
    F.levelFunctor n =
      StreetOneFunctor.ofIsStreetOneFunctor F.toFun (F.isOmegaPlusFunctor n) := rfl

/-- Canonical bundled `StreetOmegaPlusFunctor` induced by a Mathlib functor `F : C ⥤ D`. -/
def ofFunctor {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    StreetOmegaPlusFunctor (StreetOmegaPlusCat.ofArrow C) (StreetOmegaPlusCat.ofArrow D) :=
  ofIsOmegaPlusFunctor F.mapArrow.obj (IsOmegaPlusFunctor.mapArrow F)

/-- Underlying function of `StreetOmegaPlusFunctor.ofFunctor`. -/
@[simp, grind =]
lemma ofFunctor_toFun {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    (StreetOmegaPlusFunctor.ofFunctor F).toFun = F.mapArrow.obj := rfl

/-- Unfolding equation for `StreetOmegaPlusFunctor.ofFunctor`. -/
lemma ofFunctor_def {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    ofFunctor F = ofIsOmegaPlusFunctor F.mapArrow.obj (IsOmegaPlusFunctor.mapArrow F) := rfl

end StreetOmegaPlusFunctor

end CategoryTheory

end OmegaPlusFunctors

section Witnesses

namespace CategoryTheory

/-- Non-vacuity witness for `StreetOmegaPlusCat.IsSubClosed`: `StreetOmegaPlusCat.withTopNat` on the
nontrivial carrier `WithTop ℕ` admits a proper, nontrivial closed subset given by its cellular
locus. -/
lemma exists_nontrivial_isSubClosed :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C) (S : Set C)
      (_ : D.IsSubClosed S) (_ : S.Nontrivial), S ≠ Set.univ := by
  refine ⟨WithTop ℕ, inferInstance, StreetOmegaPlusCat.withTopNat,
    { x : WithTop ℕ | StreetOmegaPlusCat.withTopNat.IsCell x },
    StreetOmegaPlusCat.withTopNat.isSubClosed_isCell, ?_, ?_⟩
  · refine ⟨(0 : ℕ), StreetOmegaPlusCat.isCell_withTopNat_coe 0,
      (1 : ℕ), StreetOmegaPlusCat.isCell_withTopNat_coe 1,
      WithTop.coe_injective.ne Nat.zero_ne_one⟩
  · intro hS
    have hm : (⊤ : WithTop ℕ) ∈
        ({ x : WithTop ℕ | StreetOmegaPlusCat.withTopNat.IsCell x } : Set (WithTop ℕ)) := by
      rw [hS]
      trivial
    exact StreetOmegaPlusCat.not_isCell_withTopNat_top hm

/-- Non-tautology witness for `StreetOmegaPlusCat.IsSubClosed` on a nontrivial carrier. -/
lemma exists_nontrivial_not_isSubClosed :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C) (S : Set C),
      ¬ D.IsSubClosed S := by
  refine ⟨Arrow ℕ, StreetOmegaPlusCat.nontrivial_arrow_nat, StreetOmegaPlusCat.ofArrow ℕ,
    {StreetOmegaPlusCat.natArrow01}, ?_⟩
  rw [StreetOmegaPlusCat.isSubClosed_iff]
  intro h
  have hmem : (StreetOmegaPlusCat.ofArrow ℕ).src 0 StreetOmegaPlusCat.natArrow01 ∈
      ({StreetOmegaPlusCat.natArrow01} : Set (Arrow ℕ)) :=
    h.1 0 rfl
  simp only [StreetOmegaPlusCat.ofArrow_src_zero, StreetOmegaPlusCat.natArrow01_left,
    Set.mem_singleton_iff] at hmem
  exact StreetOmegaPlusCat.natArrow_id_ne hmem

private def withTopNatTruncOneMap (x : WithTop ℕ) : WithTop ℕ :=
  ((1 : ℕ) : WithTop ℕ) ⊓ x

/-- Non-vacuity witness for `IsOmegaPlusFunctor`: `StreetOmegaPlusCat.withTopNat` on the nontrivial
carrier `WithTop ℕ` admits a non-identity, non-constant $\omega^+$-endofunctor `x ↦ 1 ⊓ x`. -/
lemma exists_nontrivial_isOmegaPlusFunctor :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C) (f : C → C)
      (_ : f ≠ _root_.id) (x y : C) (_ : f x ≠ f y), IsOmegaPlusFunctor D D f := by
  refine ⟨WithTop ℕ, inferInstance, StreetOmegaPlusCat.withTopNat, withTopNatTruncOneMap,
    ?_, (0 : ℕ), (1 : ℕ), ?_, ?_⟩
  · intro h
    have htop : withTopNatTruncOneMap ⊤ = ⊤ := congrFun h ⊤
    dsimp only [withTopNatTruncOneMap] at htop
    rw [inf_top_eq] at htop
    exact WithTop.coe_ne_top htop
  · dsimp only [withTopNatTruncOneMap]
    have h0 : ((1 : ℕ) : WithTop ℕ) ⊓ ((0 : ℕ) : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) :=
      inf_eq_right.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le 1))
    rw [h0, inf_idem]
    exact WithTop.coe_injective.ne Nat.zero_ne_one
  · intro n
    rw [isStreetOneFunctor_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun a b h ↦ ?_⟩
    · simp only [StreetOmegaPlusCat.withTopNat_level, StreetOmegaPlusCat.withTopNatLevel_src,
        withTopNatTruncOneMap]
      exact inf_left_comm ((1 : ℕ) : WithTop ℕ) (n : WithTop ℕ) x
    · simp only [StreetOmegaPlusCat.withTopNat_level, StreetOmegaPlusCat.withTopNatLevel_tgt,
        withTopNatTruncOneMap]
      exact inf_left_comm ((1 : ℕ) : WithTop ℕ) (n : WithTop ℕ) x
    · simp only [StreetOmegaPlusCat.withTopNat_level, StreetOmegaPlusCat.withTopNatLevel_src,
        StreetOmegaPlusCat.withTopNatLevel_tgt] at h
      have h' : (StreetOmegaPlusCat.withTopNat.level n).src (withTopNatTruncOneMap a) =
          (StreetOmegaPlusCat.withTopNat.level n).tgt (withTopNatTruncOneMap b) := by
        simp only [StreetOmegaPlusCat.withTopNat_level, StreetOmegaPlusCat.withTopNatLevel_src,
          StreetOmegaPlusCat.withTopNatLevel_tgt, withTopNatTruncOneMap]
        rw [inf_left_comm (n : WithTop ℕ), inf_left_comm (n : WithTop ℕ), h]
      refine ⟨h', ?_⟩
      simp only [StreetOmegaPlusCat.withTopNat_level, StreetOmegaPlusCat.withTopNatLevel_comp,
        withTopNatTruncOneMap]
      exact inf_sup_left ((1 : ℕ) : WithTop ℕ) a b

/-- Non-tautology witness for `IsOmegaPlusFunctor` on a nontrivial carrier. -/
lemma exists_nontrivial_not_isOmegaPlusFunctor :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOmegaPlusCat C) (f : C → C),
      ¬ IsOmegaPlusFunctor D D f := by
  refine ⟨Arrow ℕ, StreetOmegaPlusCat.nontrivial_arrow_nat,
    StreetOmegaPlusCat.ofArrow ℕ, fun _ ↦ StreetOmegaPlusCat.natArrow01, ?_⟩
  rw [isOmegaPlusFunctor_iff]
  intro h
  have hsrc := (h 0).map_src (Arrow.mk (𝟙 (0 : ℕ)))
  simp only [StreetOmegaPlusCat.ofArrow_level_zero, StreetOneCat.ofArrow_src,
    StreetOmegaPlusCat.natArrow01_left] at hsrc
  exact StreetOmegaPlusCat.natArrow_id_ne hsrc.symm

end CategoryTheory

end Witnesses
