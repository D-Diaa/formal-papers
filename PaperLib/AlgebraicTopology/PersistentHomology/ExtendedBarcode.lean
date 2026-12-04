module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Diagram
public import Mathlib.Order.WithBot

/-!
# Extended Persistence Diagrams

This module defines extended one-parameter persistence diagrams whose off-diagonal points `(b, d)`
live in `ℝ × WithTop ℝ` (`(b : WithTop ℝ) < d`), encompassing both finite persistence intervals
`(b, (d : WithTop ℝ))` (`b < d`) and essential rays `(b, ⊤)`. We equip
`AlgebraicTopology.ExtendedPersistenceDiagram` with its commutative monoid structure given by
multiset union, canonical projections to finite persistence diagrams and essential birth multisets,
and active-bar counts `persistentCount`, proving that off-critical active-bar counts uniquely
determine an extended persistence diagram.

## Main declarations

- `AlgebraicTopology.ExtendedPersistenceDiagram`: finite multisets of pairs `(b, d)` in
  `ℝ × WithTop ℝ` strictly above the diagonal (`(b : WithTop ℝ) < d`), with `EmptyCollection`,
  `AddCommMonoid`, `singleton`, `ofMultiset`, `ofPersistenceDiagram`, `finitePoints`,
  `toPersistenceDiagram`, `essentialBirths`, `essentialCard`, `card`, `toEssentialFamily`, and
  `persistentCount`.
- `AlgebraicTopology.ExtendedPersistenceDiagram.eq_of_persistentCount_eq_off_finset`,
  `AlgebraicTopology.ExtendedPersistenceDiagram.eq_of_persistentCount_eq`: uniqueness of extended
  persistence diagrams from off-critical (and unrestricted) active-bar counts.

## Formalization notes

None.
-/

public section

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology

/-! ### Extended persistence diagrams -/

/-- Finite extended persistence diagram of pairs `(b, d) ∈ ℝ × WithTop ℝ` satisfying
`(b : WithTop ℝ) < d`, encompassing both finite bars `(b, (d : WithTop ℝ))` with `b < d` and
essential bars `(b, ⊤)`. -/
@[ext]
structure ExtendedPersistenceDiagram : Type where
  /-- Underlying multiset of extended birth-death pairs `(b, d)`. -/
  points : Multiset (ℝ × WithTop ℝ)
  /-- Every point `(b, d)` lies strictly above the diagonal (`(b : WithTop ℝ) < d`). -/
  lt_of_mem : ∀ p ∈ points, (p.1 : WithTop ℝ) < p.2

namespace ExtendedPersistenceDiagram

/-- Membership of an extended birth-death pair in `ExtendedPersistenceDiagram`. -/
instance instMembership : Membership (ℝ × WithTop ℝ) ExtendedPersistenceDiagram :=
  ⟨fun D p ↦ p ∈ D.points⟩

@[grind =]
theorem mem_iff {D : ExtendedPersistenceDiagram} {p : ℝ × WithTop ℝ} :
    p ∈ D ↔ p ∈ D.points := by rfl

/-- Every point `(b, d)` in `D` satisfies `(b : WithTop ℝ) < d`. -/
theorem coe_fst_lt_snd_of_mem {D : ExtendedPersistenceDiagram} {p : ℝ × WithTop ℝ}
    (hp : p ∈ D) : (p.1 : WithTop ℝ) < p.2 :=
  D.lt_of_mem p (mem_iff.mp hp)

/-- Empty extended persistence diagram `∅`. -/
instance instEmptyCollection : EmptyCollection ExtendedPersistenceDiagram :=
  ⟨⟨0, fun _ hp ↦ absurd hp (Multiset.notMem_zero _)⟩⟩

/-- Default inhabited instance via `∅`. -/
instance instInhabited : Inhabited ExtendedPersistenceDiagram := ⟨∅⟩

@[simp, grind =]
theorem empty_points : (∅ : ExtendedPersistenceDiagram).points = 0 := by rfl

@[simp]
theorem notMem_empty (p : ℝ × WithTop ℝ) : p ∉ (∅ : ExtendedPersistenceDiagram) := by
  rw [mem_iff, empty_points]; exact Multiset.notMem_zero p

/-- Zero extended persistence diagram (equal to `∅`). -/
instance instZero : Zero ExtendedPersistenceDiagram := ⟨∅⟩

@[simp, grind =]
theorem zero_eq_empty : (0 : ExtendedPersistenceDiagram) = ∅ := by rfl

/-- Multiset union `D₁ + D₂` of two extended persistence diagrams. -/
instance instAdd : Add ExtendedPersistenceDiagram where
  add D₁ D₂ :=
    ⟨D₁.points + D₂.points, fun p hp ↦
      (Multiset.mem_add.mp hp).elim (D₁.lt_of_mem p) (D₂.lt_of_mem p)⟩

@[simp, grind =]
theorem add_points (D₁ D₂ : ExtendedPersistenceDiagram) :
    (D₁ + D₂).points = D₁.points + D₂.points := by rfl

@[simp, grind =]
theorem mem_add {D₁ D₂ : ExtendedPersistenceDiagram} {p : ℝ × WithTop ℝ} :
    p ∈ D₁ + D₂ ↔ p ∈ D₁ ∨ p ∈ D₂ :=
  Multiset.mem_add

/-- Commutative additive monoid structure on `ExtendedPersistenceDiagram` under multiset union. -/
instance instAddCommMonoid : AddCommMonoid ExtendedPersistenceDiagram where
  add_assoc D₁ D₂ D₃ := ExtendedPersistenceDiagram.ext (add_assoc D₁.points D₂.points D₃.points)
  zero_add D := ExtendedPersistenceDiagram.ext (zero_add D.points)
  add_zero D := ExtendedPersistenceDiagram.ext (add_zero D.points)
  add_comm D₁ D₂ := ExtendedPersistenceDiagram.ext (add_comm D₁.points D₂.points)
  nsmul n D := ⟨n • D.points, fun p hp ↦ D.lt_of_mem p (Multiset.mem_of_mem_nsmul hp)⟩
  nsmul_zero D := ExtendedPersistenceDiagram.ext (zero_nsmul D.points)
  nsmul_succ n D := ExtendedPersistenceDiagram.ext (succ_nsmul D.points n)

@[simp]
theorem sum_points {ι : Type*} (s : Finset ι) (f : ι → ExtendedPersistenceDiagram) :
    (∑ i ∈ s, f i).points = ∑ i ∈ s, (f i).points := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_points, ih]

/-- Single-point extended persistence diagram containing `p` with multiplicity `1`. -/
def singleton (p : ℝ × WithTop ℝ) (hp : (p.1 : WithTop ℝ) < p.2) :
    ExtendedPersistenceDiagram :=
  ⟨{p}, fun _ hq ↦ (Multiset.mem_singleton.mp hq) ▸ hp⟩

theorem singleton_def (p : ℝ × WithTop ℝ) (hp : (p.1 : WithTop ℝ) < p.2) :
    singleton p hp = ⟨{p}, fun _ hq ↦ (Multiset.mem_singleton.mp hq) ▸ hp⟩ := by rfl

@[simp, grind =]
theorem singleton_points (p : ℝ × WithTop ℝ) (hp : (p.1 : WithTop ℝ) < p.2) :
    (singleton p hp).points = {p} := by rfl

@[simp, grind =]
theorem mem_singleton {p q : ℝ × WithTop ℝ} (hp : (p.1 : WithTop ℝ) < p.2) :
    q ∈ singleton p hp ↔ q = p := by
  rw [mem_iff, singleton_points, Multiset.mem_singleton]

/-- `ExtendedPersistenceDiagram` has at least two distinct elements (`∅` and `{(0, ⊤)}`). -/
instance instNontrivial : Nontrivial ExtendedPersistenceDiagram :=
  ⟨∅, singleton (0, ⊤) (WithTop.coe_lt_top 0), fun h ↦
    notMem_empty (0, ⊤) (h ▸ (mem_singleton (WithTop.coe_lt_top 0)).mpr rfl)⟩

/-- Extended persistence diagram built from a multiset of points strictly above the diagonal. -/
def ofMultiset (s : Multiset (ℝ × WithTop ℝ)) (hs : ∀ p ∈ s, (p.1 : WithTop ℝ) < p.2) :
    ExtendedPersistenceDiagram := ⟨s, hs⟩

theorem ofMultiset_def (s : Multiset (ℝ × WithTop ℝ))
    (hs : ∀ p ∈ s, (p.1 : WithTop ℝ) < p.2) : ofMultiset s hs = ⟨s, hs⟩ := by rfl

@[simp, grind =]
theorem ofMultiset_points (s : Multiset (ℝ × WithTop ℝ))
    (hs : ∀ p ∈ s, (p.1 : WithTop ℝ) < p.2) : (ofMultiset s hs).points = s := by rfl

@[simp, grind =]
theorem mem_ofMultiset {s : Multiset (ℝ × WithTop ℝ)}
    (hs : ∀ p ∈ s, (p.1 : WithTop ℝ) < p.2) {p : ℝ × WithTop ℝ} :
    p ∈ ofMultiset s hs ↔ p ∈ s := by rw [mem_iff, ofMultiset_points]

/-- Canonical inclusion of a finite planar `PersistenceDiagram` into
`ExtendedPersistenceDiagram` mapping `(b, d) ↦ (b, (d : WithTop ℝ))`. -/
def ofPersistenceDiagram (D : PersistenceDiagram) : ExtendedPersistenceDiagram where
  points := D.points.map fun p ↦ (p.1, (p.2 : WithTop ℝ))
  lt_of_mem q hq := by
    rcases Multiset.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact WithTop.coe_lt_coe.mpr (D.lt_of_mem p hp)

theorem ofPersistenceDiagram_def (D : PersistenceDiagram) :
    ofPersistenceDiagram D =
      ⟨D.points.map fun p ↦ (p.1, (p.2 : WithTop ℝ)), fun q hq ↦ by
        rcases Multiset.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact WithTop.coe_lt_coe.mpr (D.lt_of_mem p hp)⟩ := by rfl

@[simp, grind =]
theorem ofPersistenceDiagram_points (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).points = D.points.map fun p ↦ (p.1, (p.2 : WithTop ℝ)) := by rfl

@[simp, grind =]
theorem mem_ofPersistenceDiagram {D : PersistenceDiagram} {q : ℝ × WithTop ℝ} :
    q ∈ ofPersistenceDiagram D ↔ ∃ p ∈ D, (p.1, (p.2 : WithTop ℝ)) = q := by
  simp [mem_iff, PersistenceDiagram.mem_iff]

@[simp]
theorem ofPersistenceDiagram_empty : ofPersistenceDiagram ∅ = ∅ := by ext1; simp

/-- Multiset of finite points `(b, d) ∈ ℝ × ℝ` belonging to `D`, i.e. pairs with
`(b, (d : WithTop ℝ)) ∈ D.points`. -/
def finitePoints (D : ExtendedPersistenceDiagram) : Multiset (ℝ × ℝ) :=
  D.points.filterMap fun p ↦ p.2.recTopCoe none fun d ↦ some (p.1, d)

theorem finitePoints_def (D : ExtendedPersistenceDiagram) :
    D.finitePoints =
      D.points.filterMap fun p ↦ p.2.recTopCoe none fun d ↦ some (p.1, d) := by rfl

@[simp, grind =]
theorem mem_finitePoints {D : ExtendedPersistenceDiagram} {q : ℝ × ℝ} :
    q ∈ D.finitePoints ↔ (q.1, (q.2 : WithTop ℝ)) ∈ D.points := by
  rw [finitePoints_def, Multiset.mem_filterMap]
  refine ⟨?_, fun hq ↦ ⟨(q.1, (q.2 : WithTop ℝ)), hq, by simp⟩⟩
  rintro ⟨⟨b, d⟩, hp, hsome⟩
  induction d using WithTop.recTopCoe with
  | top => simp at hsome
  | coe d =>
    simp only [WithTop.recTopCoe_coe, Option.some.injEq] at hsome
    rwa [← hsome]

@[simp, grind =]
theorem finitePoints_empty : (∅ : ExtendedPersistenceDiagram).finitePoints = 0 := by rfl

@[simp, grind =]
theorem finitePoints_add (D₁ D₂ : ExtendedPersistenceDiagram) :
    (D₁ + D₂).finitePoints = D₁.finitePoints + D₂.finitePoints := by
  rw [finitePoints_def, finitePoints_def, finitePoints_def, add_points, Multiset.filterMap_add]

@[simp, grind =]
theorem finitePoints_ofPersistenceDiagram (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).finitePoints = D.points := by
  rw [finitePoints_def, ofPersistenceDiagram_points, Multiset.filterMap_map]
  change D.points.filterMap (fun p : ℝ × ℝ ↦ some (p.1, p.2)) = D.points
  exact Multiset.filterMap_some D.points

/-- Underlying finite planar `PersistenceDiagram` obtained by discarding essential (`⊤`) bars. -/
def toPersistenceDiagram (D : ExtendedPersistenceDiagram) : PersistenceDiagram where
  points := D.finitePoints
  lt_of_mem _ hq := WithTop.coe_lt_coe.mp (D.lt_of_mem _ (mem_finitePoints.mp hq))

theorem toPersistenceDiagram_def (D : ExtendedPersistenceDiagram) :
    D.toPersistenceDiagram =
      ⟨D.finitePoints,
        fun _ hq ↦ WithTop.coe_lt_coe.mp (D.lt_of_mem _ (mem_finitePoints.mp hq))⟩ := by rfl

@[simp, grind =]
theorem toPersistenceDiagram_points (D : ExtendedPersistenceDiagram) :
    D.toPersistenceDiagram.points = D.finitePoints := by rfl

@[simp, grind =]
theorem mem_toPersistenceDiagram {D : ExtendedPersistenceDiagram} {q : ℝ × ℝ} :
    q ∈ D.toPersistenceDiagram ↔ (q.1, (q.2 : WithTop ℝ)) ∈ D.points := by
  rw [PersistenceDiagram.mem_iff, toPersistenceDiagram_points, mem_finitePoints]

@[simp, grind =]
theorem toPersistenceDiagram_empty :
    (∅ : ExtendedPersistenceDiagram).toPersistenceDiagram = ∅ := by
  apply PersistenceDiagram.ext; simp

@[simp, grind =]
theorem toPersistenceDiagram_ofPersistenceDiagram (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).toPersistenceDiagram = D := by
  apply PersistenceDiagram.ext; simp

/-- Multiset of birth times `b : ℝ` of essential bars `(b, ⊤)` in `D`. -/
def essentialBirths (D : ExtendedPersistenceDiagram) : Multiset ℝ :=
  D.points.filterMap fun p ↦ p.2.recTopCoe (some p.1) fun _ ↦ none

theorem essentialBirths_def (D : ExtendedPersistenceDiagram) :
    D.essentialBirths =
      D.points.filterMap fun p ↦ p.2.recTopCoe (some p.1) fun _ ↦ none := by rfl

@[simp, grind =]
theorem mem_essentialBirths {D : ExtendedPersistenceDiagram} {b : ℝ} :
    b ∈ D.essentialBirths ↔ (b, (⊤ : WithTop ℝ)) ∈ D.points := by
  rw [essentialBirths_def, Multiset.mem_filterMap]
  refine ⟨?_, fun hb ↦ ⟨(b, ⊤), hb, by simp⟩⟩
  rintro ⟨⟨b', d⟩, hp, hsome⟩
  induction d using WithTop.recTopCoe with
  | top =>
    simp only [WithTop.recTopCoe_top, Option.some.injEq] at hsome
    rwa [← hsome]
  | coe _ => simp at hsome

@[simp, grind =]
theorem essentialBirths_empty : (∅ : ExtendedPersistenceDiagram).essentialBirths = 0 := by rfl

@[simp, grind =]
theorem essentialBirths_add (D₁ D₂ : ExtendedPersistenceDiagram) :
    (D₁ + D₂).essentialBirths = D₁.essentialBirths + D₂.essentialBirths := by
  rw [essentialBirths_def, essentialBirths_def, essentialBirths_def, add_points,
    Multiset.filterMap_add]

@[simp, grind =]
theorem essentialBirths_ofPersistenceDiagram (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).essentialBirths = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro b hb
  rw [mem_essentialBirths, ofPersistenceDiagram_points, Multiset.mem_map] at hb
  rcases hb with ⟨p, -, hp⟩
  exact WithTop.coe_ne_top (Prod.mk.inj hp).2

/-- Canonical decomposition of `D.points` into finite bars and essential bars. -/
theorem points_eq_map_finitePoints_add_map_essentialBirths (D : ExtendedPersistenceDiagram) :
    (D.finitePoints.map fun q ↦ (q.1, (q.2 : WithTop ℝ))) +
        (D.essentialBirths.map fun b ↦ (b, (⊤ : WithTop ℝ))) = D.points := by
  rw [finitePoints_def, essentialBirths_def]
  induction D.points using Multiset.induction_on with
  | empty => rfl
  | cons p s ih =>
    rcases p with ⟨b, d⟩
    induction d using WithTop.recTopCoe with
    | top => simp [Multiset.filterMap_cons, ih]
    | coe d => simp [Multiset.filterMap_cons, ih]

/-- Two extended persistence diagrams agree if and only if their finite persistence diagrams
and essential birth multisets agree. -/
theorem ext_iff_toPersistenceDiagram_and_essentialBirths
    {D₁ D₂ : ExtendedPersistenceDiagram} :
    D₁ = D₂ ↔ D₁.toPersistenceDiagram = D₂.toPersistenceDiagram ∧
      D₁.essentialBirths = D₂.essentialBirths := by
  refine ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨hfin, hess⟩ ↦ ?_⟩
  apply ExtendedPersistenceDiagram.ext
  have hfin' : D₁.finitePoints = D₂.finitePoints := by
    have := PersistenceDiagram.ext_iff.mp hfin
    rwa [toPersistenceDiagram_points, toPersistenceDiagram_points] at this
  rw [← D₁.points_eq_map_finitePoints_add_map_essentialBirths,
    ← D₂.points_eq_map_finitePoints_add_map_essentialBirths, hfin', hess]

/-- Number of essential bars `(b, ⊤)` (with multiplicity) in `D`. -/
def essentialCard (D : ExtendedPersistenceDiagram) : ℕ := D.essentialBirths.card

theorem essentialCard_def (D : ExtendedPersistenceDiagram) :
    D.essentialCard = D.essentialBirths.card := by rfl

@[simp, grind =]
theorem essentialCard_empty : (∅ : ExtendedPersistenceDiagram).essentialCard = 0 := by rfl

@[simp, grind =]
theorem essentialCard_add (D₁ D₂ : ExtendedPersistenceDiagram) :
    (D₁ + D₂).essentialCard = D₁.essentialCard + D₂.essentialCard := by
  rw [essentialCard_def, essentialCard_def, essentialCard_def, essentialBirths_add,
    Multiset.card_add]

@[simp, grind =]
theorem essentialCard_ofPersistenceDiagram (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).essentialCard = 0 := by simp [essentialCard_def]

@[simp, grind =]
theorem essentialCard_eq_zero_iff {D : ExtendedPersistenceDiagram} :
    D.essentialCard = 0 ↔ D.essentialBirths = 0 := by
  rw [essentialCard_def, Multiset.card_eq_zero]

/-- Total number of points (with multiplicity) in `D`. -/
def card (D : ExtendedPersistenceDiagram) : ℕ := D.points.card

theorem card_def (D : ExtendedPersistenceDiagram) : D.card = D.points.card := by rfl

@[simp, grind =]
theorem card_empty : (∅ : ExtendedPersistenceDiagram).card = 0 := by rfl

@[simp, grind =]
theorem card_add (D₁ D₂ : ExtendedPersistenceDiagram) :
    (D₁ + D₂).card = D₁.card + D₂.card := by
  rw [card_def, card_def, card_def, add_points, Multiset.card_add]

@[simp, grind =]
theorem card_singleton (p : ℝ × WithTop ℝ) (hp : (p.1 : WithTop ℝ) < p.2) :
    (singleton p hp).card = 1 := by
  rw [card_def, singleton_points, Multiset.card_singleton]

@[simp, grind =]
theorem card_ofPersistenceDiagram (D : PersistenceDiagram) :
    (ofPersistenceDiagram D).card = D.card := by
  simp [card_def, PersistenceDiagram.card_def]

/-- `D.card` equals the sum of its finite bar count and its essential bar count. -/
theorem card_eq_toPersistenceDiagram_card_add_essentialCard (D : ExtendedPersistenceDiagram) :
    D.card = D.toPersistenceDiagram.card + D.essentialCard := by
  rw [card_def, PersistenceDiagram.card_def, toPersistenceDiagram_points, essentialCard_def,
    ← D.points_eq_map_finitePoints_add_map_essentialBirths, Multiset.card_add,
    Multiset.card_map, Multiset.card_map]

@[simp, grind =]
theorem card_eq_zero_iff {D : ExtendedPersistenceDiagram} : D.card = 0 ↔ D = ∅ := by
  rw [card_def, Multiset.card_eq_zero, ExtendedPersistenceDiagram.ext_iff, empty_points]

/-- Canonical nondecreasingly sorted family `Fin D.essentialCard → ℝ` enumerating
`D.essentialBirths`. -/
noncomputable def toEssentialFamily (D : ExtendedPersistenceDiagram) :
    Fin D.essentialCard → ℝ :=
  fun i ↦ (D.essentialBirths.sort (· ≤ ·))[i.1]'(by
    rw [Multiset.length_sort, ← essentialCard_def]; exact i.isLt)

theorem toEssentialFamily_def (D : ExtendedPersistenceDiagram) (i : Fin D.essentialCard) :
    D.toEssentialFamily i = (D.essentialBirths.sort (· ≤ ·))[i.1]'(by
      rw [Multiset.length_sort, ← essentialCard_def]; exact i.isLt) := by rfl

/-- Every value of `D.toEssentialFamily` belongs to `D.essentialBirths`. -/
theorem toEssentialFamily_mem (D : ExtendedPersistenceDiagram) (i : Fin D.essentialCard) :
    D.toEssentialFamily i ∈ D.essentialBirths := by
  rw [toEssentialFamily_def, ← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _

/-- Mapping `D.toEssentialFamily` over `Finset.univ.val` recovers `D.essentialBirths`. -/
@[grind =]
theorem multiset_map_toEssentialFamily (D : ExtendedPersistenceDiagram) :
    Finset.univ.val.map D.toEssentialFamily = D.essentialBirths := by
  have hlist : List.ofFn D.toEssentialFamily = D.essentialBirths.sort (· ≤ ·) :=
    List.ext_getElem (by rw [List.length_ofFn, Multiset.length_sort, essentialCard_def])
      fun k _ _ ↦ by rw [List.getElem_ofFn]; rfl
  rw [Fin.univ_val_map, hlist, Multiset.sort_eq]

/-- `D.toEssentialFamily` is monotone. -/
theorem monotone_toEssentialFamily (D : ExtendedPersistenceDiagram) :
    Monotone D.toEssentialFamily := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort D.essentialBirths (· ≤ ·))
      i.1 j.1 (by rw [Multiset.length_sort, ← essentialCard_def]; exact i.isLt)
      (by rw [Multiset.length_sort, ← essentialCard_def]; exact j.isLt) hlt

/-- Number of points `(b, d)` in `D` active across `[s, t]`, i.e. satisfying `b ≤ s` and
`(t : WithTop ℝ) < d`. -/
noncomputable def persistentCount (D : ExtendedPersistenceDiagram) (s t : ℝ) : ℕ := by
  classical
  exact (D.points.filter fun p ↦ p.1 ≤ s ∧ (t : WithTop ℝ) < p.2).card

theorem persistentCount_def (D : ExtendedPersistenceDiagram) (s t : ℝ)
    [DecidablePred fun p : ℝ × WithTop ℝ ↦ p.1 ≤ s ∧ (t : WithTop ℝ) < p.2] :
    D.persistentCount s t =
      (D.points.filter fun p ↦ p.1 ≤ s ∧ (t : WithTop ℝ) < p.2).card := by
  rw [persistentCount]
  exact congrArg (fun inst : DecidablePred (fun p : ℝ × WithTop ℝ ↦
      p.1 ≤ s ∧ (t : WithTop ℝ) < p.2) ↦
    (@Multiset.filter _ _ inst D.points).card) (Subsingleton.elim _ _)

@[simp, grind =]
theorem persistentCount_empty (s t : ℝ) :
    (∅ : ExtendedPersistenceDiagram).persistentCount s t = 0 := by
  classical
  rw [persistentCount_def, empty_points, Multiset.filter_zero, Multiset.card_zero]

@[simp, grind =]
theorem persistentCount_add (D₁ D₂ : ExtendedPersistenceDiagram) (s t : ℝ) :
    (D₁ + D₂).persistentCount s t = D₁.persistentCount s t + D₂.persistentCount s t := by
  classical
  rw [persistentCount_def, persistentCount_def, persistentCount_def, add_points,
    Multiset.filter_add, Multiset.card_add]

@[simp]
theorem persistentCount_sum {ι : Type*} (A : Finset ι) (f : ι → ExtendedPersistenceDiagram)
    (s t : ℝ) :
    (∑ i ∈ A, f i).persistentCount s t = ∑ i ∈ A, (f i).persistentCount s t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, persistentCount_add, ih]

@[simp, grind =]
theorem persistentCount_singleton (p : ℝ × WithTop ℝ) (hp : (p.1 : WithTop ℝ) < p.2)
    (s t : ℝ) [Decidable (p.1 ≤ s ∧ (t : WithTop ℝ) < p.2)] :
    (singleton p hp).persistentCount s t =
      if p.1 ≤ s ∧ (t : WithTop ℝ) < p.2 then 1 else 0 := by
  classical
  rw [persistentCount_def, singleton_points, Multiset.filter_singleton]
  split_ifs <;> simp

private lemma card_filter_eq_sum_ite {α : Type*} (m : Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (m.filter P).card = (m.map fun x ↦ if P x then (1 : ℕ) else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons]
    split_ifs <;> simp [ih, Nat.add_comm]

private lemma sum_map_add {α : Type*} (m : Multiset α) (f g : α → ℕ) :
    (m.map f).sum + (m.map g).sum = (m.map fun x ↦ f x + g x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih]
    omega

/-- Two extended persistence diagrams whose active-bar counts `persistentCount s t` coincide
for all `s ≤ t` avoiding a finite excluded set `S : Finset ℝ` are equal. -/
theorem eq_of_persistentCount_eq_off_finset (S : Finset ℝ)
    {D₁ D₂ : ExtendedPersistenceDiagram}
    (h : ∀ s t : ℝ, s ≤ t → s ∉ S → t ∉ S →
      D₁.persistentCount s t = D₂.persistentCount s t) :
    D₁ = D₂ := by
  classical
  apply ExtendedPersistenceDiagram.ext
  rw [Multiset.ext]
  intro q
  by_cases hlt : (q.1 : WithTop ℝ) < q.2
  · rcases q with ⟨b, d⟩
    let coords : Finset ℝ :=
      ((D₁.points + D₂.points).map Prod.fst +
        (D₁.finitePoints + D₂.finitePoints).map Prod.snd).toFinset ∪ S
    have hfst_coords : ∀ D : ExtendedPersistenceDiagram,
        (∀ p ∈ D.points, p ∈ D₁.points + D₂.points) → ∀ p ∈ D.points, p.1 ∈ coords :=
      fun D hD p hp ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ (hD p hp)))))
    have hsnd_coords : ∀ D : ExtendedPersistenceDiagram,
        (∀ q ∈ D.finitePoints, q ∈ D₁.finitePoints + D₂.finitePoints) →
        ∀ q ∈ D.finitePoints, q.2 ∈ coords :=
      fun D hD q hq ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (hD q hq)))))
    let gapsB : Finset ℝ := (coords.filter (· ≠ b)).image fun x ↦ |b - x|
    induction d using WithTop.recTopCoe with
    | top =>
      let ε : ℝ := if hB : gapsB.Nonempty then min 1 (gapsB.min' hB) / 3 else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]; split_ifs with hB
        · obtain ⟨x, hx, hmin⟩ := Finset.mem_image.mp (gapsB.min'_mem hB)
          have hne : b - x ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hx).2.symm
          have hpos : 0 < gapsB.min' hB := hmin ▸ abs_pos.mpr hne
          positivity
        · norm_num
      have hε_sep : ∀ z ∈ coords, z ≠ b → 3 * ε ≤ |b - z| := by
        intro z hz hzb
        have hmem : |b - z| ∈ gapsB :=
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzb⟩, rfl⟩
        have hne_B : gapsB.Nonempty := ⟨_, hmem⟩
        have hε_eq : ε = min 1 (gapsB.min' hne_B) / 3 := by
          dsimp only [ε]; split_ifs; rfl
        have hle := gapsB.min'_le _ hmem
        linarith [min_le_right 1 (gapsB.min' hne_B)]
      have hb_minus_notMem : b - ε ∉ S := fun hs ↦ by
        have hz : b - ε ∈ coords := Finset.mem_union_right _ hs
        have hsep := hε_sep (b - ε) hz (by linarith)
        rw [show b - (b - ε) = ε by ring, abs_of_pos hε_pos] at hsep; linarith
      have hb_plus_notMem : b + ε ∉ S := fun hs ↦ by
        have hz : b + ε ∈ coords := Finset.mem_union_right _ hs
        have hsep := hε_sep (b + ε) hz (by linarith)
        rw [show b - (b + ε) = -ε by ring, abs_neg, abs_of_pos hε_pos] at hsep; linarith
      let cMax : ℝ := if hC : coords.Nonempty then coords.max' hC else 0
      let Mtop : ℝ := max (b + ε) cMax + 1
      have hMtop_notMem : Mtop ∉ S := fun hs ↦ by
        have hz : Mtop ∈ coords := Finset.mem_union_right _ hs
        have hC : coords.Nonempty := ⟨Mtop, hz⟩
        have hcMax : cMax = coords.max' hC := by
          dsimp only [cMax]; split_ifs; rfl
        have hle : Mtop ≤ coords.max' hC := Finset.le_max' coords Mtop hz
        have hgt : cMax < Mtop := by dsimp only [Mtop]; linarith [le_max_right (b + ε) cMax]
        linarith
      have hrel : ∀ D : ExtendedPersistenceDiagram,
          (∀ p ∈ D.points, p.1 ∈ coords) → (∀ q ∈ D.finitePoints, q.2 ∈ coords) →
          D.persistentCount (b + ε) Mtop =
            D.persistentCount (b - ε) Mtop + Multiset.count (b, ⊤) D.points := by
        intro D hDC hDF
        rw [persistentCount_def, persistentCount_def, card_filter_eq_sum_ite,
          card_filter_eq_sum_ite, Multiset.count_eq_card_filter_eq,
          card_filter_eq_sum_ite, sum_map_add]
        congr 1
        refine Multiset.map_congr rfl fun p hp ↦ ?_
        have hxp := hDC p hp
        rcases p with ⟨x, y⟩
        have htop_iff : (Mtop : WithTop ℝ) < y ↔ y = ⊤ := by
          induction y using WithTop.recTopCoe with
          | top => simp [WithTop.coe_lt_top]
          | coe y₀ =>
            simp only [WithTop.coe_lt_coe, WithTop.coe_ne_top, iff_false, not_lt]
            have hy₀ : y₀ ∈ coords := hDF (x, y₀) (mem_finitePoints.mpr hp)
            have hC : coords.Nonempty := ⟨y₀, hy₀⟩
            have hcMax : cMax = coords.max' hC := by
              dsimp only [cMax]; split_ifs; rfl
            have hle : y₀ ≤ coords.max' hC := Finset.le_max' coords y₀ hy₀
            dsimp only [Mtop]
            linarith [le_max_right (b + ε) cMax]
        rcases eq_or_ne x b with rfl | hxb
        · have hp1 : x ≤ x + ε := by linarith
          have hp2 : ¬ (x ≤ x - ε) := by linarith
          by_cases hy : y = ⊤
          · subst hy; simp [hp1, hp2, WithTop.coe_lt_top]
          · have hnM : ¬ ((Mtop : WithTop ℝ) < y) := mt htop_iff.mp hy
            simp [hp1, hp2, Ne.symm hy, hnM]
        · have hsep := hε_sep x hxp hxb
          have hxne : ¬ ((b, ⊤) = (x, y)) := fun heq ↦ hxb (Prod.mk.inj heq).1.symm
          rcases lt_or_gt_of_ne hxb with hlt' | hgt'
          · rw [abs_of_pos (by linarith)] at hsep
            have h1 : x ≤ b + ε := by linarith
            have h2 : x ≤ b - ε := by linarith
            by_cases hy : (Mtop : WithTop ℝ) < y <;> simp [h1, h2, hy, hxne]
          · rw [abs_of_neg (by linarith)] at hsep
            have h1 : ¬ (x ≤ b + ε) := by linarith
            have h2 : ¬ (x ≤ b - ε) := by linarith
            simp [h1, h2, hxne]
      have h1 := hrel D₁ (hfst_coords D₁ fun _ hp ↦ Multiset.mem_add.mpr (Or.inl hp))
        (hsnd_coords D₁ fun _ hq ↦ Multiset.mem_add.mpr (Or.inl hq))
      have h2 := hrel D₂ (hfst_coords D₂ fun _ hp ↦ Multiset.mem_add.mpr (Or.inr hp))
        (hsnd_coords D₂ fun _ hq ↦ Multiset.mem_add.mpr (Or.inr hq))
      have hb_le_M : b + ε ≤ Mtop := by dsimp only [Mtop]; linarith [le_max_left (b + ε) cMax]
      have heq1 := h (b + ε) Mtop hb_le_M hb_plus_notMem hMtop_notMem
      have heq2 := h (b - ε) Mtop (by linarith) hb_minus_notMem hMtop_notMem
      omega
    | coe d₀ =>
      have hbd₀ : b < d₀ := WithTop.coe_lt_coe.mp hlt
      let gapsD : Finset ℝ := (coords.filter (· ≠ d₀)).image fun y ↦ |d₀ - y|
      let allGaps : Finset ℝ := insert (d₀ - b) (gapsB ∪ gapsD)
      have hall_ne : allGaps.Nonempty := ⟨d₀ - b, Finset.mem_insert_self _ _⟩
      let ε : ℝ := allGaps.min' hall_ne / 3
      have hε_pos : 0 < ε := by
        have hmin_mem := allGaps.min'_mem hall_ne
        rcases Finset.mem_insert.mp hmin_mem with heq | hmem
        · dsimp only [ε]; linarith
        · rcases Finset.mem_union.mp hmem with hbg | hdg
          · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hbg
            have hne : b - x ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hx).2.symm
            have hpos : 0 < |b - x| := abs_pos.mpr hne
            dsimp only [ε]; linarith
          · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hdg
            have hne : d₀ - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hy).2.symm
            have hpos : 0 < |d₀ - y| := abs_pos.mpr hne
            dsimp only [ε]; linarith
      have hε_lt_db : 3 * ε ≤ d₀ - b := by
        have hle := allGaps.min'_le (d₀ - b) (Finset.mem_insert_self _ _)
        dsimp only [ε]; linarith
      have hε_sepB : ∀ z ∈ coords, z ≠ b → 3 * ε ≤ |b - z| := by
        intro z hz hzb
        have hle := allGaps.min'_le |b - z| (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzb⟩, rfl⟩)))
        dsimp only [ε]; linarith
      have hε_sepD : ∀ z ∈ coords, z ≠ d₀ → 3 * ε ≤ |d₀ - z| := by
        intro z hz hzd
        have hle := allGaps.min'_le |d₀ - z| (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzd⟩, rfl⟩)))
        dsimp only [ε]; linarith
      have hb_minus_notMem : b - ε ∉ S := fun hs ↦ by
        have hsep := hε_sepB (b - ε) (Finset.mem_union_right _ hs) (by linarith)
        rw [show b - (b - ε) = ε by ring, abs_of_pos hε_pos] at hsep; linarith
      have hb_plus_notMem : b + ε ∉ S := fun hs ↦ by
        have hsep := hε_sepB (b + ε) (Finset.mem_union_right _ hs) (by linarith)
        rw [show b - (b + ε) = -ε by ring, abs_neg, abs_of_pos hε_pos] at hsep; linarith
      have hd_minus_notMem : d₀ - ε ∉ S := fun hs ↦ by
        have hsep := hε_sepD (d₀ - ε) (Finset.mem_union_right _ hs) (by linarith)
        rw [show d₀ - (d₀ - ε) = ε by ring, abs_of_pos hε_pos] at hsep; linarith
      have hd_plus_notMem : d₀ + ε ∉ S := fun hs ↦ by
        have hsep := hε_sepD (d₀ + ε) (Finset.mem_union_right _ hs) (by linarith)
        rw [show d₀ - (d₀ + ε) = -ε by ring, abs_neg, abs_of_pos hε_pos] at hsep; linarith
      have hrel : ∀ D : ExtendedPersistenceDiagram,
          (∀ p ∈ D.points, p.1 ∈ coords) → (∀ q ∈ D.finitePoints, q.2 ∈ coords) →
          D.persistentCount (b + ε) (d₀ - ε) + D.persistentCount (b - ε) (d₀ + ε) =
            D.persistentCount (b + ε) (d₀ + ε) + D.persistentCount (b - ε) (d₀ - ε) +
              Multiset.count (b, (d₀ : WithTop ℝ)) D.points := by
        intro D hDC hDF
        simp only [persistentCount_def, card_filter_eq_sum_ite,
          Multiset.count_eq_card_filter_eq, sum_map_add]
        congr 1
        refine Multiset.map_congr rfl fun p hp ↦ ?_
        have hxp := hDC p hp
        rcases p with ⟨x, y⟩
        have hx_iff : (x ≤ b + ε ↔ x ≤ b) ∧ (x ≤ b - ε ↔ x < b) := by
          rcases eq_or_ne x b with rfl | hxb
          · exact ⟨by constructor <;> intro _ <;> linarith,
              by constructor <;> intro h' <;> linarith⟩
          · have hsep := hε_sepB x hxp hxb
            rcases lt_or_gt_of_ne hxb with hlt' | hgt'
            · rw [abs_of_pos (by linarith)] at hsep
              exact ⟨by constructor <;> intro _ <;> linarith,
                by constructor <;> intro _ <;> linarith⟩
            · rw [abs_of_neg (by linarith)] at hsep
              exact ⟨by constructor <;> intro h' <;> linarith,
                by constructor <;> intro h' <;> linarith⟩
        have hy_iff : (((d₀ - ε : ℝ) : WithTop ℝ) < y ↔ (d₀ : WithTop ℝ) ≤ y) ∧
            (((d₀ + ε : ℝ) : WithTop ℝ) < y ↔ (d₀ : WithTop ℝ) < y) := by
          induction y using WithTop.recTopCoe with
          | top =>
            exact ⟨⟨fun _ ↦ le_top, fun _ ↦ WithTop.coe_lt_top _⟩,
              ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ WithTop.coe_lt_top _⟩⟩
          | coe y₀ =>
            simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
            have hy₀ : y₀ ∈ coords := hDF (x, y₀) (mem_finitePoints.mpr hp)
            rcases eq_or_ne y₀ d₀ with rfl | hyd
            · exact ⟨by constructor <;> intro _ <;> linarith,
                by constructor <;> intro h' <;> linarith⟩
            · have hsep := hε_sepD y₀ hy₀ hyd
              rcases lt_or_gt_of_ne hyd with hlt' | hgt'
              · rw [abs_of_pos (by linarith)] at hsep
                exact ⟨by constructor <;> intro h' <;> linarith,
                  by constructor <;> intro h' <;> linarith⟩
              · rw [abs_of_neg (by linarith)] at hsep
                exact ⟨by constructor <;> intro _ <;> linarith,
                  by constructor <;> intro _ <;> linarith⟩
        simp only [hx_iff.1, hx_iff.2, hy_iff.1, hy_iff.2, Prod.mk.injEq]
        rcases lt_trichotomy x b with hxb | rfl | hxb <;>
          rcases lt_trichotomy (d₀ : WithTop ℝ) y with hdy | heqy | hdy
        · simp [hxb, hxb.le, hxb.ne', hdy, hdy.le]
        · subst heqy; simp [hxb, hxb.le, hxb.ne']
        · simp [not_le_of_gt hdy, not_lt_of_gt hdy, hdy.ne']
        · simp [hdy, hdy.le, hdy.ne]
        · subst heqy; simp
        · simp [not_le_of_gt hdy, not_lt_of_gt hdy, hdy.ne']
        · simp [not_le_of_gt hxb, not_lt_of_gt hxb, hxb.ne]
        · subst heqy; simp [not_le_of_gt hxb, not_lt_of_gt hxb, hxb.ne]
        · simp [not_le_of_gt hxb, not_lt_of_gt hxb, hxb.ne]
      have h1 := hrel D₁ (hfst_coords D₁ fun _ hp ↦ Multiset.mem_add.mpr (Or.inl hp))
        (hsnd_coords D₁ fun _ hq ↦ Multiset.mem_add.mpr (Or.inl hq))
      have h2 := hrel D₂ (hfst_coords D₂ fun _ hp ↦ Multiset.mem_add.mpr (Or.inr hp))
        (hsnd_coords D₂ fun _ hq ↦ Multiset.mem_add.mpr (Or.inr hq))
      have heq1 := h (b + ε) (d₀ - ε) (by linarith) hb_plus_notMem hd_minus_notMem
      have heq2 := h (b - ε) (d₀ + ε) (by linarith) hb_minus_notMem hd_plus_notMem
      have heq3 := h (b + ε) (d₀ + ε) (by linarith) hb_plus_notMem hd_plus_notMem
      have heq4 := h (b - ε) (d₀ - ε) (by linarith) hb_minus_notMem hd_minus_notMem
      omega
  · have h1 : q ∉ D₁.points := fun hq ↦ hlt (D₁.lt_of_mem q hq)
    have h2 : q ∉ D₂.points := fun hq ↦ hlt (D₂.lt_of_mem q hq)
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]

/-- Two extended persistence diagrams whose active-bar counts `persistentCount s t` coincide
for all `s ≤ t` are equal. -/
theorem eq_of_persistentCount_eq {D₁ D₂ : ExtendedPersistenceDiagram}
    (h : ∀ s t : ℝ, s ≤ t → D₁.persistentCount s t = D₂.persistentCount s t) :
    D₁ = D₂ :=
  eq_of_persistentCount_eq_off_finset ∅ fun s t hst _ _ ↦ h s t hst

end ExtendedPersistenceDiagram

end AlgebraicTopology
