module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension

/-!
# Coordinate Supports, Subset-Family Semantics, and Abraham-Flag Decompositions of Subcubes

This module develops coordinate-support partitions (`Subcube.zeroSet`, `Subcube.oneSet`,
`Subcube.zeros`, `Subcube.ones`, `Subcube.twos`), finite subset-family (`012`-row) semantics
(`Subcube.boolFunEquivFinset`, `Subcube.toFinsetFamily`, `Subcube.ofFinset`), and the
Abraham-Flag first-hit subcube decomposition (`Subcube.flagChild`, `Subcube.flagChildren`) on
canonical `Subcube ι`.

## Main declarations

- `Subcube.zeroSet`, `Subcube.oneSet`, `Subcube.zeros`, `Subcube.ones`, `Subcube.twos`:
  set-level and `Finset`-level partitions of coordinates into `0`-fixed (`some false`), `1`-fixed
  (`some true`), and free (`none`) coordinates.
- `Subcube.boolFunEquivFinset`, `Subcube.toFinsetFamily`, `Subcube.ofFinset`:
  canonical equivalence `(ι → Bool) ≃ Finset ι`, finite subset family represented by a subcube,
  and singleton-family subcube encoding a `Finset ι`.
- `Subcube.flagChild`, `Subcube.flagChildren`:
  Abraham-Flag first-hit subcubes along an ordered coordinate list `L : List ι`, partitioning the
  members of `c.toFinsetFamily` that intersect `L` into pairwise incompatible subcubes.
- `Subcube.exists_flagChildren_partition_fin_two`:
  concrete witness on `Fin 2` verifying that `flagChildren ⊤ [0, 1]` partitions the `3` nonempty
  subsets of `Fin 2` into `2` disjoint subcubes of cardinalities `2` and `1`.
-/

@[expose] public section

namespace Subcube

section CoordinateSupports
variable {ι : Type*}

/-- The set of coordinates fixed to `false` (`some false`) in a subcube `c`. -/
def zeroSet (c : Subcube ι) : Set ι := {i | c i = some false}

/-- Definitional expansion of `Subcube.zeroSet`. -/
lemma zeroSet_def (c : Subcube ι) : c.zeroSet = {i | c i = some false} := rfl

/-- Membership characterization for `Subcube.zeroSet`. -/
@[simp, grind =]
lemma mem_zeroSet_iff {c : Subcube ι} {i : ι} : i ∈ c.zeroSet ↔ c i = some false := Iff.rfl

/-- The set of coordinates fixed to `true` (`some true`) in a subcube `c`. -/
def oneSet (c : Subcube ι) : Set ι := {i | c i = some true}

/-- Definitional expansion of `Subcube.oneSet`. -/
lemma oneSet_def (c : Subcube ι) : c.oneSet = {i | c i = some true} := rfl

/-- Membership characterization for `Subcube.oneSet`. -/
@[simp, grind =]
lemma mem_oneSet_iff {c : Subcube ι} {i : ι} : i ∈ c.oneSet ↔ c i = some true := Iff.rfl

/-- `c.zeroSet` and `c.oneSet` are disjoint. -/
theorem disjoint_zeroSet_oneSet (c : Subcube ι) : Disjoint c.zeroSet c.oneSet :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ nomatch h0.symm.trans h1

/-- `c.zeroSet` and `c.freeSet` are disjoint. -/
theorem disjoint_zeroSet_freeSet (c : Subcube ι) : Disjoint c.zeroSet c.freeSet :=
  Set.disjoint_left.mpr fun _ h0 hf ↦ nomatch h0.symm.trans hf

/-- `c.oneSet` and `c.freeSet` are disjoint. -/
theorem disjoint_oneSet_freeSet (c : Subcube ι) : Disjoint c.oneSet c.freeSet :=
  Set.disjoint_left.mpr fun _ h1 hf ↦ nomatch h1.symm.trans hf

/-- The sets `c.zeroSet`, `c.oneSet`, and `c.freeSet` cover `Set.univ`. -/
theorem zeroSet_union_oneSet_union_freeSet (c : Subcube ι) :
    c.zeroSet ∪ c.oneSet ∪ c.freeSet = Set.univ := by
  ext i
  cases hc : c i with
  | none => simp [hc]
  | some b => cases b <;> simp [hc]

/-- Face inclusion `c₁ ≤ c₂` holds iff `c₂.zeroSet ⊆ c₁.zeroSet` and `c₂.oneSet ⊆ c₁.oneSet`. -/
theorem le_iff_zeroSet_subset_and_oneSet_subset {c₁ c₂ : Subcube ι} :
    c₁ ≤ c₂ ↔ c₂.zeroSet ⊆ c₁.zeroSet ∧ c₂.oneSet ⊆ c₁.oneSet := by
  rw [le_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i false hi, fun i hi ↦ h i true hi⟩, ?_⟩
  rintro ⟨h0, h1⟩ i (_ | _) hi
  · exact h0 hi
  · exact h1 hi

end CoordinateSupports

section FinsetSupports
variable {ι : Type*} [Fintype ι]

/-- The `Finset` of `0`-fixed coordinates `{i | c i = some false}` of `c`. -/
def zeros (c : Subcube ι) : Finset ι := Finset.univ.filter fun i ↦ c i = some false

/-- Definitional expansion of `Subcube.zeros`. -/
lemma zeros_def (c : Subcube ι) : c.zeros = Finset.univ.filter fun i ↦ c i = some false := rfl

/-- Membership characterization for `Subcube.zeros`. -/
@[simp, grind =]
lemma mem_zeros_iff {c : Subcube ι} {i : ι} : i ∈ c.zeros ↔ c i = some false := by simp [zeros_def]

/-- Coercing `c.zeros` to `Set ι` recovers `c.zeroSet`. -/
@[simp]
theorem coe_zeros (c : Subcube ι) : (c.zeros : Set ι) = c.zeroSet := by ext i; simp

/-- The `Finset` of `1`-fixed coordinates `{i | c i = some true}` of `c`. -/
def ones (c : Subcube ι) : Finset ι := Finset.univ.filter fun i ↦ c i = some true

/-- Definitional expansion of `Subcube.ones`. -/
lemma ones_def (c : Subcube ι) : c.ones = Finset.univ.filter fun i ↦ c i = some true := rfl

/-- Membership characterization for `Subcube.ones`. -/
@[simp, grind =]
lemma mem_ones_iff {c : Subcube ι} {i : ι} : i ∈ c.ones ↔ c i = some true := by simp [ones_def]

/-- Coercing `c.ones` to `Set ι` recovers `c.oneSet`. -/
@[simp]
theorem coe_ones (c : Subcube ι) : (c.ones : Set ι) = c.oneSet := by ext i; simp

/-- The `Finset` of free (`*` / `2`) coordinates `{i | c i = none}` of `c`. -/
def twos (c : Subcube ι) : Finset ι := Finset.univ.filter fun i ↦ c i = none

/-- Definitional expansion of `Subcube.twos`. -/
lemma twos_def (c : Subcube ι) : c.twos = Finset.univ.filter fun i ↦ c i = none := rfl

/-- Membership characterization for `Subcube.twos`. -/
@[simp, grind =]
lemma mem_twos_iff {c : Subcube ι} {i : ι} : i ∈ c.twos ↔ c i = none := by simp [twos_def]

/-- Coercing `c.twos` to `Set ι` recovers `c.freeSet`. -/
@[simp]
theorem coe_twos (c : Subcube ι) : (c.twos : Set ι) = c.freeSet := by ext i; simp

/-- Over `[Fintype ι]`, the cardinality of `c.twos` equals the combinatorial dimension `c.dim`. -/
theorem card_twos_eq_dim (c : Subcube ι) : c.twos.card = c.dim := by
  rw [dim_def, ← coe_twos, Set.ncard_coe_finset]

/-- `c.zeros` and `c.ones` are disjoint. -/
theorem disjoint_zeros_ones (c : Subcube ι) : Disjoint c.zeros c.ones :=
  Finset.disjoint_coe.mp (by rw [coe_zeros, coe_ones]; exact c.disjoint_zeroSet_oneSet)

/-- `c.zeros` and `c.twos` are disjoint. -/
theorem disjoint_zeros_twos (c : Subcube ι) : Disjoint c.zeros c.twos :=
  Finset.disjoint_coe.mp (by rw [coe_zeros, coe_twos]; exact c.disjoint_zeroSet_freeSet)

/-- `c.ones` and `c.twos` are disjoint. -/
theorem disjoint_ones_twos (c : Subcube ι) : Disjoint c.ones c.twos :=
  Finset.disjoint_coe.mp (by rw [coe_ones, coe_twos]; exact c.disjoint_oneSet_freeSet)

/-- The `Finset`s `c.zeros`, `c.ones`, and `c.twos` partition `Finset.univ`. -/
theorem zeros_union_ones_union_twos [DecidableEq ι] (c : Subcube ι) :
    c.zeros ∪ c.ones ∪ c.twos = Finset.univ :=
  Finset.coe_injective (by
    rw [Finset.coe_union, Finset.coe_union, coe_zeros, coe_ones, coe_twos, Finset.coe_univ,
      c.zeroSet_union_oneSet_union_freeSet])

/-- The cardinalities of `c.zeros`, `c.ones`, and `c.twos` sum to `Fintype.card ι`. -/
theorem card_zeros_add_card_ones_add_card_twos (c : Subcube ι) :
    c.zeros.card + c.ones.card + c.twos.card = Fintype.card ι := by
  classical
  have hdisj₁₂ : Disjoint (c.zeros ∪ c.ones) c.twos :=
    Finset.disjoint_union_left.mpr ⟨c.disjoint_zeros_twos, c.disjoint_ones_twos⟩
  rw [← Finset.card_union_of_disjoint c.disjoint_zeros_ones,
    ← Finset.card_union_of_disjoint hdisj₁₂, c.zeros_union_ones_union_twos, Finset.card_univ]

/-- The top subcube `⊤` has no `0`-fixed coordinates. -/
@[simp]
theorem zeros_top : (⊤ : Subcube ι).zeros = ∅ := by ext i; simp

/-- The top subcube `⊤` has no `1`-fixed coordinates. -/
@[simp]
theorem ones_top : (⊤ : Subcube ι).ones = ∅ := by ext i; simp

/-- Every coordinate belongs to `(⊤ : Subcube ι).twos`. -/
@[simp]
theorem twos_top : (⊤ : Subcube ι).twos = Finset.univ := by ext i; simp

/-- Over `[Fintype ι]`, `c₁ ≤ c₂` holds iff `c₂.zeros ⊆ c₁.zeros` and `c₂.ones ⊆ c₁.ones`. -/
theorem le_iff_zeros_subset_and_ones_subset {c₁ c₂ : Subcube ι} :
    c₁ ≤ c₂ ↔ c₂.zeros ⊆ c₁.zeros ∧ c₂.ones ⊆ c₁.ones := by
  rw [le_iff_zeroSet_subset_and_oneSet_subset, ← coe_zeros, ← coe_zeros, ← coe_ones, ← coe_ones,
    Finset.coe_subset, Finset.coe_subset]

/-- Over `[Fintype ι]`, two subcubes are compatible iff neither fixes a coordinate to `0` that the
other fixes to `1`. -/
theorem compatible_iff_disjoint_zeros_ones {c₁ c₂ : Subcube ι} :
    c₁.Compatible c₂ ↔ Disjoint c₁.zeros c₂.ones ∧ Disjoint c₁.ones c₂.zeros := by
  rw [compatible_iff, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨fun i h0 h1 ↦ ?_, fun i h1 h0 ↦ ?_⟩
    · exact Bool.false_ne_true (h i false true (mem_zeros_iff.mp h0) (mem_ones_iff.mp h1))
    · exact Bool.false_ne_true (h i true false (mem_ones_iff.mp h1) (mem_zeros_iff.mp h0)).symm
  · rintro ⟨h01, h10⟩ i (_ | _) (_ | _) hc₁ hc₂
    · rfl
    · exact (h01 (mem_zeros_iff.mpr hc₁) (mem_ones_iff.mpr hc₂)).elim
    · exact (h10 (mem_ones_iff.mpr hc₁) (mem_zeros_iff.mpr hc₂)).elim
    · rfl

end FinsetSupports

section SubsetFamily

/-- The singleton-family (`0`-dimensional) subcube encoding a finite subset `X : Finset ι` via its
indicator `i ↦ some (decide (i ∈ X))`. -/
def ofFinset {ι : Type*} [DecidableEq ι] (X : Finset ι) : Subcube ι :=
  ⟨fun i ↦ some (decide (i ∈ X))⟩

/-- Definitional expansion of `Subcube.ofFinset`. -/
lemma ofFinset_def {ι : Type*} [DecidableEq ι] (X : Finset ι) :
    ofFinset X = ⟨fun i ↦ some (decide (i ∈ X))⟩ := rfl

/-- Coordinatewise evaluation of `Subcube.ofFinset`. -/
@[simp, grind =]
lemma ofFinset_apply {ι : Type*} [DecidableEq ι] (X : Finset ι) (i : ι) :
    ofFinset X i = some (decide (i ∈ X)) := rfl

section FintypeSubsetFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical equivalence between Boolean indicator vectors `ι → Bool` and finite subsets
`Finset ι`, sending `x` to `{i | x i = true}` and `X` to `fun i ↦ decide (i ∈ X)`. -/
def boolFunEquivFinset : (ι → Bool) ≃ Finset ι where
  toFun x := Finset.univ.filter fun i ↦ x i = true
  invFun X i := decide (i ∈ X)
  left_inv x := funext fun i ↦ by simp
  right_inv X := by ext i; simp

/-- Forward evaluation of `Subcube.boolFunEquivFinset`. -/
lemma boolFunEquivFinset_apply (x : ι → Bool) :
    boolFunEquivFinset x = Finset.univ.filter fun i ↦ x i = true := rfl

/-- Membership in `boolFunEquivFinset x` holds iff `x i = true`. -/
@[simp, grind =]
lemma mem_boolFunEquivFinset_iff {x : ι → Bool} {i : ι} :
    i ∈ boolFunEquivFinset x ↔ x i = true := by simp [boolFunEquivFinset]

/-- Inverse evaluation of `Subcube.boolFunEquivFinset` at coordinate `i`. -/
@[simp, grind =]
lemma boolFunEquivFinset_symm_apply (X : Finset ι) (i : ι) :
    boolFunEquivFinset.symm X i = decide (i ∈ X) := rfl

/-- The finite family of subsets `X : Finset ι` represented by a `012`-row `c : Subcube ι`, namely
those `X` satisfying `c.ones ⊆ X` and `X ⊆ c.ones ∪ c.twos`. -/
def toFinsetFamily (c : Subcube ι) : Finset (Finset ι) :=
  Finset.univ.filter fun X ↦ c.ones ⊆ X ∧ X ⊆ c.ones ∪ c.twos

/-- Definitional expansion of `Subcube.toFinsetFamily`. -/
lemma toFinsetFamily_def (c : Subcube ι) :
    c.toFinsetFamily = Finset.univ.filter fun X ↦ c.ones ⊆ X ∧ X ⊆ c.ones ∪ c.twos := rfl

/-- Membership characterization for `Subcube.toFinsetFamily` via upper and lower bounds. -/
@[simp, grind =]
theorem mem_toFinsetFamily_iff {c : Subcube ι} {X : Finset ι} :
    X ∈ c.toFinsetFamily ↔ c.ones ⊆ X ∧ X ⊆ c.ones ∪ c.twos := by simp [toFinsetFamily_def]

/-- `X` belongs to `c.toFinsetFamily` iff `c.ones ⊆ X` and `c.zeros` is disjoint from `X`. -/
theorem mem_toFinsetFamily_iff_disjoint {c : Subcube ι} {X : Finset ι} :
    X ∈ c.toFinsetFamily ↔ c.ones ⊆ X ∧ Disjoint c.zeros X := by
  rw [mem_toFinsetFamily_iff]
  refine and_congr_right' ⟨fun hsub ↦ Finset.disjoint_left.mpr fun i h0 hiX ↦ ?_,
    fun hdisj i hiX ↦ ?_⟩
  · rcases Finset.mem_union.mp (hsub hiX) with h1 | h2
    · exact Finset.disjoint_left.mp c.disjoint_zeros_ones h0 h1
    · exact Finset.disjoint_left.mp c.disjoint_zeros_twos h0 h2
  · have hi : i ∈ c.zeros ∪ c.ones ∪ c.twos :=
      c.zeros_union_ones_union_twos.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hi with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact (Finset.disjoint_left.mp hdisj h0 hiX).elim
      · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ h2

/-- `X` belongs to `c.toFinsetFamily` iff its indicator vector `boolFunEquivFinset.symm X` belongs
to `c.verts`. -/
theorem mem_toFinsetFamily_iff_mem_verts {c : Subcube ι} {X : Finset ι} :
    X ∈ c.toFinsetFamily ↔ boolFunEquivFinset.symm X ∈ c.verts := by
  rw [mem_toFinsetFamily_iff_disjoint, mem_verts_iff, Finset.subset_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨h1, h0⟩ i (_ | _) hci
    · simp [h0 (mem_zeros_iff.mpr hci)]
    · simp [h1 (mem_ones_iff.mpr hci)]
  · intro hv
    refine ⟨fun i hi ↦ ?_, fun i h0 hiX ↦ ?_⟩
    · simpa using hv i true (mem_ones_iff.mp hi)
    · have h := hv i false (mem_zeros_iff.mp h0)
      simp [hiX] at h

/-- The lower corner `c.ones` belongs to `c.toFinsetFamily`. -/
theorem ones_mem_toFinsetFamily (c : Subcube ι) : c.ones ∈ c.toFinsetFamily :=
  mem_toFinsetFamily_iff.mpr ⟨Finset.Subset.refl _, Finset.subset_union_left⟩

/-- The upper corner `c.ones ∪ c.twos` belongs to `c.toFinsetFamily`. -/
theorem ones_union_twos_mem_toFinsetFamily (c : Subcube ι) :
    c.ones ∪ c.twos ∈ c.toFinsetFamily :=
  mem_toFinsetFamily_iff.mpr ⟨Finset.subset_union_left, Finset.Subset.refl _⟩

/-- Every subcube represents a nonempty finite family of subsets. -/
theorem toFinsetFamily_nonempty (c : Subcube ι) : c.toFinsetFamily.Nonempty :=
  ⟨c.ones, c.ones_mem_toFinsetFamily⟩

/-- No subcube represents the empty subset family `∅`. -/
theorem toFinsetFamily_ne_empty (c : Subcube ι) : c.toFinsetFamily ≠ ∅ :=
  c.toFinsetFamily_nonempty.ne_empty

/-- Every member of `c.toFinsetFamily` contains `c.ones`. -/
theorem ones_subset_of_mem_toFinsetFamily {c : Subcube ι} {X : Finset ι}
    (hX : X ∈ c.toFinsetFamily) : c.ones ⊆ X :=
  (mem_toFinsetFamily_iff.mp hX).1

/-- `c.ones` is the least element of `(c.toFinsetFamily : Set (Finset ι))` under inclusion. -/
theorem isLeast_ones_toFinsetFamily (c : Subcube ι) :
    IsLeast (c.toFinsetFamily : Set (Finset ι)) c.ones :=
  ⟨c.ones_mem_toFinsetFamily, fun _ hX ↦ ones_subset_of_mem_toFinsetFamily hX⟩

/-- The top subcube `⊤` represents the full power set `Finset.univ : Finset (Finset ι)`. -/
@[simp]
theorem toFinsetFamily_top : (⊤ : Subcube ι).toFinsetFamily = Finset.univ := by ext X; simp

private lemma toFinsetFamily_eq_image_powerset (c : Subcube ι) :
    c.toFinsetFamily = c.twos.powerset.image (fun S ↦ c.ones ∪ S) := by
  ext X
  simp only [mem_toFinsetFamily_iff, Finset.mem_image, Finset.mem_powerset]
  refine ⟨fun ⟨h1, hsub⟩ ↦ ⟨X \ c.ones, ?_, Finset.union_sdiff_of_subset h1⟩, ?_⟩
  · intro i hi
    rw [Finset.mem_sdiff] at hi
    exact (Finset.mem_union.mp (hsub hi.1)).resolve_left hi.2
  · rintro ⟨S, hS, rfl⟩
    exact ⟨Finset.subset_union_left,
      Finset.union_subset Finset.subset_union_left (hS.trans Finset.subset_union_right)⟩

/-- The subset family `c.toFinsetFamily` has cardinality `2 ^ c.twos.card`. -/
theorem card_toFinsetFamily (c : Subcube ι) : c.toFinsetFamily.card = 2 ^ c.twos.card := by
  rw [toFinsetFamily_eq_image_powerset, Finset.card_image_of_injOn, Finset.card_powerset]
  intro S₁ hS₁ S₂ hS₂ h
  change c.ones ∪ S₁ = c.ones ∪ S₂ at h
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext i
  constructor <;> intro hi
  · have hi_not_ones : i ∉ c.ones := Finset.disjoint_right.mp c.disjoint_ones_twos (hS₁ hi)
    have hi_union : i ∈ c.ones ∪ S₂ := h ▸ Finset.mem_union_right _ hi
    exact (Finset.mem_union.mp hi_union).resolve_left hi_not_ones
  · have hi_not_ones : i ∉ c.ones := Finset.disjoint_right.mp c.disjoint_ones_twos (hS₂ hi)
    have hi_union : i ∈ c.ones ∪ S₁ := h.symm ▸ Finset.mem_union_right _ hi
    exact (Finset.mem_union.mp hi_union).resolve_left hi_not_ones

/-- Face inclusion `c₁ ≤ c₂` holds iff `c₁.toFinsetFamily ⊆ c₂.toFinsetFamily`. -/
theorem le_iff_toFinsetFamily_subset {c₁ c₂ : Subcube ι} :
    c₁ ≤ c₂ ↔ c₁.toFinsetFamily ⊆ c₂.toFinsetFamily := by
  rw [le_iff_verts_subset]
  constructor
  · intro h X hX
    exact mem_toFinsetFamily_iff_mem_verts.mpr (h (mem_toFinsetFamily_iff_mem_verts.mp hX))
  · intro h x hx
    have hX := h (mem_toFinsetFamily_iff_mem_verts.mpr
      ((boolFunEquivFinset.symm_apply_apply x).symm ▸ hx))
    simpa using mem_toFinsetFamily_iff_mem_verts.mp hX

/-- A subcube is uniquely determined by its finite subset family `toFinsetFamily`. -/
theorem toFinsetFamily_injective : Function.Injective (@toFinsetFamily ι _ _) :=
  fun _ _ h ↦ le_antisymm
    (le_iff_toFinsetFamily_subset.mpr h.subset)
    (le_iff_toFinsetFamily_subset.mpr h.symm.subset)

/-- Two subcubes have disjoint subset families iff they are incompatible. -/
theorem disjoint_toFinsetFamily_iff_not_compatible {c₁ c₂ : Subcube ι} :
    Disjoint c₁.toFinsetFamily c₂.toFinsetFamily ↔ ¬ c₁.Compatible c₂ := by
  rw [compatible_iff_verts_inter_nonempty, ← not_iff_not, not_not, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨X, hX₁, hX₂⟩
    exact ⟨boolFunEquivFinset.symm X, mem_toFinsetFamily_iff_mem_verts.mp hX₁,
      mem_toFinsetFamily_iff_mem_verts.mp hX₂⟩
  · rintro ⟨x, hx₁, hx₂⟩
    refine ⟨boolFunEquivFinset x, ?_, ?_⟩
    · rw [mem_toFinsetFamily_iff_mem_verts, boolFunEquivFinset.symm_apply_apply]
      exact hx₁
    · rw [mem_toFinsetFamily_iff_mem_verts, boolFunEquivFinset.symm_apply_apply]
      exact hx₂

/-- The `0`-fixed coordinate set of `ofFinset X` is `Finset.univ \ X`. -/
@[simp]
theorem zeros_ofFinset (X : Finset ι) : (ofFinset X).zeros = Finset.univ \ X := by ext i; simp

/-- The `1`-fixed coordinate set of `ofFinset X` is `X`. -/
@[simp]
theorem ones_ofFinset (X : Finset ι) : (ofFinset X).ones = X := by ext i; simp

/-- `ofFinset X` has no free coordinates (`twos = ∅`). -/
@[simp]
theorem twos_ofFinset (X : Finset ι) : (ofFinset X).twos = ∅ := by ext i; simp

/-- The subset family represented by `ofFinset X` is the singleton `{X}`. -/
@[simp]
theorem toFinsetFamily_ofFinset (X : Finset ι) : (ofFinset X).toFinsetFamily = {X} := by
  ext Y
  simp [Finset.Subset.antisymm_iff, eq_comm]

end FintypeSubsetFamily

end SubsetFamily

private lemma getElem_mem_take_of_lt {ι : Type*} {L : List ι} {j k : Fin L.length}
    (hjk : j.val < k.val) : L[j] ∈ L.take k.val :=
  List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hjk j.isLt, rfl⟩

section AbrahamFlag
variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th Abraham-Flag first-hit subcube of `c` along an ordered coordinate list `L`:
coordinate `L[k]` is fixed to `true`, all earlier coordinates in `L.take k` are fixed to `false`,
and all other coordinates retain their assignment in `c`. -/
def flagChild (c : Subcube ι) (L : List ι) (k : Fin L.length) : Subcube ι :=
  ⟨fun i ↦ if i = L[k] then some true else if i ∈ L.take k then some false else c i⟩

/-- Definitional expansion of `Subcube.flagChild`. -/
lemma flagChild_def (c : Subcube ι) (L : List ι) (k : Fin L.length) :
    c.flagChild L k =
      ⟨fun i ↦ if i = L[k] then some true else if i ∈ L.take k then some false else c i⟩ := rfl

/-- Coordinatewise evaluation of `Subcube.flagChild`. -/
lemma flagChild_apply (c : Subcube ι) (L : List ι) (k : Fin L.length) (i : ι) :
    c.flagChild L k i =
      if i = L[k] then some true else if i ∈ L.take k then some false else c i := rfl

/-- Ordered list of Abraham-Flag first-hit subcubes of `c` along `L : List ι`. -/
def flagChildren (c : Subcube ι) (L : List ι) : List (Subcube ι) :=
  (List.finRange L.length).map (c.flagChild L)

/-- Definitional expansion of `Subcube.flagChildren`. -/
lemma flagChildren_def (c : Subcube ι) (L : List ι) :
    c.flagChildren L = (List.finRange L.length).map (c.flagChild L) := rfl

/-- The list `c.flagChildren L` has length `L.length`. -/
@[simp]
theorem length_flagChildren (c : Subcube ι) (L : List ι) :
    (c.flagChildren L).length = L.length := by simp [flagChildren_def]

/-- Membership in `c.flagChildren L` holds iff the subcube equals `c.flagChild L k` for some index
`k : Fin L.length`. -/
theorem mem_flagChildren_iff {c d : Subcube ι} {L : List ι} :
    d ∈ c.flagChildren L ↔ ∃ k : Fin L.length, c.flagChild L k = d := by simp [flagChildren_def]

/-- At coordinate `L[k.val]`, `c.flagChild L k` evaluates to `some true`. -/
@[simp, grind =]
theorem flagChild_apply_self (c : Subcube ι) (L : List ι) (k : Fin L.length) :
    c.flagChild L k L[k.val] = some true := by simp [flagChild_apply]

/-- When `L` is duplicate-free, `c.flagChild L k` fixes every earlier coordinate `L[j]`
(`j.val < k.val`) to `some false`. -/
theorem flagChild_apply_of_lt (c : Subcube ι) {L : List ι} (hL_nodup : L.Nodup)
    {j k : Fin L.length} (hjk : j.val < k.val) :
    c.flagChild L k L[j] = some false := by
  have hne : L[j.val] ≠ L[k.val] := fun heq ↦
    hjk.ne ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
  have hmem : L[j.val] ∈ L.take k.val := getElem_mem_take_of_lt hjk
  rw [flagChild_apply]
  change (if L[j.val] = L[k.val] then some true else
    if L[j.val] ∈ L.take k.val then some false else c L[j.val]) = some false
  rw [ite_eq_right hne, ite_eq_left hmem]

/-- Outside the prefix `L.take (k.val + 1)`, `c.flagChild L k` agrees with `c`. -/
theorem flagChild_apply_of_notMem_take_succ (c : Subcube ι) (L : List ι) (k : Fin L.length)
    {i : ι} (hi : i ∉ L.take (k.val + 1)) :
    c.flagChild L k i = c i := by
  rw [List.take_add_one, List.getElem?_eq_getElem k.isLt] at hi
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hi
  rw [flagChild_apply]
  change (if i = L[k.val] then some true else if i ∈ L.take k.val then some false else c i) = c i
  rw [ite_eq_right hi.2, ite_eq_right hi.1]

/-- If every coordinate in `L` is free in `c`, then `c.flagChild L k ≤ c`. -/
theorem flagChild_le {c : Subcube ι} {L : List ι} (hL_free : ∀ a ∈ L, c a = none)
    (k : Fin L.length) : c.flagChild L k ≤ c := by
  intro i b hci
  have hi_not_L : i ∉ L := fun hiL ↦ nomatch hci.symm.trans (hL_free i hiL)
  have hi_not_take : i ∉ L.take (k.val + 1) := fun h ↦ hi_not_L (List.mem_of_mem_take h)
  rw [c.flagChild_apply_of_notMem_take_succ L k hi_not_take]
  exact hci

/-- Distinct Abraham-Flag children along a duplicate-free list `L` are incompatible. -/
theorem not_compatible_flagChild (c : Subcube ι) {L : List ι} (hL_nodup : L.Nodup)
    {k₁ k₂ : Fin L.length} (hne : k₁ ≠ k₂) :
    ¬ (c.flagChild L k₁).Compatible (c.flagChild L k₂) := by
  rw [not_compatible_iff_exists_coord]
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact ⟨L[k₁], true, false, c.flagChild_apply_self L k₁,
      c.flagChild_apply_of_lt hL_nodup hlt, Bool.false_ne_true.symm⟩
  · exact (hne (Fin.ext heq)).elim
  · exact ⟨L[k₂], false, true, c.flagChild_apply_of_lt hL_nodup hgt,
      c.flagChild_apply_self L k₂, Bool.false_ne_true⟩

/-- Along a duplicate-free list `L`, `c.flagChildren L` is pairwise incompatible. -/
theorem pairwise_not_compatible_flagChildren (c : Subcube ι) {L : List ι} (hL_nodup : L.Nodup) :
    (c.flagChildren L).Pairwise (fun d₁ d₂ ↦ ¬ d₁.Compatible d₂) := by
  rw [flagChildren_def, List.pairwise_map]
  exact (List.nodup_finRange L.length).imp fun hne ↦ c.not_compatible_flagChild hL_nodup hne

/-- Along a duplicate-free list `L`, `c.flagChildren L` contains no duplicate subcubes. -/
theorem nodup_flagChildren (c : Subcube ι) {L : List ι} (hL_nodup : L.Nodup) :
    (c.flagChildren L).Nodup := by
  refine List.Pairwise.imp ?_ (c.pairwise_not_compatible_flagChildren hL_nodup)
  intro d₁ d₂ hnc heq
  exact hnc (heq ▸ compatible_refl d₁)

section FintypeAbrahamFlag
variable [Fintype ι]

/-- `L[k]` belongs to `(c.flagChild L k).ones`. -/
theorem mem_ones_flagChild_self (c : Subcube ι) (L : List ι) (k : Fin L.length) :
    L[k] ∈ (c.flagChild L k).ones :=
  mem_ones_iff.mpr (c.flagChild_apply_self L k)

/-- When `L` consists of free coordinates of `c`, `(c.flagChild L k).ones` equals
`insert L[k] c.ones`. -/
theorem ones_flagChild {c : Subcube ι} {L : List ι} (hL_free : ∀ a ∈ L, c a = none)
    (k : Fin L.length) :
    (c.flagChild L k).ones = insert L[k] c.ones := by
  ext i
  rw [mem_ones_iff, Finset.mem_insert, mem_ones_iff, flagChild_apply]
  change (if i = L[k.val] then some true else if i ∈ L.take k.val then some false else c i) =
    some true ↔ i = L[k.val] ∨ c i = some true
  by_cases hik : i = L[k.val]
  · simp [hik]
  · rw [ite_eq_right hik]
    by_cases hit : i ∈ L.take k.val
    · simp [hik, hit, hL_free i (List.mem_of_mem_take hit)]
    · simp [hik, hit]

/-- When `L` is duplicate-free and consists of free coordinates of `c`, `(c.flagChild L k).zeros`
equals `c.zeros ∪ (L.take k.val).toFinset`. -/
theorem zeros_flagChild {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) (k : Fin L.length) :
    (c.flagChild L k).zeros = c.zeros ∪ (L.take k.val).toFinset := by
  ext i
  rw [mem_zeros_iff, Finset.mem_union, mem_zeros_iff, List.mem_toFinset, flagChild_apply]
  change (if i = L[k.val] then some true else if i ∈ L.take k.val then some false else c i) =
    some false ↔ c i = some false ∨ i ∈ L.take k.val
  by_cases hik : i = L[k.val]
  · subst hik
    have hnot_take : L[k.val] ∉ L.take k.val := by
      rw [List.mem_take_iff_getElem]
      rintro ⟨j, hj, heq⟩
      have hjk : j < k.val := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      exact hjk.ne ((List.Nodup.getElem_inj_iff hL_nodup (i := j) (hi := hjk.trans k.isLt)
        (j := k.val) (hj := k.isLt)).mp heq)
    simp [hnot_take, hL_free L[k.val] (List.getElem_mem k.isLt)]
  · rw [ite_eq_right hik]
    by_cases hit : i ∈ L.take k.val <;> simp [hit]

/-- `(c.flagChild L k).twos` equals `c.twos \ (L.take (k.val + 1)).toFinset`. -/
theorem twos_flagChild (c : Subcube ι) (L : List ι) (k : Fin L.length) :
    (c.flagChild L k).twos = c.twos \ (L.take (k.val + 1)).toFinset := by
  ext i
  rw [mem_twos_iff, Finset.mem_sdiff, mem_twos_iff, List.mem_toFinset, List.take_add_one,
    List.getElem?_eq_getElem k.isLt, flagChild_apply]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
  change (if i = L[k.val] then some true else if i ∈ L.take k.val then some false else c i) =
    none ↔ c i = none ∧ i ∉ L.take k.val ∧ i ≠ L[k.val]
  by_cases hik : i = L[k.val]
  · simp [hik]
  · rw [ite_eq_right hik]
    by_cases hit : i ∈ L.take k.val <;> simp [hik, hit]

/-- Along a duplicate-free list `L` of free coordinates of `c`, `c.flagChild L k` drops the number
of free coordinates by `k.val + 1`. -/
theorem card_twos_flagChild {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) (k : Fin L.length) :
    (c.flagChild L k).twos.card + (k.val + 1) = c.twos.card := by
  have hsub : (L.take (k.val + 1)).toFinset ⊆ c.twos := fun i hi ↦
    mem_twos_iff.mpr (hL_free i (List.mem_of_mem_take (List.mem_toFinset.mp hi)))
  have hcard_take : (L.take (k.val + 1)).toFinset.card = k.val + 1 := by
    rw [List.toFinset_card_of_nodup hL_nodup.take, List.length_take,
      Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)]
  rw [c.twos_flagChild L k]
  calc
    (c.twos \ (L.take (k.val + 1)).toFinset).card + (k.val + 1)
        = (c.twos \ (L.take (k.val + 1)).toFinset).card +
            (L.take (k.val + 1)).toFinset.card := by rw [hcard_take]
    _ = c.twos.card := Finset.card_sdiff_add_card_eq_card hsub

/-- Along a duplicate-free list `L` of free coordinates of `c`, `c.flagChild L k` has strictly
fewer free coordinates than `c`. -/
theorem card_twos_flagChild_lt {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) (k : Fin L.length) :
    (c.flagChild L k).twos.card < c.twos.card := by
  have h := card_twos_flagChild hL_nodup hL_free k
  omega

/-- First-hit membership characterization for `(c.flagChild L k).toFinsetFamily`: when `L` is
duplicate-free and consists of free coordinates of `c`, `X` belongs to
`(c.flagChild L k).toFinsetFamily` iff `X ∈ c.toFinsetFamily`, `L[k] ∈ X`, and `L[j] ∉ X` for all
`j < k`. -/
theorem mem_toFinsetFamily_flagChild_iff {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) (k : Fin L.length) {X : Finset ι} :
    X ∈ (c.flagChild L k).toFinsetFamily ↔
      X ∈ c.toFinsetFamily ∧ L[k] ∈ X ∧ ∀ j : Fin L.length, j.val < k.val → L[j] ∉ X := by
  rw [mem_toFinsetFamily_iff_disjoint, mem_toFinsetFamily_iff_disjoint,
    ones_flagChild hL_free k, zeros_flagChild hL_nodup hL_free k,
    Finset.insert_subset_iff, Finset.disjoint_union_left]
  constructor
  · rintro ⟨⟨hkX, h1X⟩, h0X, htakeX⟩
    refine ⟨⟨h1X, h0X⟩, hkX, fun j hjk hjX ↦ ?_⟩
    exact Finset.disjoint_left.mp htakeX (List.mem_toFinset.mpr (getElem_mem_take_of_lt hjk)) hjX
  · rintro ⟨⟨h1X, h0X⟩, hkX, hprev⟩
    refine ⟨⟨hkX, h1X⟩, h0X, Finset.disjoint_left.mpr fun a ha haX ↦ ?_⟩
    rw [List.mem_toFinset, List.mem_take_iff_getElem] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    have hjk : j < k.val := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    exact hprev ⟨j, hjk.trans k.isLt⟩ hjk haX

/-- A subset `X` belongs to `d.toFinsetFamily` for some `d ∈ c.flagChildren L` iff
`X ∈ c.toFinsetFamily` and `X` intersects `L`. -/
theorem exists_mem_flagChildren_iff {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) {X : Finset ι} :
    (∃ d ∈ c.flagChildren L, X ∈ d.toFinsetFamily) ↔
      X ∈ c.toFinsetFamily ∧ ∃ a ∈ L, a ∈ X := by
  constructor
  · rintro ⟨d, hd, hXd⟩
    obtain ⟨k, rfl⟩ := mem_flagChildren_iff.mp hd
    obtain ⟨hXc, hkX, _⟩ := (mem_toFinsetFamily_flagChild_iff hL_nodup hL_free k).mp hXd
    exact ⟨hXc, L[k], List.getElem_mem k.isLt, hkX⟩
  · rintro ⟨hXc, a, haL, haX⟩
    classical
    let p : ℕ → Prop := fun n ↦ ∃ hn : n < L.length, L[n] ∈ X
    have hp_ex : ∃ n, p n := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp haL
      exact ⟨k, hk, haX⟩
    let m := Nat.find hp_ex
    obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hp_ex
    let km : Fin L.length := ⟨m, hm_lt⟩
    refine ⟨c.flagChild L km, mem_flagChildren_iff.mpr ⟨km, rfl⟩, ?_⟩
    rw [mem_toFinsetFamily_flagChild_iff hL_nodup hL_free km]
    exact ⟨hXc, hm_mem, fun j hjm hjX ↦ Nat.find_min hp_ex hjm ⟨j.isLt, hjX⟩⟩

/-- Union identity for the Abraham-Flag decomposition: the union of `d.toFinsetFamily` over
`d ∈ (c.flagChildren L).toFinset` equals the family of members of `c.toFinsetFamily` that intersect
`L`. -/
theorem biUnion_toFinsetFamily_flagChildren {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) :
    (c.flagChildren L).toFinset.biUnion toFinsetFamily =
      c.toFinsetFamily.filter (fun X ↦ ∃ a ∈ L, a ∈ X) := by
  ext X
  simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
  exact exists_mem_flagChildren_iff hL_nodup hL_free

/-- Cardinality sum identity for the Abraham-Flag decomposition: summing `d.toFinsetFamily.card`
across `c.flagChildren L` counts the members of `c.toFinsetFamily` that intersect `L`. -/
theorem sum_card_toFinsetFamily_flagChildren {c : Subcube ι} {L : List ι} (hL_nodup : L.Nodup)
    (hL_free : ∀ a ∈ L, c a = none) :
    ((c.flagChildren L).map fun d ↦ d.toFinsetFamily.card).sum =
      (c.toFinsetFamily.filter (fun X ↦ ∃ a ∈ L, a ∈ X)).card := by
  have hnodup := c.nodup_flagChildren hL_nodup
  have hdisj : ((c.flagChildren L).toFinset : Set (Subcube ι)).PairwiseDisjoint toFinsetFamily := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_coe, List.mem_toFinset, mem_flagChildren_iff] at hd₁ hd₂
    obtain ⟨k₁, rfl⟩ := hd₁
    obtain ⟨k₂, rfl⟩ := hd₂
    change Disjoint (c.flagChild L k₁).toFinsetFamily (c.flagChild L k₂).toFinsetFamily
    rw [disjoint_toFinsetFamily_iff_not_compatible]
    exact c.not_compatible_flagChild hL_nodup fun hk ↦ hne (hk ▸ rfl)
  rw [← biUnion_toFinsetFamily_flagChildren hL_nodup hL_free, Finset.card_biUnion hdisj,
    List.sum_toFinset _ hnodup]

end FintypeAbrahamFlag

end AbrahamFlag

section Witnesses

/-- Concrete witness on `Fin 2` verifying that `flagChildren (⊤ : Subcube (Fin 2)) [0, 1]`
partitions the `3` nonempty subsets of `Fin 2` into `2` disjoint subcubes of cardinalities `2` and
`1`. -/
theorem exists_flagChildren_partition_fin_two :
    let children := (⊤ : Subcube (Fin 2)).flagChildren [0, 1]
    children.length = 2 ∧
      children.Pairwise (fun d₁ d₂ ↦ ¬ d₁.Compatible d₂) ∧
      children.map (fun d ↦ d.toFinsetFamily.card) = [2, 1] ∧
      children.toFinset.biUnion toFinsetFamily =
        (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty ∧
      ((Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty).card = 3 := by
  have hnodup : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hfree : ∀ a ∈ ([0, 1] : List (Fin 2)), (⊤ : Subcube (Fin 2)) a = none := fun _ _ ↦ rfl
  refine ⟨rfl, pairwise_not_compatible_flagChildren ⊤ hnodup, by decide, ?_, by decide⟩
  rw [biUnion_toFinsetFamily_flagChildren hnodup hfree, toFinsetFamily_top]
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty]
  refine ⟨fun ⟨a, _, haX⟩ ↦ ⟨a, haX⟩, fun ⟨a, haX⟩ ↦ ⟨a, ?_, haX⟩⟩
  rcases a with ⟨_ | _ | n, hn⟩
  · simp
  · simp
  · omega

end Witnesses

end Subcube
