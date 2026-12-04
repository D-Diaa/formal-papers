module

public import PaperLib.Combinatorics.Additive.Schnirelmann

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Extension.Linear

/-!
# Positive Cones, Downward-Closed Families, and Shnirel'man Theory in Partially Ordered Groups

This module develops generalized Shnirel'man density, addition inequalities, and basis theorems on
partially ordered groups:

1. **Positive cones, atoms, and downward-closed finite subsets** (`Group.posCone`,
   `AddGroup.posCone`, `Group.posAtoms`, `AddGroup.posAtoms`, `Set.IsPosDownwardClosed`,
   `Set.IsAddPosDownwardClosed`, `Group.downwardFinitePosSubsets`,
   `AddGroup.downwardFinitePosSubsets`): order-theoretic cones and downward-closed families of
   finite positive subsets.
2. **Pigeonhole covering in partially ordered groups**: covering theorems when
   `1 < σ_𝒥(A) + σ_𝒥(B)` (`Group.exists_mul_eq_of_one_lt_familyDensity_add`,
   `Group.insert_one_posCone_subset_mulWithOne_of_one_lt_familyDensity_add`,
   `Group.mulWithOne_eq_insert_one_posCone_of_one_lt_familyDensity_add`, and additive forms).
3. **Szpilrajn partition of downward-closed sets**: linear-extension partitioning of `J \ B` into
   downward-closed coset translates (`Group.exists_downwardClosed_partition`,
   `Group.exists_downwardClosed_partition_right`, `Group.exists_downwardClosed_partition_left`,
   and additive forms).
4. **Shnirel'man inequalities and basis theorem**: product density inequalities, $h$-fold inductive
   bounds, and the repaired basis theorem under local interval finiteness
   (`Group.shnirelmann_inequality_downward_right`, `Group.shnirelmann_inequality_downward_left`,
   `Group.one_sub_downwardDensity_prodWithOne_le_right`,
   `Group.one_sub_downwardDensity_prodWithOne_le_left`,
   `Group.one_sub_downwardDensity_powWithOne_le_right`,
   `Group.one_sub_downwardDensity_powWithOne_le_left`,
   `Group.exists_insert_one_posCone_subset_powWithOne_of_pos`,
   `Group.exists_powWithOne_eq_insert_one_posCone_of_pos`, and additive forms).

## Main declarations

- `Group.posCone`, `AddGroup.posCone`, `Group.posCone_def`, `AddGroup.posCone_def`,
  `Group.mem_posCone`, `AddGroup.mem_posCone`, `Group.one_notMem_posCone`,
  `AddGroup.zero_notMem_posCone`.
- `Group.posAtoms`, `AddGroup.posAtoms`, `Group.posAtoms_def`, `AddGroup.posAtoms_def`,
  `Group.mem_posAtoms`, `AddGroup.mem_posAtoms`.
- `Set.IsPosDownwardClosed`, `Set.IsAddPosDownwardClosed`, `Set.isPosDownwardClosed_def`,
  `Set.isAddPosDownwardClosed_def`, `Set.isPosDownwardClosed_iff`,
  `Set.isAddPosDownwardClosed_iff`, `Set.isPosDownwardClosed_singleton_iff`,
  `Set.isAddPosDownwardClosed_singleton_iff`.
- `Group.downwardFinitePosSubsets`, `AddGroup.downwardFinitePosSubsets`,
  `Group.downwardFinitePosSubsets_def`, `AddGroup.downwardFinitePosSubsets_def`,
  `Group.mem_downwardFinitePosSubsets`, `AddGroup.mem_downwardFinitePosSubsets`,
  `Group.finite_of_mem_downwardFinitePosSubsets`,
  `Group.nonempty_of_mem_downwardFinitePosSubsets`,
  `Group.finite_nonempty_of_mem_downwardFinitePosSubsets`,
  `Group.isPosDownwardClosed_of_mem_downwardFinitePosSubsets`,
  `Group.subset_posCone_of_mem_downwardFinitePosSubsets`,
  `Group.Ioo_subset_of_mem_downwardFinitePosSubsets`,
  `Set.familyDensity_downward_insert_one`, `Set.familyDensity_downward_insert_zero`.
- `Group.exists_mul_eq_of_one_lt_familyDensity_add`,
  `AddGroup.exists_add_eq_of_one_lt_familyDensity_add`,
  `Group.insert_one_posCone_subset_mulWithOne_of_one_lt_familyDensity_add`,
  `AddGroup.insert_zero_posCone_subset_addWithZero_of_one_lt_familyDensity_add`,
  `Group.mulWithOne_eq_insert_one_posCone_of_one_lt_familyDensity_add`,
  `AddGroup.addWithZero_eq_insert_zero_posCone_of_one_lt_familyDensity_add`.
- `Group.exists_downwardClosed_partition`, `AddGroup.exists_downwardClosed_partition`,
  `Group.exists_downwardClosed_partition_right`, `AddGroup.exists_downwardClosed_partition_right`,
  `Group.exists_downwardClosed_partition_left`, `AddGroup.exists_downwardClosed_partition_left`.
- `Group.shnirelmann_inequality_downward_right`, `AddGroup.shnirelmann_inequality_downward_right`,
  `Group.shnirelmann_inequality_downward_left`, `AddGroup.shnirelmann_inequality_downward_left`,
  `Group.one_sub_downwardDensity_prodWithOne_le_right`,
  `AddGroup.one_sub_downwardDensity_sumWithZero_le_right`,
  `Group.one_sub_downwardDensity_prodWithOne_le_left`,
  `AddGroup.one_sub_downwardDensity_sumWithZero_le_left`,
  `Group.one_sub_downwardDensity_powWithOne_le_right`,
  `AddGroup.one_sub_downwardDensity_nsmulWithZero_le_right`,
  `Group.one_sub_downwardDensity_powWithOne_le_left`,
  `AddGroup.one_sub_downwardDensity_nsmulWithZero_le_left`,
  `Group.exists_insert_one_posCone_subset_powWithOne_of_pos`,
  `AddGroup.exists_insert_zero_posCone_subset_nsmulWithZero_of_pos`,
  `Group.exists_powWithOne_eq_insert_one_posCone_of_pos`,
  `AddGroup.exists_nsmulWithZero_eq_insert_zero_posCone_of_pos`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Positive cones, atoms, and downward-closed subsets -/

namespace Group

section ConeAndAtoms

variable (G : Type*) [Group G]

/-- Strict positive cone `{x : G | 1 < x}` in an ordered group. -/
@[to_additive /-- Strict positive cone `{x : G | 0 < x}` in an ordered additive group. -/]
def posCone [LT G] : Set G :=
  {x : G | (1 : G) < x}

/-- Definitional unfolding of `Group.posCone`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.posCone`. -/]
theorem posCone_def [LT G] : posCone G = {x : G | (1 : G) < x} :=
  rfl

/-- Membership in `Group.posCone`. -/
@[to_additive (attr := simp, grind =) /-- Membership in `AddGroup.posCone`. -/]
theorem mem_posCone [LT G] {x : G} : x ∈ posCone G ↔ (1 : G) < x :=
  Iff.rfl

/-- The identity `1` never lies in `Group.posCone`. -/
@[to_additive /-- Zero never lies in `AddGroup.posCone`. -/]
theorem one_notMem_posCone [Preorder G] : (1 : G) ∉ posCone G := by
  simp

variable {G}

@[to_additive]
private lemma group_mul_lt_mul_left [Preorder G] [MulRightMono G] {a b : G} (h : a < b) (c : G) :
    a * c < b * c :=
  lt_iff_le_not_ge.mpr ⟨mul_le_mul_left h.le c, fun hle ↦
    h.not_ge (by simpa using mul_le_mul_left hle c⁻¹)⟩

@[to_additive]
private lemma group_mul_lt_mul_right [Preorder G] [MulLeftMono G] {a b : G} (h : a < b) (c : G) :
    c * a < c * b :=
  lt_iff_le_not_ge.mpr ⟨mul_le_mul_right h.le c, fun hle ↦
    h.not_ge (by simpa using mul_le_mul_right hle c⁻¹)⟩

/-- Product of two strictly positive elements in a right-ordered preordered group is strictly
positive. -/
@[to_additive /-- Sum of two strictly positive elements in a right-ordered preordered additive
group is strictly positive. -/]
theorem mul_mem_posCone_of_mulRightMono [Preorder G] [MulRightMono G] {a b : G}
    (ha : a ∈ posCone G) (hb : b ∈ posCone G) : a * b ∈ posCone G := by
  rw [mem_posCone] at ha hb ⊢
  have hle : b ≤ a * b := by simpa using mul_le_mul_left ha.le b
  exact hb.trans_le hle

/-- Product of two strictly positive elements in a left-ordered preordered group is strictly
positive. -/
@[to_additive /-- Sum of two strictly positive elements in a left-ordered preordered additive
group is strictly positive. -/]
theorem mul_mem_posCone_of_mulLeftMono [Preorder G] [MulLeftMono G] {a b : G}
    (ha : a ∈ posCone G) (hb : b ∈ posCone G) : a * b ∈ posCone G := by
  rw [mem_posCone] at ha hb ⊢
  have hle : a ≤ a * b := by simpa using mul_le_mul_right hb.le a
  exact ha.trans_le hle

/-- Strict order characterization `a < b ↔ b * a⁻¹ ∈ posCone G` under `[MulRightMono G]`. -/
@[to_additive /-- Strict order characterization `a < b ↔ b - a ∈ posCone G` under
`[AddRightMono G]`. -/]
theorem lt_iff_mul_inv_mem_posCone [Preorder G] [MulRightMono G] {a b : G} :
    a < b ↔ b * a⁻¹ ∈ posCone G := by
  rw [mem_posCone]
  exact ⟨fun h ↦ by simpa using group_mul_lt_mul_left h a⁻¹,
    fun h ↦ by simpa using group_mul_lt_mul_left h a⟩

/-- Strict order characterization `a < b ↔ a⁻¹ * b ∈ posCone G` under `[MulLeftMono G]`. -/
@[to_additive /-- Strict order characterization `a < b ↔ -a + b ∈ posCone G` under
`[AddLeftMono G]`. -/]
theorem lt_iff_inv_mul_mem_posCone [Preorder G] [MulLeftMono G] {a b : G} :
    a < b ↔ a⁻¹ * b ∈ posCone G := by
  rw [mem_posCone]
  exact ⟨fun h ↦ by simpa using group_mul_lt_mul_right h a⁻¹,
    fun h ↦ by simpa using group_mul_lt_mul_right h a⟩

variable (G)

/-- Set of atoms of the positive cone: elements `x > 1` with empty open interval `(1, x)`. -/
@[to_additive /-- Set of atoms of the additive positive cone: elements `x > 0` with empty open
interval `(0, x)`. -/]
def posAtoms [Preorder G] : Set G :=
  {x : G | (1 : G) < x ∧ Set.Ioo (1 : G) x = ∅}

/-- Definitional unfolding of `Group.posAtoms`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.posAtoms`. -/]
theorem posAtoms_def [Preorder G] :
    posAtoms G = {x : G | (1 : G) < x ∧ Set.Ioo (1 : G) x = ∅} :=
  rfl

/-- Membership in `Group.posAtoms`. -/
@[to_additive (attr := simp, grind =) /-- Membership in `AddGroup.posAtoms`. -/]
theorem mem_posAtoms [Preorder G] {x : G} :
    x ∈ posAtoms G ↔ (1 : G) < x ∧ Set.Ioo (1 : G) x = ∅ :=
  Iff.rfl

/-- Every atom lies in the positive cone. -/
@[to_additive /-- Every additive atom lies in the additive positive cone. -/]
theorem posAtoms_subset_posCone [Preorder G] : posAtoms G ⊆ posCone G := fun _ hx ↦
  (mem_posAtoms G).mp hx |>.1

end ConeAndAtoms

end Group

namespace Set

section DownwardClosed

variable {G : Type*} [Group G] [Preorder G]

/-- A subset `J` of a preordered group is **positively downward closed** if `J ⊆ G⁺` and
`(1, x) ⊆ J` for every `x ∈ J`. -/
@[to_additive IsAddPosDownwardClosed
  /-- A subset `J` of an additive preordered group is **positively downward closed** if `J ⊆ G⁺`
  and `(0, x) ⊆ J` for every `x ∈ J`. -/]
def IsPosDownwardClosed (J : Set G) : Prop :=
  J ⊆ Group.posCone G ∧ ∀ x ∈ J, Set.Ioo (1 : G) x ⊆ J

/-- Definitional unfolding of `Set.IsPosDownwardClosed`. -/
@[to_additive isAddPosDownwardClosed_def
  /-- Definitional unfolding of `Set.IsAddPosDownwardClosed`. -/]
theorem isPosDownwardClosed_def (J : Set G) :
    IsPosDownwardClosed J = (J ⊆ Group.posCone G ∧ ∀ x ∈ J, Set.Ioo (1 : G) x ⊆ J) :=
  rfl

/-- Characterization of `Set.IsPosDownwardClosed`. -/
@[to_additive (attr := simp, grind =) isAddPosDownwardClosed_iff
  /-- Characterization of `Set.IsAddPosDownwardClosed`. -/]
theorem isPosDownwardClosed_iff (J : Set G) :
    IsPosDownwardClosed J ↔ J ⊆ Group.posCone G ∧ ∀ x ∈ J, Set.Ioo (1 : G) x ⊆ J :=
  Iff.rfl

/-- Every positively downward closed subset is contained in `Group.posCone G`. -/
@[to_additive /-- Every additively positively downward closed subset is contained in
`AddGroup.posCone G`. -/]
theorem IsPosDownwardClosed.subset_posCone {J : Set G} (hJ : IsPosDownwardClosed J) :
    J ⊆ Group.posCone G :=
  hJ.1

/-- If `J` is positively downward closed and `x ∈ J`, then `(1, x) ⊆ J`. -/
@[to_additive /-- If `J` is additively positively downward closed and `x ∈ J`, then
`(0, x) ⊆ J`. -/]
theorem IsPosDownwardClosed.Ioo_subset {J : Set G} (hJ : IsPosDownwardClosed J) {x : G}
    (hx : x ∈ J) : Set.Ioo (1 : G) x ⊆ J :=
  hJ.2 x hx

/-- Every open interval `(1, x)` is positively downward closed. -/
@[to_additive /-- Every open interval `(0, x)` is additively positively downward closed. -/]
theorem isPosDownwardClosed_Ioo_one (x : G) : IsPosDownwardClosed (Set.Ioo (1 : G) x) :=
  ⟨fun _ hy ↦ hy.1, fun _ hy _ hz ↦ ⟨hz.1, hz.2.trans hy.2⟩⟩

/-- A singleton `{x}` is positively downward closed iff `x` is an atom of `Group.posCone G`. -/
@[to_additive isAddPosDownwardClosed_singleton_iff
  /-- A singleton `{x}` is additively positively downward closed iff `x` is an atom of
  `AddGroup.posCone G`. -/]
theorem isPosDownwardClosed_singleton_iff {x : G} :
    IsPosDownwardClosed ({x} : Set G) ↔ x ∈ Group.posAtoms G := by
  rw [isPosDownwardClosed_iff, Group.mem_posAtoms]
  constructor
  · rintro ⟨hsub, hdown⟩
    refine ⟨(Group.mem_posCone G).mp (hsub (Set.mem_singleton x)), ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp (hdown x (Set.mem_singleton x) hy)
    exact lt_irrefl x (hyx ▸ hy.2)
  · rintro ⟨hx, hIoo⟩
    refine ⟨Set.singleton_subset_iff.mpr ((Group.mem_posCone G).mpr hx), ?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hIoo]
    exact Set.empty_subset _

end DownwardClosed

end Set

namespace Group

variable (G : Type*) [Group G] [Preorder G]

/-- Canonical family `𝒥` of downward-closed nonempty finite subsets of `Group.posCone G`. -/
@[to_additive /-- Canonical family `𝒥` of downward-closed nonempty finite subsets of
`AddGroup.posCone G`. -/]
def downwardFinitePosSubsets : Set (Set G) :=
  {J : Set G | J.Finite ∧ J.Nonempty ∧ J.IsPosDownwardClosed}

/-- Definitional unfolding of `Group.downwardFinitePosSubsets`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.downwardFinitePosSubsets`. -/]
theorem downwardFinitePosSubsets_def :
    downwardFinitePosSubsets G = {J : Set G | J.Finite ∧ J.Nonempty ∧ J.IsPosDownwardClosed} :=
  rfl

/-- Membership characterization of `Group.downwardFinitePosSubsets`. -/
@[to_additive (attr := simp, grind =) /-- Membership characterization of
`AddGroup.downwardFinitePosSubsets`. -/]
theorem mem_downwardFinitePosSubsets {J : Set G} :
    J ∈ downwardFinitePosSubsets G ↔ J.Finite ∧ J.Nonempty ∧ J.IsPosDownwardClosed :=
  Iff.rfl

variable {G}

/-- Every member of `Group.downwardFinitePosSubsets G` is finite. -/
@[to_additive /-- Every member of `AddGroup.downwardFinitePosSubsets G` is finite. -/]
theorem finite_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) : J.Finite :=
  hJ.1

/-- Every member of `Group.downwardFinitePosSubsets G` is nonempty. -/
@[to_additive /-- Every member of `AddGroup.downwardFinitePosSubsets G` is nonempty. -/]
theorem nonempty_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) : J.Nonempty :=
  hJ.2.1

/-- Every member of `Group.downwardFinitePosSubsets G` is finite and nonempty. -/
@[to_additive /-- Every member of `AddGroup.downwardFinitePosSubsets G` is finite and
nonempty. -/]
theorem finite_nonempty_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) : J.Finite ∧ J.Nonempty :=
  ⟨hJ.1, hJ.2.1⟩

/-- Every member of `Group.downwardFinitePosSubsets G` is positively downward closed. -/
@[to_additive /-- Every member of `AddGroup.downwardFinitePosSubsets G` is additively positively
downward closed. -/]
theorem isPosDownwardClosed_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) : J.IsPosDownwardClosed :=
  hJ.2.2

/-- Every member of `Group.downwardFinitePosSubsets G` lies in `Group.posCone G`. -/
@[to_additive /-- Every member of `AddGroup.downwardFinitePosSubsets G` lies in
`AddGroup.posCone G`. -/]
theorem subset_posCone_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) : J ⊆ posCone G :=
  hJ.2.2.subset_posCone

/-- If `J ∈ Group.downwardFinitePosSubsets G` and `x ∈ J`, then `(1, x) ⊆ J`. -/
@[to_additive /-- If `J ∈ AddGroup.downwardFinitePosSubsets G` and `x ∈ J`, then
`(0, x) ⊆ J`. -/]
theorem Ioo_subset_of_mem_downwardFinitePosSubsets {J : Set G}
    (hJ : J ∈ downwardFinitePosSubsets G) {x : G} (hx : x ∈ J) : Set.Ioo (1 : G) x ⊆ J :=
  hJ.2.2.Ioo_subset hx

/-- A singleton `{x}` belongs to `Group.downwardFinitePosSubsets G` iff
`x ∈ Group.posAtoms G`. -/
@[to_additive /-- A singleton `{x}` belongs to `AddGroup.downwardFinitePosSubsets G`
iff `x ∈ AddGroup.posAtoms G`. -/]
theorem singleton_mem_downwardFinitePosSubsets_iff {x : G} :
    ({x} : Set G) ∈ downwardFinitePosSubsets G ↔ x ∈ posAtoms G := by
  simp only [mem_downwardFinitePosSubsets, Set.finite_singleton, Set.singleton_nonempty,
    Set.isPosDownwardClosed_singleton_iff, true_and]

/-- Any finite nonempty open interval `(1, x)` belongs to `Group.downwardFinitePosSubsets G`. -/
@[to_additive /-- Any finite nonempty open interval `(0, x)` belongs to
`AddGroup.downwardFinitePosSubsets G`. -/]
theorem Ioo_one_mem_downwardFinitePosSubsets {x : G} (hfin : (Set.Ioo (1 : G) x).Finite)
    (hx : x ∈ posCone G) (hnot : x ∉ posAtoms G) :
    Set.Ioo (1 : G) x ∈ downwardFinitePosSubsets G := by
  refine ⟨hfin, ?_, Set.isPosDownwardClosed_Ioo_one x⟩
  by_contra hne
  exact hnot ((mem_posAtoms G).mpr ⟨(mem_posCone G).mp hx, Set.not_nonempty_iff_eq_empty.mp hne⟩)

end Group

namespace Set

/-- Adjoining `1` does not change density over `Group.downwardFinitePosSubsets G`. -/
@[to_additive (attr := simp) /-- Adjoining `0` does not change density over
`AddGroup.downwardFinitePosSubsets G`. -/]
theorem familyDensity_downward_insert_one {G : Type*} [Group G] [Preorder G] (A : Set G) :
    familyDensity (Group.downwardFinitePosSubsets G) (insert 1 A) =
      familyDensity (Group.downwardFinitePosSubsets G) A := by
  apply familyDensity_congr
  intro J hJ
  have h1 : (1 : G) ∉ J := fun hmem ↦
    Group.one_notMem_posCone G (Group.subset_posCone_of_mem_downwardFinitePosSubsets hJ hmem)
  ext x
  simp only [mem_inter_iff, mem_insert_iff]
  exact ⟨fun ⟨hx, hxJ⟩ ↦ ⟨hx.resolve_left fun h ↦ h1 (h ▸ hxJ), hxJ⟩,
    fun ⟨hxA, hxJ⟩ ↦ ⟨Or.inr hxA, hxJ⟩⟩

end Set

/-! ### 2. Pigeonhole covering in partially ordered groups -/

namespace Group

section Pigeonhole

variable {G : Type*} [Group G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

/-- **Pigeonhole covering theorem** in a partially ordered group: if `σ_𝒥(A) + σ_𝒥(B) > 1` and
`Set.Ioo 1 x ∈ 𝒥` is finite, then `x = a * b` for some `a ∈ A` and `b ∈ B`. -/
@[to_additive /-- **Pigeonhole covering theorem** in an additive partially ordered group: if
`σ_𝒥(A) + σ_𝒥(B) > 1` and `Set.Ioo 0 x ∈ 𝒥` is finite, then `x = a + b` for some `a ∈ A` and
`b ∈ B`. -/]
theorem exists_mul_eq_of_one_lt_familyDensity_add {𝒥 : Set (Set G)} {A B : Set G} {x : G}
    (hxfin : (Set.Ioo (1 : G) x).Finite) (hxJ : Set.Ioo (1 : G) x ∈ 𝒥)
    (hsum : 1 < Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  classical
  let J : Set G := Set.Ioo (1 : G) x
  have hJ_pos : 0 < J.ncard := by
    by_contra h0
    have hcard0 : J.ncard = 0 := Nat.eq_zero_of_not_pos h0
    have hA0 := Set.familyDensity_le_div (A := A) hxJ
    have hB0 := Set.familyDensity_le_div (A := B) hxJ
    simp only [J, hcard0, Nat.cast_zero, div_zero] at hA0 hB0
    linarith
  let A' : Set G := A ∩ J
  let B' : Set G := B ∩ J
  let R : Set G := (fun b ↦ x * b⁻¹) '' B'
  have hR_sub : R ⊆ J := by
    rintro _ ⟨b, ⟨_, h1b, hbx⟩, rfl⟩
    refine ⟨lt_iff_mul_inv_mem_posCone.mp hbx, ?_⟩
    have hb1 : b⁻¹ < 1 := by simpa using group_mul_lt_mul_right h1b b⁻¹
    simpa only [mul_one] using group_mul_lt_mul_right hb1 x
  have hR_card : R.ncard = B'.ncard :=
    Set.ncard_image_of_injective B' fun b₁ b₂ h ↦ inv_injective (mul_left_cancel h)
  have hA_mul : Set.familyDensity 𝒥 A * (J.ncard : ℝ) ≤ (A'.ncard : ℝ) :=
    Set.familyDensity_mul_le_ncard hxJ
  have hB_mul : Set.familyDensity 𝒥 B * (J.ncard : ℝ) ≤ (B'.ncard : ℝ) :=
    Set.familyDensity_mul_le_ncard hxJ
  have hJ_real : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hlt_real : (J.ncard : ℝ) < (A'.ncard : ℝ) + (R.ncard : ℝ) := by
    rw [hR_card]
    have hmul :
        (J.ncard : ℝ) < (Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B) * (J.ncard : ℝ) :=
      (lt_mul_iff_one_lt_left hJ_real).mpr hsum
    linarith
  have hlt_nat : J.ncard < A'.ncard + R.ncard := by exact_mod_cast hlt_real
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint A' R := by
    rw [Set.disjoint_left]
    rintro a ⟨haA, _⟩ ⟨b, ⟨hbB, _⟩, hEq⟩
    exact hnone a haA b hbB (by rw [← hEq, inv_mul_cancel_right])
  have hunion_le : (A' ∪ R).ncard ≤ J.ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right hR_sub) hxfin
  rw [Set.ncard_union_eq hdisj (hxfin.inter_of_right A) (hxfin.subset hR_sub)] at hunion_le
  omega

/-- If `𝒥` is a family of finite sets containing `(1, x)` for every non-atom `x ∈ G⁺`,
`posAtoms G ⊆ A ∪ B`, and `σ_𝒥(A) + σ_𝒥(B) > 1`, then `insert 1 G⁺ ⊆ A *₀ B`. -/
@[to_additive /-- If `𝒥` is a family of finite sets containing `(0, x)` for every non-atom
`x ∈ G⁺`, `posAtoms G ⊆ A ∪ B`, and `σ_𝒥(A) + σ_𝒥(B) > 1`, then `insert 0 G⁺ ⊆ A +₀ B`. -/]
theorem insert_one_posCone_subset_mulWithOne_of_one_lt_familyDensity_add {𝒥 : Set (Set G)}
    {A B : Set G} (hJfin : ∀ J ∈ 𝒥, J.Finite)
    (hJ : ∀ x ∈ posCone G \ posAtoms G, Set.Ioo (1 : G) x ∈ 𝒥)
    (hH : posAtoms G ⊆ A ∪ B)
    (hsum : 1 < Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B) :
    insert (1 : G) (posCone G) ⊆ Set.mulWithOne A B := by
  rintro x (rfl | hxpos)
  · exact Set.one_mem_mulWithOne A B
  · by_cases hxAtom : x ∈ posAtoms G
    · exact Set.union_subset_mulWithOne A B (hH hxAtom)
    · have hxmem : Set.Ioo (1 : G) x ∈ 𝒥 := hJ x ⟨hxpos, hxAtom⟩
      obtain ⟨a, haA, b, hbB, rfl⟩ :=
        exists_mul_eq_of_one_lt_familyDensity_add (hJfin _ hxmem) hxmem hsum
      exact Set.mem_mulWithOne.mpr
        ⟨a, Set.mem_insert_of_mem 1 haA, b, Set.mem_insert_of_mem 1 hbB, rfl⟩

/-- When additionally `A, B ⊆ G⁺`, the pigeonhole covering theorem yields the equality
`A *₀ B = insert 1 G⁺`. -/
@[to_additive /-- When additionally `A, B ⊆ G⁺`, the pigeonhole covering theorem yields the
equality `A +₀ B = insert 0 G⁺`. -/]
theorem mulWithOne_eq_insert_one_posCone_of_one_lt_familyDensity_add {𝒥 : Set (Set G)}
    {A B : Set G} (hA : A ⊆ posCone G) (hB : B ⊆ posCone G)
    (hJfin : ∀ J ∈ 𝒥, J.Finite)
    (hJ : ∀ x ∈ posCone G \ posAtoms G, Set.Ioo (1 : G) x ∈ 𝒥)
    (hH : posAtoms G ⊆ A ∪ B)
    (hsum : 1 < Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B) :
    Set.mulWithOne A B = insert (1 : G) (posCone G) := by
  refine Set.Subset.antisymm ?_
    (insert_one_posCone_subset_mulWithOne_of_one_lt_familyDensity_add hJfin hJ hH hsum)
  intro x hx
  rw [Set.mem_mulWithOne] at hx
  rcases hx with ⟨a, rfl | haA, b, rfl | hbB, rfl⟩
  · simp
  · rw [one_mul]; exact Or.inr (hB hbB)
  · rw [mul_one]; exact Or.inr (hA haA)
  · exact Or.inr (mul_mem_posCone_of_mulRightMono (hA haA) (hB hbB))

end Pigeonhole

end Group

/-! ### 3. Szpilrajn partition of downward-closed sets -/

namespace Group

section Partition

private lemma finset_exists_max_of_linear {α : Type*} (tot : α → α → Prop)
    (hRefl : ∀ x, tot x x) (hTrans : ∀ x y z, tot x y → tot y z → tot x z)
    (hTot : ∀ x y, tot x y ∨ tot y x) (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, tot x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_insert_self a ∅, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact hRefl a⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs'
      rcases hTot a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ham
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hRefl x
        · exact hTrans x m a (hmax x hxs) hma

@[to_additive]
private lemma exists_partition_core {G : Type*} [Group G] [PartialOrder G]
    {B J : Set G} (hJ : J.IsPosDownwardClosed) (hJstar : (J \ B).Nonempty)
    (hBstar : ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    ∃ (L : Set G) (part : G → Set G),
      L.Nonempty ∧
      L ⊆ B ∧
      (∀ b ∈ L, (part b).Nonempty ∧ part b ⊆ J \ B) ∧
      L.PairwiseDisjoint part ∧
      (⋃ b ∈ L, part b) = J \ B ∧
      ∀ b ∈ L, ∀ x ∈ part b,
        (1 : G) < b ∧ b < x ∧ ∀ w : G, b < w → w < x → w ∈ part b := by
  classical
  obtain ⟨tot, hLin, hExt⟩ := extend_partialOrder ((· ≤ ·) : G → G → Prop)
  have hle_tot : ∀ {u v : G}, u ≤ v → tot u v := fun huv ↦ hExt _ _ huv
  have hlt_tot : ∀ {u v : G}, u < v → tot u v ∧ ¬ tot v u := fun {u v} huv ↦
    ⟨hle_tot huv.le, fun hvu ↦ huv.ne (hLin.antisymm u v (hle_tot huv.le) hvu)⟩
  have hmax_ex : ∀ (x : G) (hx : x ∈ J \ B),
      ∃ m ∈ (hBstar x hx).2.toFinset, ∀ b ∈ (hBstar x hx).2.toFinset, tot b m := by
    intro x hx
    obtain ⟨b₀, hb₀⟩ := (hBstar x hx).1
    exact finset_exists_max_of_linear tot hLin.refl hLin.trans hLin.total
      ((hBstar x hx).2.toFinset) ⟨b₀, ((hBstar x hx).2.mem_toFinset).mpr hb₀⟩
  let bStar (x : G) (hx : x ∈ J \ B) : G := (hmax_ex x hx).choose
  have hbStar_mem : ∀ x hx, bStar x hx ∈ Set.Ioo (1 : G) x ∩ B := fun x hx ↦
    ((hBstar x hx).2.mem_toFinset).mp (hmax_ex x hx).choose_spec.1
  have hbStar_max : ∀ x hx b, b ∈ Set.Ioo (1 : G) x ∩ B → tot b (bStar x hx) :=
    fun x hx b hb ↦ (hmax_ex x hx).choose_spec.2 b (((hBstar x hx).2.mem_toFinset).mpr hb)
  let part (b : G) : Set G := {x : G | ∃ hx : x ∈ J \ B, bStar x hx = b}
  let L : Set G := {b : G | ∃ x : G, ∃ hx : x ∈ J \ B, bStar x hx = b}
  refine ⟨L, part, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hJstar
    exact ⟨bStar x₀ hx₀, x₀, hx₀, rfl⟩
  · rintro b ⟨x, hx, rfl⟩
    exact (hbStar_mem x hx).2
  · rintro b ⟨x₀, hx₀, rfl⟩
    exact ⟨⟨x₀, hx₀, rfl⟩, fun y ⟨hy, _⟩ ↦ hy⟩
  · intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, hEq₁⟩ ⟨_, hEq₂⟩
    exact hne (hEq₁.symm.trans hEq₂)
  · ext x
    simp only [Set.mem_iUnion, L, part, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨_, _, _⟩, hx, _⟩
      exact hx
    · intro hx
      exact ⟨bStar x hx, ⟨x, hx, rfl⟩, hx, rfl⟩
  · rintro b _ x ⟨hx, rfl⟩
    refine ⟨(hbStar_mem x hx).1.1, (hbStar_mem x hx).1.2, fun w hbw hwx ↦ ?_⟩
    have hw_Ioo : w ∈ Set.Ioo (1 : G) x := ⟨(hbStar_mem x hx).1.1.trans hbw, hwx⟩
    have hwJ : w ∈ J := hJ.Ioo_subset hx.1 hw_Ioo
    have hw_notB : w ∉ B := by
      intro hwB
      have htot := hbStar_max x hx w ⟨hw_Ioo, hwB⟩
      exact (hlt_tot hbw).2 htot
    have hw_mem : w ∈ J \ B := ⟨hwJ, hw_notB⟩
    refine ⟨hw_mem, ?_⟩
    have h1 : tot (bStar x hx) (bStar w hw_mem) :=
      hbStar_max w hw_mem (bStar x hx) ⟨⟨(hbStar_mem x hx).1.1, hbw⟩, (hbStar_mem x hx).2⟩
    have h2 : tot (bStar w hw_mem) (bStar x hx) := by
      have hwB := hbStar_mem w hw_mem
      exact hbStar_max x hx (bStar w hw_mem) ⟨⟨hwB.1.1, hwB.1.2.trans hwx⟩, hwB.2⟩
    exact hLin.antisymm _ _ h2 h1

/-- **Szpilrajn partition theorem**: in a right- or left-partially-ordered group, any
downward-closed `J ⊆ G⁺` with `J \ B ≠ ∅` and nonempty finite `B*(x) = (1, x) ∩ B` partitions
`J \ B` into disjoint nonempty sets `part b` (`b ∈ L ⊆ B`) whose right coset translates
`(· * b⁻¹) '' part b` (under `[MulRightMono G]`) or left coset translates `(b⁻¹ * ·) '' part b`
(under `[MulLeftMono G]`) are downward-closed subsets of `G⁺`. -/
@[to_additive
  /-- **Szpilrajn partition theorem (additive form)**: in a right- or left-partially-ordered
  additive group, any downward-closed `J ⊆ G⁺` with `J \ B ≠ ∅` and nonempty finite
  `B*(x) = (0, x) ∩ B` partitions `J \ B` into disjoint nonempty sets `part b` (`b ∈ L ⊆ B`) whose
  right translates `(· - b) '' part b` (under `[AddRightMono G]`) or left translates
  `(-b + ·) '' part b` (under `[AddLeftMono G]`) are downward-closed subsets of `G⁺`. -/]
theorem exists_downwardClosed_partition {G : Type*} [Group G] [PartialOrder G]
    {B J : Set G} (hJ : J.IsPosDownwardClosed) (hJstar : (J \ B).Nonempty)
    (hBstar : ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    ∃ (L : Set G) (part : G → Set G),
      L.Nonempty ∧
      L ⊆ B ∧
      (∀ b ∈ L, (part b).Nonempty ∧ part b ⊆ J \ B) ∧
      L.PairwiseDisjoint part ∧
      (⋃ b ∈ L, part b) = J \ B ∧
      (∀ [MulRightMono G], ∀ b ∈ L, ((fun x ↦ x * b⁻¹) '' part b).IsPosDownwardClosed) ∧
      (∀ [MulLeftMono G], ∀ b ∈ L, ((fun x ↦ b⁻¹ * x) '' part b).IsPosDownwardClosed) := by
  obtain ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hcore⟩ :=
    exists_partition_core hJ hJstar hBstar
  refine ⟨L, part, hLne, hLB, hpart, hdisj, hunion, ?_, ?_⟩
  · intro _ b hbL
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact lt_iff_mul_inv_mem_posCone.mp (hcore b hbL x hx).2.1
    · rintro _ ⟨x, hx, rfl⟩ z ⟨hz1, hzx⟩
      have hbz : b < z * b := by simpa only [one_mul] using group_mul_lt_mul_left hz1 b
      have hzx' : z * b < x := by
        simpa only [inv_mul_cancel_right] using group_mul_lt_mul_left hzx b
      exact ⟨z * b, (hcore b hbL x hx).2.2 (z * b) hbz hzx', mul_inv_cancel_right z b⟩
  · intro _ b hbL
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact lt_iff_inv_mul_mem_posCone.mp (hcore b hbL x hx).2.1
    · rintro _ ⟨x, hx, rfl⟩ z ⟨hz1, hzx⟩
      have hbz : b < b * z := by simpa only [mul_one] using group_mul_lt_mul_right hz1 b
      have hzx' : b * z < x := by
        simpa only [mul_inv_cancel_left] using group_mul_lt_mul_right hzx b
      exact ⟨b * z, (hcore b hbL x hx).2.2 (b * z) hbz hzx', inv_mul_cancel_left b z⟩

/-- **Szpilrajn partition theorem (right-ordered form)**: right coset translates
`(· * b⁻¹) '' part b` of the partition of `J \ B` are downward-closed subsets of `G⁺`. -/
@[to_additive
  /-- **Szpilrajn partition theorem (right-ordered additive form)**: right translates
  `(· - b) '' part b` of the partition of `J \ B` are downward-closed subsets of `G⁺`. -/]
theorem exists_downwardClosed_partition_right {G : Type*} [Group G] [PartialOrder G]
    [MulRightMono G] {B J : Set G} (hJ : J.IsPosDownwardClosed) (hJstar : (J \ B).Nonempty)
    (hBstar : ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    ∃ (L : Set G) (part : G → Set G),
      L.Nonempty ∧
      L ⊆ B ∧
      (∀ b ∈ L, (part b).Nonempty ∧ part b ⊆ J \ B) ∧
      L.PairwiseDisjoint part ∧
      (⋃ b ∈ L, part b) = J \ B ∧
      ∀ b ∈ L, ((fun x ↦ x * b⁻¹) '' part b).IsPosDownwardClosed := by
  obtain ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hR, _⟩ :=
    exists_downwardClosed_partition hJ hJstar hBstar
  exact ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hR⟩

/-- **Szpilrajn partition theorem (left-ordered form)**: left coset translates
`(b⁻¹ * ·) '' part b` of the partition of `J \ B` are downward-closed subsets of `G⁺`. -/
@[to_additive
  /-- **Szpilrajn partition theorem (left-ordered additive form)**: left translates
  `(-b + ·) '' part b` of the partition of `J \ B` are downward-closed subsets of `G⁺`. -/]
theorem exists_downwardClosed_partition_left {G : Type*} [Group G] [PartialOrder G]
    [MulLeftMono G] {B J : Set G} (hJ : J.IsPosDownwardClosed) (hJstar : (J \ B).Nonempty)
    (hBstar : ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    ∃ (L : Set G) (part : G → Set G),
      L.Nonempty ∧
      L ⊆ B ∧
      (∀ b ∈ L, (part b).Nonempty ∧ part b ⊆ J \ B) ∧
      L.PairwiseDisjoint part ∧
      (⋃ b ∈ L, part b) = J \ B ∧
      ∀ b ∈ L, ((fun x ↦ b⁻¹ * x) '' part b).IsPosDownwardClosed := by
  obtain ⟨L, part, hLne, hLB, hpart, hdisj, hunion, _, hL⟩ :=
    exists_downwardClosed_partition hJ hJstar hBstar
  exact ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hL⟩

end Partition

end Group

/-! ### 4. Shnirel'man inequalities and basis theorem in partially ordered groups -/

namespace Group

section ShnirelmannGroup

private lemma ncard_finset_biUnion_eq_sum {α β : Type*} (s : Finset α)
    (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj' : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun hab ↦ ha (hab ▸ hb))
    have hfin_s : ∀ b ∈ s, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hfinU : (⋃ b ∈ s, f b).Finite := Set.Finite.biUnion s.finite_toSet hfin_s
    rw [Finset.set_biUnion_insert,
      Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a s)) hfinU,
      Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))) hfin_s]

@[to_additive]
private lemma downwardDensity_ineq_of_partition {G : Type*} [Group G] [Preorder G]
    {A B C : Set G} (hBC : B ⊆ C)
    (hpart_ex : ∀ J ∈ downwardFinitePosSubsets G, (J \ B).Nonempty →
      ∃ (L : Set G) (part : G → Set G),
        L.Nonempty ∧
        (∀ b ∈ L, (part b).Nonempty ∧ part b ⊆ J \ B) ∧
        L.PairwiseDisjoint part ∧
        (⋃ b ∈ L, part b) = J \ B ∧
        ∀ b ∈ L, ∃ Jb ∈ downwardFinitePosSubsets G,
          Jb.ncard = (part b).ncard ∧ (A ∩ Jb).ncard ≤ (C ∩ part b).ncard) :
    let 𝒥 := downwardFinitePosSubsets G
    Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B -
        Set.familyDensity 𝒥 A * Set.familyDensity 𝒥 B ≤
      Set.familyDensity 𝒥 C := by
  classical
  intro 𝒥
  rcases 𝒥.eq_empty_or_nonempty with hEmp | hJne
  · simp [hEmp]
  rw [Set.le_familyDensity_iff hJne]
  intro J hJ
  obtain ⟨hJfin, hJne_set⟩ := finite_nonempty_of_mem_downwardFinitePosSubsets hJ
  have hJpos : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJne_set)
  rcases (J \ B).eq_empty_or_nonempty with hJsub | hJstar
  · have hJB : J ⊆ B := Set.sdiff_eq_empty.mp hJsub
    rw [Set.inter_eq_self_of_subset_right (hJB.trans hBC), div_self hJpos.ne']
    have hA0 : 0 ≤ Set.familyDensity 𝒥 A := Set.familyDensity_nonneg _ _
    have hA1 : Set.familyDensity 𝒥 A ≤ 1 := Set.familyDensity_le_one _ _
    have hB1 : Set.familyDensity 𝒥 B ≤ 1 := Set.familyDensity_le_one _ _
    nlinarith
  obtain ⟨L, part, _, hpart, hdisj, hunion, htrans⟩ := hpart_ex J hJ hJstar
  have hLfin : L.Finite := by
    have hinj : Function.Injective (fun b : L ↦ (⟨(hpart b.1 b.2).1.some,
        ((hpart b.1 b.2).2 (hpart b.1 b.2).1.some_mem).1⟩ : J)) := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hEq
      have hx₁ : (hpart b₁ hb₁).1.some ∈ part b₁ := (hpart b₁ hb₁).1.some_mem
      have hx₂ : (hpart b₂ hb₂).1.some ∈ part b₂ := (hpart b₂ hb₂).1.some_mem
      have hval : (hpart b₁ hb₁).1.some = (hpart b₂ hb₂).1.some := Subtype.ext_iff.mp hEq
      by_contra hne
      have hne' : b₁ ≠ b₂ := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hdisj hb₁ hb₂ hne') hx₁ (hval ▸ hx₂)
    exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hJfin.to_subtype _ hinj)
  let Lf : Finset G := hLfin.toFinset
  have hLf_eq : (Lf : Set G) = L := hLfin.coe_toFinset
  have hpart_fin : ∀ b ∈ Lf, (part b).Finite := fun b hb ↦
    hJfin.sdiff.subset (hpart b (hLf_eq ▸ hb)).2
  have hCJ_disj_parts : (Lf : Set G).PairwiseDisjoint (fun b ↦ C ∩ part b) :=
    (hLf_eq.symm ▸ hdisj).mono fun _ ↦ Set.inter_subset_right
  have hCJ_fin_parts : ∀ b ∈ Lf, (C ∩ part b).Finite := fun b hb ↦
    (hpart_fin b hb).inter_of_right C
  have hunion_Lf : (⋃ b ∈ Lf, part b) = J \ B := by
    simpa only [Finset.mem_coe, ← hLf_eq] using hunion
  have hCJ_split : C ∩ J = (B ∩ J) ∪ ⋃ b ∈ Lf, (C ∩ part b) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hxC, hxJ⟩
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, hxJ⟩
      · have hxm : x ∈ ⋃ b ∈ Lf, part b := hunion_Lf.symm ▸ ⟨hxJ, hxB⟩
        simp only [Set.mem_iUnion] at hxm
        rcases hxm with ⟨b, hb, hxpb⟩
        exact Or.inr ⟨b, hb, hxC, hxpb⟩
    · rintro (⟨hxB, hxJ⟩ | ⟨b, hb, hxC, hxpb⟩)
      · exact ⟨hBC hxB, hxJ⟩
      · exact ⟨hxC, ((hpart b (hLf_eq ▸ hb)).2 hxpb).1⟩
  have hBJ_disj : Disjoint (B ∩ J) (⋃ b ∈ Lf, (C ∩ part b)) := by
    rw [Set.disjoint_iUnion₂_right]
    intro b hb
    rw [Set.disjoint_left]
    intro x hxBJ hxCb
    exact ((hpart b (hLf_eq ▸ hb)).2 hxCb.2).2 hxBJ.1
  have hCJ_card : (C ∩ J).ncard = (B ∩ J).ncard + ∑ b ∈ Lf, (C ∩ part b).ncard := by
    have hfinU : (⋃ b ∈ Lf, (C ∩ part b)).Finite := Set.Finite.biUnion Lf.finite_toSet hCJ_fin_parts
    rw [hCJ_split, Set.ncard_union_eq hBJ_disj (hJfin.inter_of_right B) hfinU,
      ncard_finset_biUnion_eq_sum Lf _ hCJ_disj_parts hCJ_fin_parts]
  have hJstar_card : (J \ B).ncard = ∑ b ∈ Lf, (part b).ncard := by
    rw [← hunion_Lf, ncard_finset_biUnion_eq_sum Lf part (hLf_eq.symm ▸ hdisj) hpart_fin]
  have hJ_split : (B ∩ J).ncard + (J \ B).ncard = J.ncard := by
    rw [Set.inter_comm B J]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard J B hJfin
  have hsum_parts : Set.familyDensity 𝒥 A * ((J \ B).ncard : ℝ) ≤
      ∑ b ∈ Lf, ((C ∩ part b).ncard : ℝ) := by
    rw [hJstar_card, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    obtain ⟨Jb, hJb, hcard_eq, hle_int⟩ := htrans b (hLf_eq ▸ hb)
    calc Set.familyDensity 𝒥 A * ((part b).ncard : ℝ)
        = Set.familyDensity 𝒥 A * (Jb.ncard : ℝ) := by rw [hcard_eq]
      _ ≤ ((A ∩ Jb).ncard : ℝ) := Set.familyDensity_mul_le_ncard hJb
      _ ≤ ((C ∩ part b).ncard : ℝ) := Nat.cast_le.mpr hle_int
  have hA1 : 0 ≤ 1 - Set.familyDensity 𝒥 A := sub_nonneg.mpr (Set.familyDensity_le_one _ _)
  have hB_mul : Set.familyDensity 𝒥 B * (J.ncard : ℝ) ≤ ((B ∩ J).ncard : ℝ) :=
    Set.familyDensity_mul_le_ncard hJ
  have hJ_split_real : ((J \ B).ncard : ℝ) = (J.ncard : ℝ) - ((B ∩ J).ncard : ℝ) := by
    have hs : ((B ∩ J).ncard : ℝ) + ((J \ B).ncard : ℝ) = (J.ncard : ℝ) := by
      exact_mod_cast hJ_split
    linarith
  have hCJ_card_real : ((C ∩ J).ncard : ℝ) =
      ((B ∩ J).ncard : ℝ) + ∑ b ∈ Lf, ((C ∩ part b).ncard : ℝ) := by
    exact_mod_cast hCJ_card
  have hbound_real : (Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B -
      Set.familyDensity 𝒥 A * Set.familyDensity 𝒥 B) * (J.ncard : ℝ) ≤ ((C ∩ J).ncard : ℝ) := by
    nlinarith
  exact (le_div_iff₀ hJpos).mpr hbound_real

/-- **Shnirel'man's inequality in right-partially-ordered groups**: if `(1, x) ∩ B` is nonempty
and finite for every `J ∈ downwardFinitePosSubsets G` and `x ∈ J \ B`, then
`σ_𝒥(A) + σ_𝒥(B) - σ_𝒥(A) σ_𝒥(B) ≤ σ_𝒥(A *₀ B)`. -/
@[to_additive
  /-- **Shnirel'man's inequality in right-partially-ordered additive groups**: if `(0, x) ∩ B` is
  nonempty and finite for every `J ∈ downwardFinitePosSubsets G` and `x ∈ J \ B`, then
  `σ_𝒥(A) + σ_𝒥(B) - σ_𝒥(A) σ_𝒥(B) ≤ σ_𝒥(A +₀ B)`. -/]
theorem shnirelmann_inequality_downward_right {G : Type*} [Group G] [PartialOrder G]
    [MulRightMono G] {A B : Set G}
    (hBstar : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    let 𝒥 := downwardFinitePosSubsets G
    Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B -
        Set.familyDensity 𝒥 A * Set.familyDensity 𝒥 B ≤
      Set.familyDensity 𝒥 (Set.mulWithOne A B) := by
  refine downwardDensity_ineq_of_partition (Set.subset_mulWithOne_right A B) fun J hJ hJstar ↦ ?_
  have hJfin := finite_of_mem_downwardFinitePosSubsets hJ
  have hJdown := isPosDownwardClosed_of_mem_downwardFinitePosSubsets hJ
  obtain ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hdown⟩ :=
    exists_downwardClosed_partition_right hJdown hJstar (hBstar J hJ)
  refine ⟨L, part, hLne, hpart, hdisj, hunion, fun b hbL ↦ ?_⟩
  let Jb : Set G := (fun x ↦ x * b⁻¹) '' part b
  refine ⟨Jb, ⟨(hJfin.sdiff.subset (hpart b hbL).2).image _, (hpart b hbL).1.image _, hdown b hbL⟩,
    Set.ncard_image_of_injective _ (mul_left_injective b⁻¹), ?_⟩
  refine Set.ncard_le_ncard_of_injOn (fun a ↦ a * b) ?_
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    ((hJfin.sdiff.subset (hpart b hbL).2).inter_of_right _)
  rintro a ⟨haA, x, hxpb, rfl⟩
  exact ⟨Set.mem_mulWithOne.mpr ⟨_, Set.mem_insert_of_mem 1 haA, b,
    Set.mem_insert_of_mem 1 (hLB hbL), rfl⟩, by simpa using hxpb⟩

/-- **Shnirel'man's inequality in left-partially-ordered groups**: if `(1, x) ∩ B` is nonempty
and finite for every `J ∈ downwardFinitePosSubsets G` and `x ∈ J \ B`, then
`σ_𝒥(A) + σ_𝒥(B) - σ_𝒥(A) σ_𝒥(B) ≤ σ_𝒥(B *₀ A)`. -/
@[to_additive
  /-- **Shnirel'man's inequality in left-partially-ordered additive groups**: if `(0, x) ∩ B` is
  nonempty and finite for every `J ∈ downwardFinitePosSubsets G` and `x ∈ J \ B`, then
  `σ_𝒥(A) + σ_𝒥(B) - σ_𝒥(A) σ_𝒥(B) ≤ σ_𝒥(B +₀ A)`. -/]
theorem shnirelmann_inequality_downward_left {G : Type*} [Group G] [PartialOrder G] [MulLeftMono G]
    {A B : Set G}
    (hBstar : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    let 𝒥 := downwardFinitePosSubsets G
    Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B -
        Set.familyDensity 𝒥 A * Set.familyDensity 𝒥 B ≤
      Set.familyDensity 𝒥 (Set.mulWithOne B A) := by
  refine downwardDensity_ineq_of_partition (Set.subset_mulWithOne_left B A) fun J hJ hJstar ↦ ?_
  have hJfin := finite_of_mem_downwardFinitePosSubsets hJ
  have hJdown := isPosDownwardClosed_of_mem_downwardFinitePosSubsets hJ
  obtain ⟨L, part, hLne, hLB, hpart, hdisj, hunion, hdown⟩ :=
    exists_downwardClosed_partition_left hJdown hJstar (hBstar J hJ)
  refine ⟨L, part, hLne, hpart, hdisj, hunion, fun b hbL ↦ ?_⟩
  let Jb : Set G := (fun x ↦ b⁻¹ * x) '' part b
  refine ⟨Jb, ⟨(hJfin.sdiff.subset (hpart b hbL).2).image _, (hpart b hbL).1.image _, hdown b hbL⟩,
    Set.ncard_image_of_injective _ (mul_right_injective b⁻¹), ?_⟩
  refine Set.ncard_le_ncard_of_injOn (fun a ↦ b * a) ?_
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    ((hJfin.sdiff.subset (hpart b hbL).2).inter_of_right _)
  rintro a ⟨haA, x, hxpb, rfl⟩
  exact ⟨Set.mem_mulWithOne.mpr ⟨b, Set.mem_insert_of_mem 1 (hLB hbL), _,
    Set.mem_insert_of_mem 1 haA, rfl⟩, by simpa using hxpb⟩

/-- Multiplicative complement form of Shnirel'man's inequality for `List.prodWithOne` in
right-partially-ordered groups. -/
@[to_additive
  /-- Multiplicative complement form of Shnirel'man's inequality for `List.sumWithZero` in
  right-partially-ordered additive groups. -/]
theorem one_sub_downwardDensity_prodWithOne_le_right {G : Type*} [Group G] [PartialOrder G]
    [MulRightMono G] (As : List (Set G))
    (hAs : ∀ B ∈ As, ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    1 - Set.familyDensity (downwardFinitePosSubsets G) (List.prodWithOne As) ≤
      (As.map fun A ↦ 1 - Set.familyDensity (downwardFinitePosSubsets G) A).prod := by
  induction As using List.reverseRecOn with
  | nil =>
    simp only [List.prodWithOne_nil, List.map_nil, List.prod_nil]
    linarith [Set.familyDensity_nonneg (downwardFinitePosSubsets G) ({1} : Set G)]
  | append_singleton As B ih =>
    have hAs' := fun C hC ↦ hAs C (List.mem_append_left [B] hC)
    have hB := hAs B (List.mem_append_right As (List.mem_singleton_self B))
    have hprod : List.prodWithOne (As ++ [B]) = Set.mulWithOne (List.prodWithOne As) B := by
      rw [List.prodWithOne_append, List.prodWithOne_cons_eq_mulWithOne, List.prodWithOne_nil,
        Set.mulWithOne_singleton_one_right, Set.mulWithOne_insert_one_right]
    rw [hprod, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    have hsh := shnirelmann_inequality_downward_right (A := List.prodWithOne As) (B := B) hB
    have hineq : 1 - Set.familyDensity (downwardFinitePosSubsets G)
          (Set.mulWithOne (List.prodWithOne As) B) ≤
        (1 - Set.familyDensity (downwardFinitePosSubsets G) (List.prodWithOne As)) *
          (1 - Set.familyDensity (downwardFinitePosSubsets G) B) := by linarith
    exact hineq.trans (mul_le_mul_of_nonneg_right (ih hAs')
      (sub_nonneg.mpr (Set.familyDensity_le_one _ _)))

/-- Multiplicative complement form of Shnirel'man's inequality for `List.prodWithOne` in
left-partially-ordered groups. -/
@[to_additive
  /-- Multiplicative complement form of Shnirel'man's inequality for `List.sumWithZero` in
  left-partially-ordered additive groups. -/]
theorem one_sub_downwardDensity_prodWithOne_le_left {G : Type*} [Group G] [PartialOrder G]
    [MulLeftMono G] (As : List (Set G))
    (hAs : ∀ B ∈ As, ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ B,
      (Set.Ioo (1 : G) x ∩ B).Nonempty ∧ (Set.Ioo (1 : G) x ∩ B).Finite) :
    1 - Set.familyDensity (downwardFinitePosSubsets G) (List.prodWithOne As) ≤
      (As.map fun A ↦ 1 - Set.familyDensity (downwardFinitePosSubsets G) A).prod := by
  induction As with
  | nil =>
    simp only [List.prodWithOne_nil, List.map_nil, List.prod_nil]
    linarith [Set.familyDensity_nonneg (downwardFinitePosSubsets G) ({1} : Set G)]
  | cons A As ih =>
    have hAs' := fun C hC ↦ hAs C (List.mem_cons_of_mem A hC)
    have hA := hAs A (List.mem_cons_self)
    rw [List.prodWithOne_cons_eq_mulWithOne, List.map_cons, List.prod_cons]
    have hsh := shnirelmann_inequality_downward_left (A := List.prodWithOne As) (B := A) hA
    have hineq : 1 - Set.familyDensity (downwardFinitePosSubsets G)
          (Set.mulWithOne A (List.prodWithOne As)) ≤
        (1 - Set.familyDensity (downwardFinitePosSubsets G) A) *
          (1 - Set.familyDensity (downwardFinitePosSubsets G) (List.prodWithOne As)) := by
      linarith
    exact hineq.trans (mul_le_mul_of_nonneg_left (ih hAs')
      (sub_nonneg.mpr (Set.familyDensity_le_one _ _)))

/-- $h$-fold Shnirel'man inequality `1 - σ_𝒥(A ^₀ h) ≤ (1 - σ_𝒥(A)) ^ h` in
right-partially-ordered groups. -/
@[to_additive
  /-- $h$-fold Shnirel'man inequality `1 - σ_𝒥(h •₀ A) ≤ (1 - σ_𝒥(A)) ^ h` in
  right-partially-ordered additive groups. -/]
theorem one_sub_downwardDensity_powWithOne_le_right {G : Type*} [Group G] [PartialOrder G]
    [MulRightMono G] {A : Set G}
    (hA : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ A,
      (Set.Ioo (1 : G) x ∩ A).Nonempty ∧ (Set.Ioo (1 : G) x ∩ A).Finite) :
    ∀ h : ℕ, 1 - Set.familyDensity (downwardFinitePosSubsets G) (Set.powWithOne A h) ≤
      (1 - Set.familyDensity (downwardFinitePosSubsets G) A) ^ h
  | 0 => by
    simp only [Set.powWithOne_zero, pow_zero]
    linarith [Set.familyDensity_nonneg (downwardFinitePosSubsets G) ({1} : Set G)]
  | h + 1 => by
    have ih := one_sub_downwardDensity_powWithOne_le_right hA h
    rw [Set.powWithOne_succ, pow_succ]
    have hsh := shnirelmann_inequality_downward_right (A := Set.powWithOne A h) (B := A) hA
    have hineq : 1 - Set.familyDensity (downwardFinitePosSubsets G)
          (Set.mulWithOne (Set.powWithOne A h) A) ≤
        (1 - Set.familyDensity (downwardFinitePosSubsets G) (Set.powWithOne A h)) *
          (1 - Set.familyDensity (downwardFinitePosSubsets G) A) := by linarith
    exact hineq.trans
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (Set.familyDensity_le_one _ _)))

/-- $h$-fold Shnirel'man inequality `1 - σ_𝒥(A ^₀ h) ≤ (1 - σ_𝒥(A)) ^ h` in
left-partially-ordered groups. -/
@[to_additive
  /-- $h$-fold Shnirel'man inequality `1 - σ_𝒥(h •₀ A) ≤ (1 - σ_𝒥(A)) ^ h` in
  left-partially-ordered additive groups. -/]
theorem one_sub_downwardDensity_powWithOne_le_left {G : Type*} [Group G] [PartialOrder G]
    [MulLeftMono G] {A : Set G}
    (hA : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ A,
      (Set.Ioo (1 : G) x ∩ A).Nonempty ∧ (Set.Ioo (1 : G) x ∩ A).Finite) :
    ∀ h : ℕ, 1 - Set.familyDensity (downwardFinitePosSubsets G) (Set.powWithOne A h) ≤
      (1 - Set.familyDensity (downwardFinitePosSubsets G) A) ^ h
  | 0 => by
    simp only [Set.powWithOne_zero, pow_zero]
    linarith [Set.familyDensity_nonneg (downwardFinitePosSubsets G) ({1} : Set G)]
  | h + 1 => by
    have ih := one_sub_downwardDensity_powWithOne_le_left hA h
    nth_rw 1 [Nat.add_comm h 1]
    rw [Set.powWithOne_add, Set.powWithOne_one, Set.mulWithOne_insert_one_left, pow_succ']
    have hsh := shnirelmann_inequality_downward_left (A := Set.powWithOne A h) (B := A) hA
    have hineq : 1 - Set.familyDensity (downwardFinitePosSubsets G)
          (Set.mulWithOne A (Set.powWithOne A h)) ≤
        (1 - Set.familyDensity (downwardFinitePosSubsets G) A) *
          (1 - Set.familyDensity (downwardFinitePosSubsets G) (Set.powWithOne A h)) := by
      linarith
    exact hineq.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (Set.familyDensity_le_one _ _)))

/-- **Order-theoretic Shnirel'man basis theorem**: in a partially ordered group with finite
positive open intervals `(1, x)`, if `0 < σ_𝒥(A)` and `(1, x) ∩ A ≠ ∅` for all `J ∈ 𝒥` and
`x ∈ J \ A`, then `insert 1 (posCone G) ⊆ A ^₀ h` for some `h ≥ 1`. -/
@[to_additive
  /-- **Order-theoretic Shnirel'man basis theorem (additive form)**: in an additive partially
  ordered group with finite positive open intervals `(0, x)`, if `0 < σ_𝒥(A)` and
  `(0, x) ∩ A ≠ ∅` for all `J ∈ 𝒥` and `x ∈ J \ A`, then `insert 0 (posCone G) ⊆ h •₀ A` for some
  `h ≥ 1`. -/]
theorem exists_insert_one_posCone_subset_powWithOne_of_pos {G : Type*} [Group G] [PartialOrder G]
    [MulLeftMono G] [MulRightMono G] {A : Set G}
    (hIoo : ∀ x ∈ posCone G, (Set.Ioo (1 : G) x).Finite)
    (hAstar : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ A, (Set.Ioo (1 : G) x ∩ A).Nonempty)
    (hpos : 0 < Set.familyDensity (downwardFinitePosSubsets G) A) :
    ∃ h : ℕ, 1 ≤ h ∧ insert (1 : G) (posCone G) ⊆ Set.powWithOne A h := by
  let 𝒥 := downwardFinitePosSubsets G
  have h1α : 1 - Set.familyDensity 𝒥 A < 1 := sub_lt_self 1 hpos
  obtain ⟨m, hm_lt⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / 2) h1α
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, pow_zero] at hm_lt
    norm_num at hm_lt
  have hAstar' : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ A,
      (Set.Ioo (1 : G) x ∩ A).Nonempty ∧ (Set.Ioo (1 : G) x ∩ A).Finite :=
    fun J hJ x hx ↦ ⟨hAstar J hJ x hx,
      (hIoo x (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx.1)).inter_of_left A⟩
  have hdens_gt : 1 / 2 < Set.familyDensity 𝒥 (Set.powWithOne A m) := by
    have hbd := one_sub_downwardDensity_powWithOne_le_right hAstar' m
    linarith
  refine ⟨2 * m, by omega, ?_⟩
  rw [two_mul, Set.powWithOne_add]
  refine insert_one_posCone_subset_mulWithOne_of_one_lt_familyDensity_add
    (fun _ hJ ↦ finite_of_mem_downwardFinitePosSubsets hJ) ?_ ?_ (by linarith)
  · rintro x ⟨hxpos, hxnot⟩
    exact Ioo_one_mem_downwardFinitePosSubsets (hIoo x hxpos) hxpos hxnot
  · intro x hxAtom
    have hxA : x ∈ A := Set.mem_of_singleton_mem_of_familyDensity_pos
      ((singleton_mem_downwardFinitePosSubsets_iff).mpr hxAtom) hpos
    exact Or.inl (Set.subset_powWithOne hm_pos hxA)

@[to_additive]
private lemma powWithOne_subset_insert_one_posCone {G : Type*} [Group G] [Preorder G]
    [MulRightMono G] {A : Set G} (hAsub : A ⊆ posCone G) :
    ∀ k : ℕ, Set.powWithOne A k ⊆ insert (1 : G) (posCone G)
  | 0 => by simp
  | k + 1 => by
    rw [Set.powWithOne_succ]
    intro z hz
    rw [Set.mem_mulWithOne] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ insert (1 : G) (posCone G) := by
      rcases ha with rfl | ha'
      · exact Set.mem_insert 1 _
      · exact powWithOne_subset_insert_one_posCone hAsub k ha'
    have hb' : b ∈ insert (1 : G) (posCone G) := by
      rcases hb with rfl | hb'
      · exact Set.mem_insert 1 _
      · exact Or.inr (hAsub hb')
    rcases ha' with rfl | ha_pos <;> rcases hb' with rfl | hb_pos
    · simp
    · simpa using Or.inr hb_pos
    · simpa using Or.inr ha_pos
    · exact Or.inr (mul_mem_posCone_of_mulRightMono ha_pos hb_pos)

/-- When additionally `A ⊆ posCone G`, the order-theoretic Shnirel'man basis theorem yields the
exact equality `A ^₀ h = insert 1 (posCone G)`. -/
@[to_additive
  /-- When additionally `A ⊆ posCone G`, the additive order-theoretic Shnirel'man basis theorem
  yields the exact equality `h •₀ A = insert 0 (posCone G)`. -/]
theorem exists_powWithOne_eq_insert_one_posCone_of_pos {G : Type*} [Group G] [PartialOrder G]
    [MulLeftMono G] [MulRightMono G] {A : Set G} (hAsub : A ⊆ posCone G)
    (hIoo : ∀ x ∈ posCone G, (Set.Ioo (1 : G) x).Finite)
    (hAstar : ∀ J ∈ downwardFinitePosSubsets G, ∀ x ∈ J \ A, (Set.Ioo (1 : G) x ∩ A).Nonempty)
    (hpos : 0 < Set.familyDensity (downwardFinitePosSubsets G) A) :
    ∃ h : ℕ, 1 ≤ h ∧ Set.powWithOne A h = insert (1 : G) (posCone G) := by
  obtain ⟨h, hh, hsub⟩ := exists_insert_one_posCone_subset_powWithOne_of_pos hIoo hAstar hpos
  exact ⟨h, hh, Set.Subset.antisymm (powWithOne_subset_insert_one_posCone hAsub h) hsub⟩

end ShnirelmannGroup

end Group
