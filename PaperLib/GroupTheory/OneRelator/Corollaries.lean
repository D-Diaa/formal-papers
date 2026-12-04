module

public import PaperLib.GroupTheory.OneRelator.Magnus

/-!
# Corollaries of Cyclicity of Torsion Centralizers in One-Relator Groups

This module derives standard consequences of
`Group.isCyclic_centralizer_of_isOneRelatorGroup_of_isOfFinOrder` for one-relator groups and
minimal normal generator ranks of relation kernels in free groups:

1. Commutativity of centralizers of nonidentity finite-order elements in one-relator groups.
2. Obstructions to being a one-relator group from a non-cyclic or nonabelian centralizer of a
   nonidentity finite-order element (including an elementwise commutator witness form).
3. Normal generator rank lower bounds `2 ≤ N.normalGenRank` (and `¬ N.HasNormalGenRankLE 1`) for
   relation kernels `N ⊴ FreeGroup α` whose quotient `FreeGroup α ⧸ N` has a nonidentity
   finite-order element with non-cyclic or nonabelian centralizer.

## Main declarations

* `Group.isMulCommutative_centralizer_of_isOneRelatorGroup_of_isOfFinOrder`
* `Group.not_isOneRelatorGroup_of_isOfFinOrder_not_isCyclic_centralizer`
* `Group.not_isOneRelatorGroup_of_isOfFinOrder_nonabelian_centralizer`
* `Group.not_isOneRelatorGroup_of_isOfFinOrder_not_commute_in_centralizer`
* `FreeGroup.two_le_normalGenRank_of_isOfFinOrder_not_isCyclic_centralizer`
* `FreeGroup.two_le_normalGenRank_of_isOfFinOrder_nonabelian_centralizer`
* `FreeGroup.not_hasNormalGenRankLE_one_of_isOfFinOrder_not_isCyclic_centralizer`
* `FreeGroup.not_hasNormalGenRankLE_one_of_isOfFinOrder_nonabelian_centralizer`
-/

public section

universe u

namespace Group

/-- In every one-relator group, the centralizer of every nonidentity element of finite order is
abelian. -/
theorem isMulCommutative_centralizer_of_isOneRelatorGroup_of_isOfFinOrder
    {G : Type u} [Group G] [IsOneRelatorGroup G] {x : G} (hx : x ≠ 1) (htors : IsOfFinOrder x) :
    IsMulCommutative (Subgroup.centralizer ({x} : Set G)) := by
  have hcyc : IsCyclic (Subgroup.centralizer ({x} : Set G)) :=
    isCyclic_centralizer_of_isOneRelatorGroup_of_isOfFinOrder hx htors
  exact ⟨⟨fun a b ↦ (IsCyclic.commGroup (α := Subgroup.centralizer ({x} : Set G))).mul_comm a b⟩⟩

/-- **Non-Cyclic Torsion Centralizer Obstruction**: if a group `G` contains a nonidentity element
of finite order whose centralizer is not cyclic, then `G` is not a one-relator group. -/
theorem not_isOneRelatorGroup_of_isOfFinOrder_not_isCyclic_centralizer
    {G : Type u} [Group G] {x : G} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hnc : ¬ IsCyclic (Subgroup.centralizer ({x} : Set G))) :
    ¬ IsOneRelatorGroup G := by
  intro _
  exact hnc (isCyclic_centralizer_of_isOneRelatorGroup_of_isOfFinOrder hx htors)

/-- **Nonabelian Torsion Centralizer Obstruction**: if a group `G` contains a nonidentity element
of finite order whose centralizer is nonabelian, then `G` is not a one-relator group. -/
theorem not_isOneRelatorGroup_of_isOfFinOrder_nonabelian_centralizer
    {G : Type u} [Group G] {x : G} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hna : ¬ IsMulCommutative (Subgroup.centralizer ({x} : Set G))) :
    ¬ IsOneRelatorGroup G := by
  intro _
  exact hna (isMulCommutative_centralizer_of_isOneRelatorGroup_of_isOfFinOrder hx htors)

/-- Elementwise form of the nonabelian torsion centralizer obstruction: if `G` contains a
nonidentity element `x` of finite order and two non-commuting elements `a, b` that both commute
with `x`, then `G` is not a one-relator group. -/
theorem not_isOneRelatorGroup_of_isOfFinOrder_not_commute_in_centralizer
    {G : Type u} [Group G] {x a b : G} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (ha : a ∈ Subgroup.centralizer ({x} : Set G))
    (hb : b ∈ Subgroup.centralizer ({x} : Set G)) (hab : a * b ≠ b * a) :
    ¬ IsOneRelatorGroup G := by
  refine not_isOneRelatorGroup_of_isOfFinOrder_nonabelian_centralizer hx htors fun hcomm ↦ hab ?_
  have hsub : (⟨a, ha⟩ : Subgroup.centralizer ({x} : Set G)) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
    hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
  exact congrArg Subtype.val hsub

end Group

namespace FreeGroup

/-- If a quotient `FreeGroup α ⧸ N` has a nonidentity element of finite order whose centralizer is
not cyclic, then `2 ≤ N.normalGenRank`. -/
theorem two_le_normalGenRank_of_isOfFinOrder_not_isCyclic_centralizer
    {α : Type u} (N : Subgroup (FreeGroup α)) [N.Normal]
    {x : FreeGroup α ⧸ N} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hnc : ¬ IsCyclic (Subgroup.centralizer ({x} : Set (FreeGroup α ⧸ N)))) :
    2 ≤ N.normalGenRank :=
  two_le_normalGenRank_of_not_isOneRelatorGroup N
    (Group.not_isOneRelatorGroup_of_isOfFinOrder_not_isCyclic_centralizer hx htors hnc)

/-- If a quotient `FreeGroup α ⧸ N` has a nonidentity element of finite order whose centralizer is
nonabelian, then `2 ≤ N.normalGenRank`. -/
theorem two_le_normalGenRank_of_isOfFinOrder_nonabelian_centralizer
    {α : Type u} (N : Subgroup (FreeGroup α)) [N.Normal]
    {x : FreeGroup α ⧸ N} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hna : ¬ IsMulCommutative (Subgroup.centralizer ({x} : Set (FreeGroup α ⧸ N)))) :
    2 ≤ N.normalGenRank :=
  two_le_normalGenRank_of_not_isOneRelatorGroup N
    (Group.not_isOneRelatorGroup_of_isOfFinOrder_nonabelian_centralizer hx htors hna)

/-- If a quotient `FreeGroup α ⧸ N` has a nonidentity element of finite order whose centralizer is
not cyclic, then `N` cannot be normally generated by a single element. -/
theorem not_hasNormalGenRankLE_one_of_isOfFinOrder_not_isCyclic_centralizer
    {α : Type u} (N : Subgroup (FreeGroup α)) [N.Normal]
    {x : FreeGroup α ⧸ N} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hnc : ¬ IsCyclic (Subgroup.centralizer ({x} : Set (FreeGroup α ⧸ N)))) :
    ¬ N.HasNormalGenRankLE 1 :=
  not_hasNormalGenRankLE_one_of_not_isOneRelatorGroup N
    (Group.not_isOneRelatorGroup_of_isOfFinOrder_not_isCyclic_centralizer hx htors hnc)

/-- If a quotient `FreeGroup α ⧸ N` has a nonidentity element of finite order whose centralizer is
nonabelian, then `N` cannot be normally generated by a single element. -/
theorem not_hasNormalGenRankLE_one_of_isOfFinOrder_nonabelian_centralizer
    {α : Type u} (N : Subgroup (FreeGroup α)) [N.Normal]
    {x : FreeGroup α ⧸ N} (hx : x ≠ 1) (htors : IsOfFinOrder x)
    (hna : ¬ IsMulCommutative (Subgroup.centralizer ({x} : Set (FreeGroup α ⧸ N)))) :
    ¬ N.HasNormalGenRankLE 1 :=
  not_hasNormalGenRankLE_one_of_not_isOneRelatorGroup N
    (Group.not_isOneRelatorGroup_of_isOfFinOrder_nonabelian_centralizer hx htors hna)

end FreeGroup

end
