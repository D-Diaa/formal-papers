module

public import PaperLib.Algebra.Nearring.Ideal
public import Mathlib.Data.Finset.Defs

/-!
# Quasi-Ideals and Bi-Ideals of Nearrings

Theory of quasi-ideals and bi-ideals in (right) nearrings, formalized under standard Lean axioms,
unifying one-sided `N`-subgroups and one-sided or two-sided nearring ideals inside a hierarchy of
additive subgroup subsets closed under arbitrary and finite intersections:

1. Quasi-ideals (`Nearring.IsQuasiIdeal`) of a right nearring `N`, defined as additive subgroup
   subsets `Q ⊆ N` satisfying `(Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q`, together with elementwise
   characterization (`Nearring.isQuasiIdeal_iff_forall`), unconditional containment of left/right
   `N`-subgroups (`Nearring.IsLeftNSubgroup.isQuasiIdeal`,
   `Nearring.IsRightNSubgroup.isQuasiIdeal`), right ideals
   (`PaperLib.Nearring.IsRightIdeal.isQuasiIdeal`), and two-sided ideals
   (`PaperLib.Nearring.IsIdeal.isQuasiIdeal`), containment of left ideals in zero-symmetric right
   nearrings (`∀ n : N, n * 0 = 0`, `PaperLib.Nearring.IsLeftIdeal.isQuasiIdeal`), and closure
   under binary, set-family, indexed, bounded indexed, and `Finset`-indexed intersections.
2. Bi-ideals (`Nearring.IsBiIdeal`) of a right nearring `N`, defined as additive subgroup subsets
   `B ⊆ N` satisfying `B * Set.univ * B ⊆ B`, together with elementwise characterization
   (`Nearring.isBiIdeal_iff_forall`), the implication `Nearring.IsQuasiIdeal.isBiIdeal` and induced
   hierarchy from `N`-subgroups and right/two-sided ideals (and from left ideals under
   zero-symmetry `∀ n : N, n * 0 = 0`), and closure under arbitrary (`sInter`, `iInter`, `biInter`)
   and finite (`inter`, `Finset`-indexed `biInter`) intersections.
3. Non-tautology non-examples (`∅`, `{0, 1} ⊆ ℤ`) and proper, nonzero witnesses on `ℤ`,
   `Nearring.LeftConst (ℤ × ℤ)` (`Nearring.leftConstFstZeroSet`), and `ℤ × Nearring.LeftConst ℤ`
   (`Nearring.prodFstZeroSet`).

## Main declarations
- `Nearring.IsQuasiIdeal`, `Nearring.isQuasiIdeal_iff`, `Nearring.isQuasiIdeal_iff_forall`:
  quasi-ideals of a right nearring and their set-level and elementwise characterizations.
- `Nearring.IsLeftNSubgroup.isQuasiIdeal`, `Nearring.IsRightNSubgroup.isQuasiIdeal`,
  `PaperLib.Nearring.IsLeftIdeal.isQuasiIdeal`, `PaperLib.Nearring.IsRightIdeal.isQuasiIdeal`,
  `PaperLib.Nearring.IsIdeal.isQuasiIdeal`: containment of one-sided `N`-subgroups and
  right/two-sided ideals in quasi-ideals, and of left ideals under zero-symmetry.
- `Nearring.IsQuasiIdeal.inter`, `Nearring.isQuasiIdeal_sInter`, `Nearring.isQuasiIdeal_iInter`,
  `Nearring.isQuasiIdeal_biInter`, `Nearring.isQuasiIdeal_biInter_finset`: binary, arbitrary, and
  finite intersection stability for quasi-ideals.
- `Nearring.IsBiIdeal`, `Nearring.isBiIdeal_iff`, `Nearring.isBiIdeal_iff_forall`: bi-ideals of a
  right nearring and their set-level and elementwise characterizations.
- `Nearring.IsQuasiIdeal.isBiIdeal`, `Nearring.IsLeftNSubgroup.isBiIdeal`,
  `Nearring.IsRightNSubgroup.isBiIdeal`, `PaperLib.Nearring.IsLeftIdeal.isBiIdeal`,
  `PaperLib.Nearring.IsRightIdeal.isBiIdeal`, `PaperLib.Nearring.IsIdeal.isBiIdeal`: hierarchy
  from quasi-ideals, `N`-subgroups, and ideals (with zero-symmetry for left ideals) to bi-ideals.
- `Nearring.isBiIdeal_sInter`, `Nearring.isBiIdeal_iInter`, `Nearring.isBiIdeal_biInter`,
  `Nearring.IsBiIdeal.inter`, `Nearring.isBiIdeal_biInter_finset`: arbitrary and finite
  intersection stability for bi-ideals.
- `Nearring.exists_nontrivial_isQuasiIdeal`, `Nearring.exists_nontrivial_isBiIdeal`: proper,
  nonzero witnesses on nontrivial non-distributive right nearrings.

## References
- G. Pilz, *Near-Rings: The Theory and its Applications*, North-Holland, 1977.
- J. D. P. Meldrum, *Near-rings and their links with groups*, Pitman, 1985.
- J. R. Clay, *Nearrings: Geneses and Applications*, Oxford University Press, 1992.
- G. F. Birkenmeier, H. E. Heatherly, and E. Lee, *Prime ideals and prime radicals in near-rings*,
  Monatshefte für Mathematik (1994), DOI: 10.1007/bf01299701.
-/

public section

section QuasiIdealsAndBiIdeals

open scoped Pointwise

namespace Nearring

section GeneralNearring

variable {N : Type*} [Nearring N]

/-- A subset `Q` of a right nearring `N` is a quasi-ideal of `N` if `Q` is an additive subgroup
subset of `N` and `(Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q`. -/
@[expose] def IsQuasiIdeal (Q : Set N) : Prop :=
  IsAddSubgroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q

/-- Definitional formula for `Nearring.IsQuasiIdeal`. -/
theorem isQuasiIdeal_def (Q : Set N) :
    IsQuasiIdeal Q = (IsAddSubgroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q) :=
  rfl

/-- Characterization of `Nearring.IsQuasiIdeal Q` via additive subgroup closure and
`(Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q`. -/
@[simp, grind =]
theorem isQuasiIdeal_iff {Q : Set N} :
    IsQuasiIdeal Q ↔ IsAddSubgroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q :=
  Iff.rfl

/-- Every quasi-ideal of a right nearring is an additive subgroup subset. -/
theorem IsQuasiIdeal.isAddSubgroupSet {Q : Set N} (hQ : IsQuasiIdeal Q) :
    IsAddSubgroupSet Q :=
  hQ.1

/-- Every quasi-ideal `Q` of a right nearring satisfies
`(Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q`. -/
theorem IsQuasiIdeal.mul_univ_inter_univ_mul_subset {Q : Set N} (hQ : IsQuasiIdeal Q) :
    (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q :=
  hQ.2

/-- Every quasi-ideal of a right nearring contains `0`. -/
theorem IsQuasiIdeal.zero_mem {Q : Set N} (hQ : IsQuasiIdeal Q) : (0 : N) ∈ Q :=
  hQ.isAddSubgroupSet.zero_mem

/-- Every quasi-ideal of a right nearring is closed under addition. -/
theorem IsQuasiIdeal.add_mem {Q : Set N} (hQ : IsQuasiIdeal Q) {a b : N}
    (ha : a ∈ Q) (hb : b ∈ Q) : a + b ∈ Q :=
  hQ.isAddSubgroupSet.add_mem ha hb

/-- Every quasi-ideal of a right nearring is closed under negation. -/
theorem IsQuasiIdeal.neg_mem {Q : Set N} (hQ : IsQuasiIdeal Q) {a : N}
    (ha : a ∈ Q) : -a ∈ Q :=
  hQ.isAddSubgroupSet.neg_mem ha

/-- Every quasi-ideal of a right nearring is closed under subtraction. -/
theorem IsQuasiIdeal.sub_mem {Q : Set N} (hQ : IsQuasiIdeal Q) {a b : N}
    (ha : a ∈ Q) (hb : b ∈ Q) : a - b ∈ Q :=
  hQ.isAddSubgroupSet.sub_mem ha hb

/-- Every element lying simultaneously in `Q * Set.univ` and `Set.univ * Q` belongs to a
quasi-ideal `Q`. -/
theorem IsQuasiIdeal.mem_of_mem_mul_univ_of_mem_univ_mul {Q : Set N} (hQ : IsQuasiIdeal Q)
    {x : N} (hx₁ : x ∈ Q * Set.univ) (hx₂ : x ∈ Set.univ * Q) : x ∈ Q :=
  hQ.mul_univ_inter_univ_mul_subset ⟨hx₁, hx₂⟩

/-- Elementwise characterization of quasi-ideals of a right nearring `N`: an additive subgroup
subset `Q` is a quasi-ideal if and only if every `x : N` expressible both as `q₁ * n₁`
(`q₁ ∈ Q`, `n₁ : N`) and as `n₂ * q₂` (`n₂ : N`, `q₂ ∈ Q`) belongs to `Q`. -/
theorem isQuasiIdeal_iff_forall {Q : Set N} :
    IsQuasiIdeal Q ↔
      IsAddSubgroupSet Q ∧
        ∀ x : N, (∃ q₁ ∈ Q, ∃ n₁ : N, q₁ * n₁ = x) →
          (∃ n₂ : N, ∃ q₂ ∈ Q, n₂ * q₂ = x) → x ∈ Q := by
  refine ⟨fun hQ ↦ ⟨hQ.isAddSubgroupSet, ?_⟩, fun ⟨hAdd, hMem⟩ ↦ ⟨hAdd, ?_⟩⟩
  · rintro _ ⟨q₁, hq₁, n₁, rfl⟩ ⟨n₂, q₂, hq₂, hEq⟩
    exact hQ.mem_of_mem_mul_univ_of_mem_univ_mul (Set.mul_mem_mul hq₁ (Set.mem_univ n₁))
      (hEq ▸ Set.mul_mem_mul (Set.mem_univ n₂) hq₂)
  · rintro x ⟨⟨q₁, hq₁, n₁, _, rfl⟩, ⟨n₂, _, q₂, hq₂, hEq⟩⟩
    exact hMem (q₁ * n₁) ⟨q₁, hq₁, n₁, rfl⟩ ⟨n₂, q₂, hq₂, hEq⟩

/-- Every left `N`-subgroup of a right nearring `N` is a quasi-ideal of `N`. -/
theorem IsLeftNSubgroup.isQuasiIdeal {S : Set N} (hS : IsLeftNSubgroup S) :
    IsQuasiIdeal S :=
  ⟨hS.isAddSubgroupSet, Set.inter_subset_right.trans hS.univ_mul_subset⟩

/-- Every right `N`-subgroup of a right nearring `N` is a quasi-ideal of `N`. -/
theorem IsRightNSubgroup.isQuasiIdeal {S : Set N} (hS : IsRightNSubgroup S) :
    IsQuasiIdeal S :=
  ⟨hS.isAddSubgroupSet, Set.inter_subset_left.trans hS.mul_univ_subset⟩

/-- In every right nearring `N`, the zero singleton `{0}` is a quasi-ideal. -/
theorem isQuasiIdeal_singleton_zero : IsQuasiIdeal ({0} : Set N) :=
  isRightNSubgroup_singleton_zero.isQuasiIdeal

/-- The whole nearring `Set.univ` is a quasi-ideal. -/
theorem isQuasiIdeal_univ : IsQuasiIdeal (Set.univ : Set N) :=
  isLeftNSubgroup_univ.isQuasiIdeal

/-- The binary intersection of two quasi-ideals of a right nearring `N` is a quasi-ideal. -/
theorem IsQuasiIdeal.inter {Q₁ Q₂ : Set N} (h₁ : IsQuasiIdeal Q₁) (h₂ : IsQuasiIdeal Q₂) :
    IsQuasiIdeal (Q₁ ∩ Q₂) :=
  ⟨h₁.isAddSubgroupSet.inter h₂.isAddSubgroupSet, fun _ ⟨hxL, hxR⟩ ↦
    ⟨h₁.mem_of_mem_mul_univ_of_mem_univ_mul
        (Set.mul_subset_mul_right Set.inter_subset_left hxL)
        (Set.mul_subset_mul_left Set.inter_subset_left hxR),
      h₂.mem_of_mem_mul_univ_of_mem_univ_mul
        (Set.mul_subset_mul_right Set.inter_subset_right hxL)
        (Set.mul_subset_mul_left Set.inter_subset_right hxR)⟩⟩

/-- Any set-family intersection `⋂₀ 𝒬` of quasi-ideals of a right nearring `N` is a
quasi-ideal. -/
theorem isQuasiIdeal_sInter {𝒬 : Set (Set N)} (h𝒬 : ∀ Q ∈ 𝒬, IsQuasiIdeal Q) :
    IsQuasiIdeal (⋂₀ 𝒬) :=
  ⟨isAddSubgroupSet_sInter fun Q hQ ↦ (h𝒬 Q hQ).isAddSubgroupSet,
    fun _ ⟨hxL, hxR⟩ Q hQ ↦
      (h𝒬 Q hQ).mem_of_mem_mul_univ_of_mem_univ_mul
        (Set.mul_subset_mul_right (Set.sInter_subset_of_mem hQ) hxL)
        (Set.mul_subset_mul_left (Set.sInter_subset_of_mem hQ) hxR)⟩

/-- Any indexed intersection `⋂ i, Q i` of quasi-ideals of a right nearring `N` is a
quasi-ideal. -/
theorem isQuasiIdeal_iInter {ι : Sort*} {Q : ι → Set N} (hQ : ∀ i, IsQuasiIdeal (Q i)) :
    IsQuasiIdeal (⋂ i, Q i) :=
  Set.sInter_range Q ▸ isQuasiIdeal_sInter (Set.forall_mem_range.mpr hQ)

/-- Any bounded indexed intersection `⋂ i ∈ I, Q i` of quasi-ideals of a right nearring `N` is a
quasi-ideal. -/
theorem isQuasiIdeal_biInter {ι : Type*} {I : Set ι} {Q : ι → Set N}
    (hQ : ∀ i ∈ I, IsQuasiIdeal (Q i)) :
    IsQuasiIdeal (⋂ i ∈ I, Q i) :=
  isQuasiIdeal_iInter fun i ↦ isQuasiIdeal_iInter (hQ i)

/-- Any finite indexed intersection `⋂ i ∈ s, Q i` (`s : Finset ι`) of quasi-ideals of a right
nearring `N` is a quasi-ideal. -/
theorem isQuasiIdeal_biInter_finset {ι : Type*} {s : Finset ι} {Q : ι → Set N}
    (hQ : ∀ i ∈ s, IsQuasiIdeal (Q i)) :
    IsQuasiIdeal (⋂ i ∈ s, Q i) :=
  isQuasiIdeal_biInter (I := (s : Set ι)) hQ

/-- The empty subset of a right nearring `N` is never a quasi-ideal. -/
theorem not_isQuasiIdeal_empty : ¬ IsQuasiIdeal (∅ : Set N) :=
  fun h ↦ not_isAddSubgroupSet_empty h.isAddSubgroupSet

/-- A subset `B` of a right nearring `N` is a bi-ideal of `N` if `B` is an additive subgroup
subset of `N` and `B * Set.univ * B ⊆ B`. -/
@[expose] def IsBiIdeal (B : Set N) : Prop :=
  IsAddSubgroupSet B ∧ B * Set.univ * B ⊆ B

/-- Definitional formula for `Nearring.IsBiIdeal`. -/
theorem isBiIdeal_def (B : Set N) :
    IsBiIdeal B = (IsAddSubgroupSet B ∧ B * Set.univ * B ⊆ B) :=
  rfl

/-- Characterization of `Nearring.IsBiIdeal B` via additive subgroup closure and
`B * Set.univ * B ⊆ B`. -/
@[simp, grind =]
theorem isBiIdeal_iff {B : Set N} :
    IsBiIdeal B ↔ IsAddSubgroupSet B ∧ B * Set.univ * B ⊆ B :=
  Iff.rfl

/-- Every bi-ideal of a right nearring is an additive subgroup subset. -/
theorem IsBiIdeal.isAddSubgroupSet {B : Set N} (hB : IsBiIdeal B) :
    IsAddSubgroupSet B :=
  hB.1

/-- Every bi-ideal `B` of a right nearring satisfies `B * Set.univ * B ⊆ B`. -/
theorem IsBiIdeal.mul_univ_mul_subset {B : Set N} (hB : IsBiIdeal B) :
    B * Set.univ * B ⊆ B :=
  hB.2

/-- Every bi-ideal of a right nearring contains `0`. -/
theorem IsBiIdeal.zero_mem {B : Set N} (hB : IsBiIdeal B) : (0 : N) ∈ B :=
  hB.isAddSubgroupSet.zero_mem

/-- Every bi-ideal of a right nearring is closed under addition. -/
theorem IsBiIdeal.add_mem {B : Set N} (hB : IsBiIdeal B) {a b : N}
    (ha : a ∈ B) (hb : b ∈ B) : a + b ∈ B :=
  hB.isAddSubgroupSet.add_mem ha hb

/-- Every bi-ideal of a right nearring is closed under negation. -/
theorem IsBiIdeal.neg_mem {B : Set N} (hB : IsBiIdeal B) {a : N}
    (ha : a ∈ B) : -a ∈ B :=
  hB.isAddSubgroupSet.neg_mem ha

/-- Every bi-ideal of a right nearring is closed under subtraction. -/
theorem IsBiIdeal.sub_mem {B : Set N} (hB : IsBiIdeal B) {a b : N}
    (ha : a ∈ B) (hb : b ∈ B) : a - b ∈ B :=
  hB.isAddSubgroupSet.sub_mem ha hb

/-- If `b₁, b₂ ∈ B` for a bi-ideal `B` of a right nearring `N` and `n : N`, then
`b₁ * n * b₂ ∈ B`. -/
theorem IsBiIdeal.mul_mem_of_mem_of_mem {B : Set N} (hB : IsBiIdeal B)
    {b₁ : N} (hb₁ : b₁ ∈ B) (n : N) {b₂ : N} (hb₂ : b₂ ∈ B) :
    b₁ * n * b₂ ∈ B :=
  hB.mul_univ_mul_subset (Set.mul_mul_mem_mul_mul hb₁ (Set.mem_univ n) hb₂)

/-- Elementwise characterization of bi-ideals of a right nearring `N`. -/
theorem isBiIdeal_iff_forall {B : Set N} :
    IsBiIdeal B ↔
      IsAddSubgroupSet B ∧ ∀ b₁ ∈ B, ∀ (n : N), ∀ b₂ ∈ B, b₁ * n * b₂ ∈ B := by
  refine ⟨fun hB ↦ ⟨hB.isAddSubgroupSet, fun b₁ hb₁ n b₂ hb₂ ↦
    hB.mul_mem_of_mem_of_mem hb₁ n hb₂⟩, fun ⟨hAdd, hMul⟩ ↦ ⟨hAdd, fun x hx ↦ ?_⟩⟩
  rcases Set.mem_mul_mul_iff.mp hx with ⟨b₁, hb₁, n, _, b₂, hb₂, rfl⟩
  exact hMul b₁ hb₁ n b₂ hb₂

/-- Every quasi-ideal of a right nearring `N` is a bi-ideal of `N`. -/
theorem IsQuasiIdeal.isBiIdeal {Q : Set N} (hQ : IsQuasiIdeal Q) : IsBiIdeal Q :=
  ⟨hQ.isAddSubgroupSet, fun _ hx ↦ hQ.mem_of_mem_mul_univ_of_mem_univ_mul
    (Set.mul_univ_mul_subset_mul_univ hx) (Set.mul_univ_mul_subset_univ_mul hx)⟩

/-- Every left `N`-subgroup of a right nearring `N` is a bi-ideal of `N`. -/
theorem IsLeftNSubgroup.isBiIdeal {S : Set N} (hS : IsLeftNSubgroup S) : IsBiIdeal S :=
  hS.isQuasiIdeal.isBiIdeal

/-- Every right `N`-subgroup of a right nearring `N` is a bi-ideal of `N`. -/
theorem IsRightNSubgroup.isBiIdeal {S : Set N} (hS : IsRightNSubgroup S) : IsBiIdeal S :=
  hS.isQuasiIdeal.isBiIdeal

/-- In every right nearring `N`, the zero singleton `{0}` is a bi-ideal. -/
theorem isBiIdeal_singleton_zero : IsBiIdeal ({0} : Set N) :=
  isQuasiIdeal_singleton_zero.isBiIdeal

/-- The whole nearring `Set.univ` is a bi-ideal. -/
theorem isBiIdeal_univ : IsBiIdeal (Set.univ : Set N) :=
  isQuasiIdeal_univ.isBiIdeal

/-- Any set-family intersection `⋂₀ ℬ` of bi-ideals of a right nearring `N` is a bi-ideal of `N`. -/
theorem isBiIdeal_sInter {ℬ : Set (Set N)} (hℬ : ∀ B ∈ ℬ, IsBiIdeal B) :
    IsBiIdeal (⋂₀ ℬ) :=
  ⟨isAddSubgroupSet_sInter fun B hB ↦ (hℬ B hB).isAddSubgroupSet, fun _ hx B hB ↦
    (hℬ B hB).mul_univ_mul_subset <|
      Set.mul_mul_subset_mul_mul (Set.sInter_subset_of_mem hB) Set.Subset.rfl
        (Set.sInter_subset_of_mem hB) hx⟩

/-- Any indexed intersection `⋂ i, B i` of bi-ideals of a right nearring `N` is a bi-ideal of
`N`. -/
theorem isBiIdeal_iInter {ι : Sort*} {B : ι → Set N} (hB : ∀ i, IsBiIdeal (B i)) :
    IsBiIdeal (⋂ i, B i) :=
  Set.sInter_range B ▸ isBiIdeal_sInter (Set.forall_mem_range.mpr hB)

/-- Any bounded indexed intersection `⋂ i ∈ I, B i` of bi-ideals of a right nearring `N` is a
bi-ideal of `N`. -/
theorem isBiIdeal_biInter {ι : Type*} {I : Set ι} {B : ι → Set N}
    (hB : ∀ i ∈ I, IsBiIdeal (B i)) :
    IsBiIdeal (⋂ i ∈ I, B i) :=
  isBiIdeal_iInter fun i ↦ isBiIdeal_iInter (hB i)

/-- The binary intersection `B₁ ∩ B₂` of two bi-ideals of a right nearring `N` is a bi-ideal of
`N`. -/
theorem IsBiIdeal.inter {B₁ B₂ : Set N} (h₁ : IsBiIdeal B₁) (h₂ : IsBiIdeal B₂) :
    IsBiIdeal (B₁ ∩ B₂) := by
  rw [isBiIdeal_iff_forall]
  exact ⟨h₁.isAddSubgroupSet.inter h₂.isAddSubgroupSet, fun b₁ hb₁ n b₂ hb₂ ↦
    ⟨h₁.mul_mem_of_mem_of_mem hb₁.1 n hb₂.1, h₂.mul_mem_of_mem_of_mem hb₁.2 n hb₂.2⟩⟩

/-- Any finite indexed intersection `⋂ i ∈ s, B i` (`s : Finset ι`) of bi-ideals of a right
nearring `N` is a bi-ideal of `N`. -/
theorem isBiIdeal_biInter_finset {ι : Type*} {s : Finset ι} {B : ι → Set N}
    (hB : ∀ i ∈ s, IsBiIdeal (B i)) :
    IsBiIdeal (⋂ i ∈ s, B i) :=
  isBiIdeal_biInter (I := (s : Set ι)) hB

/-- The empty subset of a right nearring `N` is never a bi-ideal. -/
theorem not_isBiIdeal_empty : ¬ IsBiIdeal (∅ : Set N) :=
  fun h ↦ not_isAddSubgroupSet_empty h.isAddSubgroupSet

end GeneralNearring

end Nearring

namespace PaperLib.Nearring

section IdealToQuasiAndBiIdeal

open _root_.Nearring

variable {N : Type*} [Nearring N]

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every left ideal of `N` is a
quasi-ideal of `N`. -/
theorem IsLeftIdeal.isQuasiIdeal {S : Set N} (hS : IsLeftIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    IsQuasiIdeal S :=
  (hS.isLeftNSubgroup hz).isQuasiIdeal

/-- Every right ideal of a right nearring `N` is a quasi-ideal of `N`. -/
theorem IsRightIdeal.isQuasiIdeal {S : Set N} (hS : IsRightIdeal S) :
    IsQuasiIdeal S :=
  hS.isRightNSubgroup.isQuasiIdeal

/-- Every two-sided ideal of a right nearring `N` is a quasi-ideal of `N`. -/
theorem IsIdeal.isQuasiIdeal {S : Set N} (hS : IsIdeal S) :
    IsQuasiIdeal S :=
  hS.isRightIdeal.isQuasiIdeal

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every left ideal of `N` is a
bi-ideal of `N`. -/
theorem IsLeftIdeal.isBiIdeal {S : Set N} (hS : IsLeftIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    IsBiIdeal S :=
  (hS.isQuasiIdeal hz).isBiIdeal

/-- Every right ideal of a right nearring `N` is a bi-ideal of `N`. -/
theorem IsRightIdeal.isBiIdeal {S : Set N} (hS : IsRightIdeal S) :
    IsBiIdeal S :=
  hS.isQuasiIdeal.isBiIdeal

/-- Every two-sided ideal of a right nearring `N` is a bi-ideal of `N`. -/
theorem IsIdeal.isBiIdeal {S : Set N} (hS : IsIdeal S) :
    IsBiIdeal S :=
  hS.isQuasiIdeal.isBiIdeal

end IdealToQuasiAndBiIdeal

end PaperLib.Nearring

namespace Nearring

section ConcreteQuasiAndBiIdealWitnesses

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a quasi-ideal. -/
theorem not_isQuasiIdeal_pair_zero_one_int :
    ¬ IsQuasiIdeal ({0, 1} : Set ℤ) :=
  fun h ↦ not_isAddSubgroupSet_pair_zero_one_int h.isAddSubgroupSet

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a bi-ideal. -/
theorem not_isBiIdeal_pair_zero_one_int :
    ¬ IsBiIdeal ({0, 1} : Set ℤ) :=
  fun h ↦ not_isAddSubgroupSet_pair_zero_one_int h.isAddSubgroupSet

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a quasi-ideal of
`ℤ`. -/
theorem isQuasiIdeal_zmultiples_int (d : ℤ) :
    IsQuasiIdeal (AddSubgroup.zmultiples d : Set ℤ) :=
  (PaperLib.Nearring.isIdeal_zmultiples_int d).isQuasiIdeal

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a bi-ideal of
`ℤ`. -/
theorem isBiIdeal_zmultiples_int (d : ℤ) :
    IsBiIdeal (AddSubgroup.zmultiples d : Set ℤ) :=
  (PaperLib.Nearring.isIdeal_zmultiples_int d).isBiIdeal

/-- The proper, nonzero subset `leftConstFstZeroSet` is a quasi-ideal of the non-distributive
nearring `LeftConst (ℤ × ℤ)`. -/
theorem isQuasiIdeal_leftConstFstZeroSet :
    IsQuasiIdeal leftConstFstZeroSet :=
  PaperLib.Nearring.isRightIdeal_leftConstFstZeroSet.isQuasiIdeal

/-- The proper, nonzero subset `leftConstFstZeroSet` is a bi-ideal of the non-distributive
nearring `LeftConst (ℤ × ℤ)`. -/
theorem isBiIdeal_leftConstFstZeroSet :
    IsBiIdeal leftConstFstZeroSet :=
  isQuasiIdeal_leftConstFstZeroSet.isBiIdeal

/-- The proper, nonzero subset `prodFstZeroSet` is a quasi-ideal of the non-distributive product
nearring `ℤ × LeftConst ℤ`. -/
theorem isQuasiIdeal_prodFstZeroSet :
    IsQuasiIdeal prodFstZeroSet :=
  PaperLib.Nearring.isIdeal_prodFstZeroSet.isQuasiIdeal

/-- The proper, nonzero subset `prodFstZeroSet` is a bi-ideal of the non-distributive product
nearring `ℤ × LeftConst ℤ`. -/
theorem isBiIdeal_prodFstZeroSet :
    IsBiIdeal prodFstZeroSet :=
  PaperLib.Nearring.isIdeal_prodFstZeroSet.isBiIdeal

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero
quasi-ideal. -/
theorem exists_nontrivial_isQuasiIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (Q : Set N),
      ¬ LeftDistribClass N ∧ Q ≠ {0} ∧ Q ≠ Set.univ ∧ IsQuasiIdeal Q :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isQuasiIdeal_leftConstFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero
bi-ideal. -/
theorem exists_nontrivial_isBiIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (B : Set N),
      ¬ LeftDistribClass N ∧ B ≠ {0} ∧ B ≠ Set.univ ∧ IsBiIdeal B :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isBiIdeal_leftConstFstZeroSet⟩

end ConcreteQuasiAndBiIdealWitnesses

end Nearring

end QuasiIdealsAndBiIdeals
