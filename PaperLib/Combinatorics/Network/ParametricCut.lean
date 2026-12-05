module

public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Network.AuxiliaryTerminals.Paths
public import TauCeti.Combinatorics.Network.CutSubmodular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parametric Minimum Cuts and Picard's Maximum-Weight Closure Duality

Topkis submodular dominance and cross-parameter uncrossing for terminal-cut families,
Gallo–Grigoriadis–Tarjan (GGT) monotone parametric networks, concavity of affine-parametric
minimum-cut value functions, and Picard's reduction of maximum-weight closures to minimum cuts.

## Main declarations

* `TauCeti.TerminalCut.HasSubmodularDominance`, `TauCeti.TerminalCut.HasStrictSubmodularDominance`,
  `TauCeti.TerminalCut.IsMinimum.uncross_of_hasSubmodularDominance`,
  `TauCeti.TerminalCut.smallest_subset_of_hasSubmodularDominance`,
  `TauCeti.TerminalCut.largest_subset_of_hasSubmodularDominance`,
  `TauCeti.TerminalCut.IsMinimum.subset_of_hasStrictSubmodularDominance`,
  `TauCeti.TerminalCut.ncard_range_smallest_le`, `TauCeti.TerminalCut.minimumValue_affine_concave`:
  dominance, uncrossing, monotone extremal cuts, chain bounds, and affine value concavity.
* `TauCeti.IsGGTParametricCapacity`, `TauCeti.IsGGTParametricCapacity.isSubmodular_arrowSum`,
  `TauCeti.IsGGTParametricCapacity.hasSubmodularDominance`,
  `TauCeti.IsGGTParametricCapacity.smallest_subset`,
  `TauCeti.IsGGTParametricCapacity.largest_subset`,
  `TauCeti.IsGGTParametricCapacity.ncard_range_smallest_le`: GGT parametric capacity families.
* `TauCeti.IsClosedSet`, `TauCeti.closureWeight`, `TauCeti.posWeightSum`,
  `TauCeti.maxClosureWeight`, `TauCeti.picardCapacity`, `TauCeti.arrowSum_picardCapacity`,
  `TauCeti.isClosedSet_toLeft_of_isMinimum_picardCapacity`,
  `TauCeti.closureWeight_le_toLeft_of_isMinimum_picardCapacity`,
  `TauCeti.isMinimum_picardCapacity_insert_inr_false`,
  `TauCeti.maxClosureWeight_eq_posWeightSum_sub_minimumValue`: Picard closure–minimum-cut duality.
-/

@[expose] public section

namespace TauCeti
open Finset Sum

universe u v w z

/-! ### 1. Submodular Dominance, Uncrossing, and Nested Minimum-Cut Chains -/

namespace TerminalCut
section EmptyAdmissible
/-- Every vertex subset `S` is admissible for empty terminal sets `A = ∅` and `B = ∅`. -/
@[simp] theorem isAdmissible_empty {V : Type u} (S : Finset V) : IsAdmissible ∅ ∅ S :=
  isAdmissible_iff.mpr ⟨empty_subset S, disjoint_empty_right S⟩
end EmptyAdmissible

section DominanceDefs
variable {V : Type u} {K : Type w} [DecidableEq V]

/-- Topkis submodular dominance on admissible `A`–`B` cuts: `g (S ∪ T) + f (S ∩ T) ≤ f S + g T`. -/
def HasSubmodularDominance [Add K] [LE K] (A B : Finset V) (f g : Finset V → K) : Prop :=
  ∀ ⦃S T : Finset V⦄, IsAdmissible A B S → IsAdmissible A B T → g (S ∪ T) + f (S ∩ T) ≤ f S + g T

/-- Definitional unfolding of `TauCeti.TerminalCut.HasSubmodularDominance`. -/
theorem hasSubmodularDominance_def [Add K] [LE K] (A B : Finset V) (f g : Finset V → K) :
    HasSubmodularDominance A B f g = (∀ ⦃S T : Finset V⦄, IsAdmissible A B S →
      IsAdmissible A B T → g (S ∪ T) + f (S ∩ T) ≤ f S + g T) := rfl

/-- Characterization of `TauCeti.TerminalCut.HasSubmodularDominance` on admissible `A`--`B` cuts. -/
@[simp, grind =] theorem hasSubmodularDominance_iff [Add K] [LE K]
    {A B : Finset V} {f g : Finset V → K} : HasSubmodularDominance A B f g ↔
      ∀ ⦃S T : Finset V⦄, IsAdmissible A B S → IsAdmissible A B T →
        g (S ∪ T) + f (S ∩ T) ≤ f S + g T := Iff.rfl

/-- Global submodular dominance of `f` over itself (`A = ∅`, `B = ∅`) equals `IsSubmodular f`. -/
@[grind =] theorem hasSubmodularDominance_empty_self_iff [Add K] [LE K] {f : Finset V → K} :
    HasSubmodularDominance ∅ ∅ f f ↔ IsSubmodular f := by
  rw [hasSubmodularDominance_iff, isSubmodular_def]
  exact ⟨fun h S T ↦ h (isAdmissible_empty S) (isAdmissible_empty T), fun h _ _ _ _ ↦ h _ _⟩

/-- Every submodular set function lies in submodular dominance over itself on `A`–`B` cuts. -/
theorem _root_.TauCeti.IsSubmodular.hasSubmodularDominance [Add K] [LE K] {f : Finset V → K}
    (hf : IsSubmodular f) (A B : Finset V) : HasSubmodularDominance A B f f :=
  fun _ _ _ _ ↦ hf.apply _ _

/-- Pointwise addition preserves submodular dominance. -/
theorem HasSubmodularDominance.add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {A B : Finset V} {f₁ g₁ f₂ g₂ : Finset V → K}
    (h₁ : HasSubmodularDominance A B f₁ g₁) (h₂ : HasSubmodularDominance A B f₂ g₂) :
    HasSubmodularDominance A B (fun S ↦ f₁ S + f₂ S) (fun S ↦ g₁ S + g₂ S) := fun S T hS hT ↦ by
  calc (g₁ (S ∪ T) + g₂ (S ∪ T)) + (f₁ (S ∩ T) + f₂ (S ∩ T))
      = (g₁ (S ∪ T) + f₁ (S ∩ T)) + (g₂ (S ∪ T) + f₂ (S ∩ T)) := by ac_rfl
    _ ≤ (f₁ S + g₁ T) + (f₂ S + g₂ T) := add_le_add (h₁ hS hT) (h₂ hS hT)
    _ = (f₁ S + f₂ S) + (g₁ T + g₂ T) := by ac_rfl

/-- Modular vertex-sum dominance when `w₂ v ≤ w₁ v` for all `v`. -/
theorem hasSubmodularDominance_finsetSum [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (A B : Finset V) {w₁ w₂ : V → K} (hw : ∀ v, w₂ v ≤ w₁ v) :
    HasSubmodularDominance A B (fun S ↦ ∑ v ∈ S, w₁ v) (fun S ↦ ∑ v ∈ S, w₂ v) := by
  intro S T _ _; dsimp only; rw [← sdiff_union_self_eq_union, sum_union sdiff_disjoint]
  conv_rhs => rw [← sdiff_union_inter S T, sum_union (disjoint_sdiff_inter S T)]
  calc (∑ v ∈ S \ T, w₂ v + ∑ v ∈ T, w₂ v) + ∑ v ∈ S ∩ T, w₁ v
      = ∑ v ∈ S \ T, w₂ v + (∑ v ∈ S ∩ T, w₁ v + ∑ v ∈ T, w₂ v) := by ac_rfl
    _ ≤ ∑ v ∈ S \ T, w₁ v + (∑ v ∈ S ∩ T, w₁ v + ∑ v ∈ T, w₂ v) :=
        add_le_add_left (sum_le_sum fun v _ ↦ hw v) _
    _ = (∑ v ∈ S \ T, w₁ v + ∑ v ∈ S ∩ T, w₁ v) + ∑ v ∈ T, w₂ v := by ac_rfl

/-- Shifting a submodular function by decreasing modular vertex weights preserves dominance. -/
theorem _root_.TauCeti.IsSubmodular.hasSubmodularDominance_add_finsetSum
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset V → K}
    (hf : IsSubmodular f) (A B : Finset V) {w₁ w₂ : V → K} (hw : ∀ v, w₂ v ≤ w₁ v) :
    HasSubmodularDominance A B (fun S ↦ f S + ∑ v ∈ S, w₁ v) (fun S ↦ f S + ∑ v ∈ S, w₂ v) :=
  (hf.hasSubmodularDominance A B).add (hasSubmodularDominance_finsetSum A B hw)

/-- Strict Topkis submodular dominance on admissible `A`–`B` cuts when `¬ S ⊆ T`. -/
def HasStrictSubmodularDominance [Add K] [LT K] (A B : Finset V) (f g : Finset V → K) : Prop :=
  ∀ ⦃S T : Finset V⦄, IsAdmissible A B S → IsAdmissible A B T → ¬ S ⊆ T →
    g (S ∪ T) + f (S ∩ T) < f S + g T

/-- Definitional unfolding of `TauCeti.TerminalCut.HasStrictSubmodularDominance`. -/
theorem hasStrictSubmodularDominance_def [Add K] [LT K] (A B : Finset V) (f g : Finset V → K) :
    HasStrictSubmodularDominance A B f g = (∀ ⦃S T : Finset V⦄, IsAdmissible A B S →
      IsAdmissible A B T → ¬ S ⊆ T → g (S ∪ T) + f (S ∩ T) < f S + g T) := rfl

/-- Characterization of `TauCeti.TerminalCut.HasStrictSubmodularDominance` on admissible cuts. -/
@[simp, grind =] theorem hasStrictSubmodularDominance_iff [Add K] [LT K]
    {A B : Finset V} {f g : Finset V → K} : HasStrictSubmodularDominance A B f g ↔
      ∀ ⦃S T : Finset V⦄, IsAdmissible A B S → IsAdmissible A B T → ¬ S ⊆ T →
        g (S ∪ T) + f (S ∩ T) < f S + g T := Iff.rfl

/-- Strict submodular dominance implies weak submodular dominance. -/
theorem HasStrictSubmodularDominance.hasSubmodularDominance [AddCommSemigroup K] [Preorder K]
    {A B : Finset V} {f g : Finset V → K} (hfg : HasStrictSubmodularDominance A B f g) :
    HasSubmodularDominance A B f g := fun S T hS hT ↦
  if hST : S ⊆ T then by rw [union_eq_right.mpr hST, inter_eq_left.mpr hST, add_comm]
  else (hfg hS hT hST).le

/-- Shifting a submodular function by strictly decreasing modular weights away from `A ∪ B` yields
strict submodular dominance on admissible `A`–`B` cuts. -/
theorem _root_.TauCeti.IsSubmodular.hasStrictSubmodularDominance_add_finsetSum
    [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K] {f : Finset V → K}
    (hf : IsSubmodular f) (A B : Finset V) {w₁ w₂ : V → K}
    (hw : ∀ v, v ∉ A → v ∉ B → w₂ v < w₁ v) :
    HasStrictSubmodularDominance A B (fun S ↦ f S + ∑ v ∈ S, w₁ v)
      (fun S ↦ f S + ∑ v ∈ S, w₂ v) := by
  intro S T hS hT hnotSub; obtain ⟨v₀, hv₀S, hv₀T⟩ := not_subset.mp hnotSub
  have hlt (v : V) (hvA : v ∈ S) (hvB : v ∉ T) : w₂ v < w₁ v :=
    hw v (fun hA ↦ hvB (hT.subset hA)) (disjoint_left.mp hS.disjoint hvA)
  have hsum_lt : ∑ v ∈ S \ T, w₂ v < ∑ v ∈ S \ T, w₁ v :=
    sum_lt_sum (fun v hv ↦ (hlt v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).le)
      ⟨v₀, mem_sdiff.mpr ⟨hv₀S, hv₀T⟩, hlt v₀ hv₀S hv₀T⟩
  have hmod_lt : (∑ v ∈ S ∪ T, w₂ v) + ∑ v ∈ S ∩ T, w₁ v < (∑ v ∈ S, w₁ v) + ∑ v ∈ T, w₂ v := by
    rw [← sdiff_union_self_eq_union, sum_union sdiff_disjoint]
    conv_rhs => rw [← sdiff_union_inter S T, sum_union (disjoint_sdiff_inter S T)]
    calc (∑ v ∈ S \ T, w₂ v + ∑ v ∈ T, w₂ v) + ∑ v ∈ S ∩ T, w₁ v
        = ∑ v ∈ S \ T, w₂ v + (∑ v ∈ S ∩ T, w₁ v + ∑ v ∈ T, w₂ v) := by ac_rfl
      _ < ∑ v ∈ S \ T, w₁ v + (∑ v ∈ S ∩ T, w₁ v + ∑ v ∈ T, w₂ v) := add_lt_add_left hsum_lt _
      _ = (∑ v ∈ S \ T, w₁ v + ∑ v ∈ S ∩ T, w₁ v) + ∑ v ∈ T, w₂ v := by ac_rfl
  calc (f (S ∪ T) + ∑ v ∈ S ∪ T, w₂ v) + (f (S ∩ T) + ∑ v ∈ S ∩ T, w₁ v)
      = (f (S ∪ T) + f (S ∩ T)) + (∑ v ∈ S ∪ T, w₂ v + ∑ v ∈ S ∩ T, w₁ v) := by ac_rfl
    _ < (f S + f T) + (∑ v ∈ S, w₁ v + ∑ v ∈ T, w₂ v) :=
        add_lt_add_of_le_of_lt (hf.apply S T) hmod_lt
    _ = (f S + ∑ v ∈ S, w₁ v) + (f T + ∑ v ∈ T, w₂ v) := by ac_rfl
end DominanceDefs

section UncrossingAndMonotonicity
variable {V : Type u} {K : Type w} [DecidableEq V]

/-- **Cross-parameter uncrossing.** If `g` lies in submodular dominance over `f` on admissible
`A`–`B` cuts, `S` minimizes `f`, and `T` minimizes `g`, then `S ∩ T` minimizes `f` and `S ∪ T`
minimizes `g`. -/
theorem IsMinimum.uncross_of_hasSubmodularDominance
    [AddCommMonoid K] [Preorder K] [IsOrderedCancelAddMonoid K] {A B S T : Finset V}
    {f g : Finset V → K} (hfg : HasSubmodularDominance A B f g)
    (hS : IsMinimum f A B S) (hT : IsMinimum g A B T) :
    IsMinimum f A B (S ∩ T) ∧ IsMinimum g A B (S ∪ T) := by
  have hinter := hS.admissible.inter hT.admissible
  have hunion := hS.admissible.union hT.admissible
  have hdom := (hfg hS.admissible hT.admissible).trans_eq (add_comm _ _)
  have hf_le := le_of_add_le_add_left ((add_le_add_left (hT.le hunion) _).trans hdom)
  have hg_le := le_of_add_le_add_right ((add_le_add_right (hS.le hinter) _).trans hdom)
  exact ⟨isMinimum_iff.mpr ⟨hinter, fun U hU ↦ hf_le.trans (hS.le hU)⟩,
    isMinimum_iff.mpr ⟨hunion, fun U hU ↦ hg_le.trans (hT.le hU)⟩⟩

/-- **Strong nesting under strict submodular dominance.** Every minimum `A`–`B` cut `S` for `f` is
a subset of every minimum `A`–`B` cut `T` for `g`. -/
theorem IsMinimum.subset_of_hasStrictSubmodularDominance
    [AddCommMonoid K] [Preorder K] [AddLeftMono K] [AddRightMono K] {A B S T : Finset V}
    {f g : Finset V → K} (hfg : HasStrictSubmodularDominance A B f g)
    (hS : IsMinimum f A B S) (hT : IsMinimum g A B T) : S ⊆ T := by
  by_contra hnotSub; refine (hfg hS.admissible hT.admissible hnotSub).not_ge ?_
  rw [add_comm (g (S ∪ T))]
  exact add_le_add (hS.le (hS.admissible.inter hT.admissible))
    (hT.le (hS.admissible.union hT.admissible))

/-- **Monotonicity of smallest minimum cuts.** -/
theorem smallest_subset_of_hasSubmodularDominance
    [Finite V] [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] {A B : Finset V}
    {f g : Finset V → K} (hf : IsSubmodular f) (hg : IsSubmodular g) (hAB : Disjoint A B)
    (hfg : HasSubmodularDominance A B f g) : smallest hf hAB ⊆ smallest hg hAB :=
  ((isLeast_smallest hf hAB).2 (((isLeast_smallest hf hAB).1.uncross_of_hasSubmodularDominance hfg
    (isLeast_smallest hg hAB).1).1)).trans inter_subset_right

/-- **Monotonicity of largest minimum cuts.** -/
theorem largest_subset_of_hasSubmodularDominance
    [Finite V] [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] {A B : Finset V}
    {f g : Finset V → K} (hf : IsSubmodular f) (hg : IsSubmodular g) (hAB : Disjoint A B)
    (hfg : HasSubmodularDominance A B f g) : largest hf hAB ⊆ largest hg hAB :=
  subset_union_left.trans ((isGreatest_largest hg hAB).2
    (((isGreatest_largest hf hAB).1.uncross_of_hasSubmodularDominance hfg
      (isGreatest_largest hg hAB).1).2))

/-- Under strict submodular dominance, `largest hf hAB ⊆ smallest hg hAB`. -/
theorem largest_subset_smallest_of_hasStrictSubmodularDominance
    [Finite V] [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] {A B : Finset V}
    {f g : Finset V → K} (hf : IsSubmodular f) (hg : IsSubmodular g) (hAB : Disjoint A B)
    (hfg : HasStrictSubmodularDominance A B f g) : largest hf hAB ⊆ smallest hg hAB :=
  (isGreatest_largest hf hAB).1.subset_of_hasStrictSubmodularDominance hfg
    (isLeast_smallest hg hAB).1
end UncrossingAndMonotonicity

section ChainBounds
variable {V : Type u} {K : Type w} {Λ : Type z}

/-- Any chain of admissible `A`–`B` cuts (`A ∩ B = ∅`) on a finite vertex type has cardinality at
most `Fintype.card V - A.card - B.card + 1`. -/
theorem ncard_le_of_isChain_admissible [Fintype V] {A B : Finset V}
    (hAB : Disjoint A B) {𝒞 : Set (Finset V)} (hchain : IsChain (· ⊆ ·) 𝒞)
    (hadm : ∀ S ∈ 𝒞, IsAdmissible A B S) : 𝒞.ncard ≤ Fintype.card V - A.card - B.card + 1 := by
  classical
  have hmaps : ∀ S ∈ 𝒞, (S \ A).card ∈ (range (Fintype.card V - A.card - B.card + 1) : Set ℕ) := by
    intro S hS
    have hle : (S \ A).card ≤ (A ∪ B)ᶜ.card := card_le_card fun x hx ↦
      mem_compl.mpr (not_or.mpr ⟨(mem_sdiff.mp hx).2,
        disjoint_left.mp (hadm S hS).disjoint (mem_sdiff.mp hx).1⟩ ∘ mem_union.mp)
    rw [card_compl, card_union_of_disjoint hAB] at hle; simp only [coe_range, Set.mem_Iio]; omega
  have hinj : Set.InjOn (fun S : Finset V ↦ (S \ A).card) 𝒞 := by
    intro S hS T hT hcard; dsimp only at hcard; by_contra hne
    have sdiff_lt {X Y : Finset V} (hXA : A ⊆ X) (hYA : A ⊆ Y) (hXY : X ⊆ Y) (hne' : X ≠ Y) :
        (X \ A).card < (Y \ A).card :=
      card_lt_card ⟨sdiff_subset_sdiff hXY Subset.rfl, fun hsub ↦ hne' (Subset.antisymm hXY <| by
        rw [← sdiff_union_of_subset hYA, ← sdiff_union_of_subset hXA]
        exact union_subset_union_left hsub)⟩
    rcases hchain hS hT hne with hST | hTS
    · exact (sdiff_lt (hadm S hS).subset (hadm T hT).subset hST hne).ne hcard
    · exact (sdiff_lt (hadm T hT).subset (hadm S hS).subset hTS (Ne.symm hne)).ne' hcard
  calc 𝒞.ncard ≤ (range (Fintype.card V - A.card - B.card + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    _ = Fintype.card V - A.card - B.card + 1 := by rw [Set.ncard_coe_finset, card_range]

section FiniteLinearParam
variable [Finite V] [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
  [IsOrderedCancelAddMonoid K] [LinearOrder Λ]

/-- Over a linearly ordered parameter set `Λ`, smallest minimum `A`–`B` cuts form a chain. -/
theorem isChain_range_smallest {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    IsChain (· ⊆ ·) (Set.range fun l ↦ smallest (hf l) hAB) :=
  Monotone.isChain_range fun _ _ hle ↦
    smallest_subset_of_hasSubmodularDominance (hf _) (hf _) hAB (hdom hle)

/-- Over a linearly ordered parameter set `Λ`, largest minimum `A`–`B` cuts form a chain. -/
theorem isChain_range_largest {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    IsChain (· ⊆ ·) (Set.range fun l ↦ largest (hf l) hAB) :=
  Monotone.isChain_range fun _ _ hle ↦
    largest_subset_of_hasSubmodularDominance (hf _) (hf _) hAB (hdom hle)
end FiniteLinearParam

section LinearParam
variable [Fintype V] [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
  [IsOrderedCancelAddMonoid K] [LinearOrder Λ]

/-- **Nested chain cardinality bound for smallest minimum cuts.** -/
theorem ncard_range_smallest_le {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (Set.range fun l ↦ smallest (hf l) hAB).ncard ≤ Fintype.card V - A.card - B.card + 1 := by
  refine ncard_le_of_isChain_admissible hAB (isChain_range_smallest hf hAB hdom) ?_
  rintro S ⟨l, rfl⟩; exact (isLeast_smallest (hf l) hAB).1.admissible

/-- Coarse cardinality bound `≤ Fintype.card V + 1` for the chain of smallest minimum cuts. -/
theorem ncard_range_smallest_le_card_add_one {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (Set.range fun l ↦ smallest (hf l) hAB).ncard ≤ Fintype.card V + 1 :=
  (ncard_range_smallest_le hf hAB hdom).trans (by omega)

/-- **Nested chain cardinality bound for largest minimum cuts.** -/
theorem ncard_range_largest_le {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (Set.range fun l ↦ largest (hf l) hAB).ncard ≤ Fintype.card V - A.card - B.card + 1 := by
  refine ncard_le_of_isChain_admissible hAB (isChain_range_largest hf hAB hdom) ?_
  rintro S ⟨l, rfl⟩; exact (isGreatest_largest (hf l) hAB).1.admissible

/-- Coarse cardinality bound `≤ Fintype.card V + 1` for the chain of largest minimum cuts. -/
theorem ncard_range_largest_le_card_add_one {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (Set.range fun l ↦ largest (hf l) hAB).ncard ≤ Fintype.card V + 1 :=
  (ncard_range_largest_le hf hAB hdom).trans (by omega)

/-- Finite-parameter `Finset.image` cardinality bound for smallest minimum cuts. -/
theorem card_image_smallest_le [Fintype Λ] {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (univ.image fun l ↦ smallest (hf l) hAB).card ≤ Fintype.card V - A.card - B.card + 1 := by
  rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
  exact ncard_range_smallest_le hf hAB hdom

/-- Finite-parameter `Finset.image` cardinality bound for largest minimum cuts. -/
theorem card_image_largest_le [Fintype Λ] {A B : Finset V} {f : Λ → Finset V → K}
    (hf : ∀ l, IsSubmodular (f l)) (hAB : Disjoint A B)
    (hdom : ∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → HasSubmodularDominance A B (f l₁) (f l₂)) :
    (univ.image fun l ↦ largest (hf l) hAB).card ≤ Fintype.card V - A.card - B.card + 1 := by
  rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
  exact ncard_range_largest_le hf hAB hdom
end LinearParam
end ChainBounds

section AffineConcavity
/-- **Concavity of affine-parametric minimum-cut values.** For arbitrary set functions
`f₀, f₁ : Finset V → K` into a linearly ordered commutative ring `K` and disjoint terminal sets `A`
and `B` on a finite vertex type `V`, the minimum `A`–`B` cut value of `S ↦ f₀ S + l * f₁ S` is
concave in `l`. -/
theorem minimumValue_affine_concave {V : Type u} {K : Type w} [Finite V]
    [CommRing K] [LinearOrder K] [IsOrderedRing K] (f₀ f₁ : Finset V → K) {A B : Finset V}
    (hAB : Disjoint A B) (l₁ l₂ θ : K) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) * minimumValue (fun S ↦ f₀ S + l₁ * f₁ S) hAB +
        θ * minimumValue (fun S ↦ f₀ S + l₂ * f₁ S) hAB ≤
      minimumValue (fun S ↦ f₀ S + ((1 - θ) * l₁ + θ * l₂) * f₁ S) hAB := by
  set l := (1 - θ) * l₁ + θ * l₂; obtain ⟨S, hS⟩ := exists_minimum (fun T ↦ f₀ T + l * f₁ T) hAB
  calc (1 - θ) * minimumValue (fun T ↦ f₀ T + l₁ * f₁ T) hAB +
        θ * minimumValue (fun T ↦ f₀ T + l₂ * f₁ T) hAB
      ≤ (1 - θ) * (f₀ S + l₁ * f₁ S) + θ * (f₀ S + l₂ * f₁ S) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (minimumValue_le _ hAB hS.admissible) (sub_nonneg.mpr hθ₁))
          (mul_le_mul_of_nonneg_left (minimumValue_le _ hAB hS.admissible) hθ₀)
    _ = f₀ S + l * f₁ S := by ring
    _ = minimumValue (fun T ↦ f₀ T + l * f₁ T) hAB :=
        ((isMinimum_iff_value_eq (fun T ↦ f₀ T + l * f₁ T) hAB).mp hS).2
end AffineConcavity
end TerminalCut

/-! ### 2. Gallo–Grigoriadis–Tarjan Parametric Networks -/

section GGT
variable {V : Type u} {Q : V → V → Type v} {K : Type w} {Λ : Type z}

/-- A parameterized family of arrow capacities `cap : Λ → Assignment Q K` is a
**Gallo–Grigoriadis–Tarjan (GGT) parametric capacity family** for terminals `(s, t)` if every
capacity is nonnegative, source arrows `s → v` (`v ≠ t`) are nondecreasing in `l`, sink arrows
`u → t` (`u ≠ s`) are nonincreasing in `l`, and internal arrows (`u ≠ s`, `v ≠ t`) are constant. -/
def IsGGTParametricCapacity [Zero K] [LE K] [LE Λ] (cap : Λ → Assignment Q K) (s t : V) : Prop :=
  (∀ l, 0 ≤ cap l) ∧
  (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃v⦄, v ≠ t → ∀ e : Q s v, cap l₁ e ≤ cap l₂ e) ∧
  (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃u⦄, u ≠ s → ∀ e : Q u t, cap l₂ e ≤ cap l₁ e) ∧
  (∀ l₁ l₂ ⦃u v⦄, u ≠ s → v ≠ t → ∀ e : Q u v, cap l₁ e = cap l₂ e)

/-- Definitional unfolding of `TauCeti.IsGGTParametricCapacity`. -/
theorem isGGTParametricCapacity_def [Zero K] [LE K] [LE Λ] (cap : Λ → Assignment Q K) (s t : V) :
    IsGGTParametricCapacity cap s t = ((∀ l, 0 ≤ cap l) ∧
      (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃v⦄, v ≠ t → ∀ e : Q s v, cap l₁ e ≤ cap l₂ e) ∧
      (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃u⦄, u ≠ s → ∀ e : Q u t, cap l₂ e ≤ cap l₁ e) ∧
      (∀ l₁ l₂ ⦃u v⦄, u ≠ s → v ≠ t → ∀ e : Q u v, cap l₁ e = cap l₂ e)) := rfl

/-- Characterization of `TauCeti.IsGGTParametricCapacity` by its four monotonicity axioms. -/
@[simp, grind =] theorem isGGTParametricCapacity_iff [Zero K] [LE K] [LE Λ]
    {cap : Λ → Assignment Q K} {s t : V} : IsGGTParametricCapacity cap s t ↔
      (∀ l, 0 ≤ cap l) ∧
        (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃v⦄, v ≠ t → ∀ e : Q s v, cap l₁ e ≤ cap l₂ e) ∧
        (∀ ⦃l₁ l₂⦄, l₁ ≤ l₂ → ∀ ⦃u⦄, u ≠ s → ∀ e : Q u t, cap l₂ e ≤ cap l₁ e) ∧
        (∀ l₁ l₂ ⦃u v⦄, u ≠ s → v ≠ t → ∀ e : Q u v, cap l₁ e = cap l₂ e) := Iff.rfl

namespace IsGGTParametricCapacity
section SubmodularDominance
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- For every parameter `l`, the outgoing cut capacity of a GGT parametric network is submodular. -/
theorem isSubmodular_arrowSum [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] [LE Λ]
    {cap : Λ → Assignment Q K} {s t : V} (h : IsGGTParametricCapacity cap s t) (l : Λ) :
    IsSubmodular (fun S : Finset V ↦ arrowSum (cap l) S Sᶜ) :=
  isSubmodular_outgoingArrowSum (cap l) (h.1 l)

/-- **GGT submodular dominance.** Whenever `l₁ ≤ l₂`, the outgoing cut capacity at `l₂` lies in
submodular dominance over the outgoing cut capacity at `l₁` on admissible `{s}`–`{t}` cuts. -/
theorem hasSubmodularDominance [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] [LE Λ]
    {cap : Λ → Assignment Q K} {s t : V} (h : IsGGTParametricCapacity cap s t)
    {l₁ l₂ : Λ} (hl : l₁ ≤ l₂) : TerminalCut.HasSubmodularDominance {s} {t}
      (fun S ↦ arrowSum (cap l₁) S Sᶜ) (fun S ↦ arrowSum (cap l₂) S Sᶜ) := by
  rw [TerminalCut.hasSubmodularDominance_iff]; intro S T hS hT
  obtain ⟨hsS, htS⟩ := TerminalCut.isAdmissible_singleton.mp hS
  obtain ⟨hsT, htT⟩ := TerminalCut.isAdmissible_singleton.mp hT
  simp only [arrowSum_eq_sum_ite, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ sum_le_sum fun e _ ↦ ?_
  by_cases hus : u = s
  · subst hus
    by_cases hvt : v = t
    · subst hvt; simp [hsS, hsT, htS, htT, add_comm]
    · have hmono := h.2.1 hl hvt e
      by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp [hsS, hsT, hvS, hvT, hmono, add_comm]
  · by_cases hvt : v = t
    · subst hvt; have hanti := h.2.2.1 hl hus e
      by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;> simp [htS, htT, huS, huT, hanti, add_comm]
    · have hnn : 0 ≤ cap l₂ e := h.1 l₂ u v e; rw [h.2.2.2 l₁ l₂ hus hvt e]
      by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;>
        by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp_all

/-- **GGT monotonicity of smallest minimum `{s}`–`{t}` cuts.** -/
theorem smallest_subset [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [LE Λ]
    {cap : Λ → Assignment Q K} {s t : V} (h : IsGGTParametricCapacity cap s t) (hst : s ≠ t)
    {l₁ l₂ : Λ} (hl : l₁ ≤ l₂) :
    TerminalCut.smallest (h.isSubmodular_arrowSum l₁) (disjoint_singleton.mpr hst) ⊆
      TerminalCut.smallest (h.isSubmodular_arrowSum l₂) (disjoint_singleton.mpr hst) :=
  TerminalCut.smallest_subset_of_hasSubmodularDominance (h.isSubmodular_arrowSum l₁)
    (h.isSubmodular_arrowSum l₂) (disjoint_singleton.mpr hst) (h.hasSubmodularDominance hl)

/-- **GGT monotonicity of largest minimum `{s}`–`{t}` cuts.** -/
theorem largest_subset [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [LE Λ]
    {cap : Λ → Assignment Q K} {s t : V} (h : IsGGTParametricCapacity cap s t) (hst : s ≠ t)
    {l₁ l₂ : Λ} (hl : l₁ ≤ l₂) :
    TerminalCut.largest (h.isSubmodular_arrowSum l₁) (disjoint_singleton.mpr hst) ⊆
      TerminalCut.largest (h.isSubmodular_arrowSum l₂) (disjoint_singleton.mpr hst) :=
  TerminalCut.largest_subset_of_hasSubmodularDominance (h.isSubmodular_arrowSum l₁)
    (h.isSubmodular_arrowSum l₂) (disjoint_singleton.mpr hst) (h.hasSubmodularDominance hl)

/-- Over a linearly ordered parameter set `Λ`, smallest minimum `{s}`–`{t}` cuts form a chain. -/
theorem isChain_range_smallest [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    [LinearOrder Λ] {cap : Λ → Assignment Q K} {s t : V}
    (h : IsGGTParametricCapacity cap s t) (hst : s ≠ t) :
    IsChain (· ⊆ ·) (Set.range fun l ↦
      TerminalCut.smallest (h.isSubmodular_arrowSum l) (disjoint_singleton.mpr hst)) :=
  TerminalCut.isChain_range_smallest h.isSubmodular_arrowSum (disjoint_singleton.mpr hst)
    fun _ _ hl ↦ h.hasSubmodularDominance hl

/-- **GGT nested minimum-cut chain bound (`≤ |V| - 1`).** -/
theorem ncard_range_smallest_le [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    [LinearOrder Λ] {cap : Λ → Assignment Q K} {s t : V}
    (h : IsGGTParametricCapacity cap s t) (hst : s ≠ t) :
    (Set.range fun l ↦
      TerminalCut.smallest (h.isSubmodular_arrowSum l) (disjoint_singleton.mpr hst)).ncard ≤
      Fintype.card V - 1 := by
  have hle := TerminalCut.ncard_range_smallest_le h.isSubmodular_arrowSum
    (disjoint_singleton.mpr hst) (fun _ _ hl ↦ h.hasSubmodularDominance hl)
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨s, t, hst⟩
  simp only [card_singleton] at hle; omega

/-- Over a linearly ordered `Λ`, a GGT network with `s ≠ t` has `≤ |V| - 1` largest min-cuts. -/
theorem ncard_range_largest_le [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    [LinearOrder Λ] {cap : Λ → Assignment Q K} {s t : V}
    (h : IsGGTParametricCapacity cap s t) (hst : s ≠ t) :
    (Set.range fun l ↦
      TerminalCut.largest (h.isSubmodular_arrowSum l) (disjoint_singleton.mpr hst)).ncard ≤
      Fintype.card V - 1 := by
  have hle := TerminalCut.ncard_range_largest_le h.isSubmodular_arrowSum
    (disjoint_singleton.mpr hst) (fun _ _ hl ↦ h.hasSubmodularDominance hl)
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨s, t, hst⟩
  simp only [card_singleton] at hle; omega
end SubmodularDominance
end IsGGTParametricCapacity
end GGT

/-! ### 3. Picard's Maximum-Weight Closure Duality -/

section PicardClosure
variable {V : Type u} {Q : V → V → Type v} {K : Type w}

section ClosedSetDefs
/-- A vertex subset `U ⊆ V` is **`Q`-closed** if every arrow from `U` ends in `U`. -/
def IsClosedSet (Q : V → V → Type v) (U : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, Nonempty (Q u v) → u ∈ U → v ∈ U

/-- Definitional unfolding of `TauCeti.IsClosedSet`. -/
theorem isClosedSet_def (Q : V → V → Type v) (U : Finset V) :
    IsClosedSet Q U = (∀ ⦃u v : V⦄, Nonempty (Q u v) → u ∈ U → v ∈ U) := rfl

/-- Characterization of `TauCeti.IsClosedSet` by forward arrow closure. -/
@[simp, grind =] theorem isClosedSet_iff {U : Finset V} :
    IsClosedSet Q U ↔ ∀ ⦃u v : V⦄, Nonempty (Q u v) → u ∈ U → v ∈ U := Iff.rfl

/-- The empty vertex subset is `Q`-closed. -/
theorem isClosedSet_empty : IsClosedSet Q (∅ : Finset V) :=
  fun _ _ _ hu ↦ absurd hu (notMem_empty _)

/-- The full vertex subset `univ` is `Q`-closed. -/
theorem isClosedSet_univ [Fintype V] : IsClosedSet Q (univ : Finset V) := fun _ _ _ _ ↦ mem_univ _

/-- Binary unions of `Q`-closed subsets are `Q`-closed. -/
theorem IsClosedSet.union [DecidableEq V] {U₁ U₂ : Finset V}
    (h₁ : IsClosedSet Q U₁) (h₂ : IsClosedSet Q U₂) : IsClosedSet Q (U₁ ∪ U₂) :=
  fun _ _ he hu ↦ (mem_union.mp hu).elim (fun hu₁ ↦ mem_union_left _ (h₁ he hu₁))
    (fun hu₂ ↦ mem_union_right _ (h₂ he hu₂))

/-- Binary intersections of `Q`-closed subsets are `Q`-closed. -/
theorem IsClosedSet.inter [DecidableEq V] {U₁ U₂ : Finset V}
    (h₁ : IsClosedSet Q U₁) (h₂ : IsClosedSet Q U₂) : IsClosedSet Q (U₁ ∩ U₂) :=
  fun _ _ he hu ↦ mem_inter.mpr ⟨h₁ he (mem_inter.mp hu).1, h₂ he (mem_inter.mp hu).2⟩
end ClosedSetDefs

section WeightsAndCapacity
/-- The closure weight `∑ v ∈ U, w v` of a vertex subset `U ⊆ V`. -/
def closureWeight [AddCommMonoid K] (w : V → K) (U : Finset V) : K := ∑ v ∈ U, w v

/-- Evaluation of `TauCeti.closureWeight` as a `Finset.sum` over `U`. -/
@[simp, grind =] theorem closureWeight_apply [AddCommMonoid K] (w : V → K) (U : Finset V) :
    closureWeight w U = ∑ v ∈ U, w v := rfl

/-- The total positive vertex weight `W⁺(w) = ∑ v : V, max (w v) 0`. -/
def posWeightSum [Fintype V] [AddCommMonoid K] [Max K] (w : V → K) : K := ∑ v : V, max (w v) 0

/-- Evaluation of `TauCeti.posWeightSum` as a sum of positive parts `max (w v) 0`. -/
@[simp, grind =] theorem posWeightSum_eq_sum [Fintype V] [AddCommMonoid K] [Max K] (w : V → K) :
    posWeightSum w = ∑ v : V, max (w v) 0 := rfl

/-- Total positive weight is nonnegative. -/
theorem posWeightSum_nonneg [Fintype V] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (w : V → K) : 0 ≤ posWeightSum w := sum_nonneg fun _ _ ↦ le_max_right _ _

/-- For every subset `U ⊆ V`, `0 ≤ posWeightSum w - closureWeight w U`. -/
theorem posWeightSum_sub_closureWeight_nonneg [Fintype V] [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (w : V → K) (U : Finset V) : 0 ≤ posWeightSum w - closureWeight w U := by
  classical
  exact sub_nonneg.mpr ((sum_le_sum fun v _ ↦ le_max_left (w v) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ ↦ le_max_right _ _))

/-- On a finite vertex type, there exists a `Q`-closed subset attaining maximum closure weight. -/
theorem exists_max_closureWeight [Finite V] [AddCommMonoid K] [LinearOrder K]
    (Q : V → V → Type v) (w : V → K) :
    ∃ U, IsClosedSet Q U ∧ ∀ U', IsClosedSet Q U' → closureWeight w U' ≤ closureWeight w U := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨U, hU, hmax⟩ := Set.exists_max_image {U : Finset V | IsClosedSet Q U} (closureWeight w)
    (Set.toFinite _) ⟨∅, isClosedSet_empty⟩
  exact ⟨U, hU, fun U' hU' ↦ hmax U' hU'⟩

/-- The maximum closure weight `max_{U Q-closed} w(U)` on a finite vertex set. -/
noncomputable def maxClosureWeight [Finite V] [AddCommMonoid K] [LinearOrder K]
    (Q : V → V → Type v) (w : V → K) : K :=
  closureWeight w (Classical.choose (exists_max_closureWeight Q w))

/-- Definitional unfolding of `TauCeti.maxClosureWeight`. -/
theorem maxClosureWeight_def [Finite V] [AddCommMonoid K] [LinearOrder K]
    (Q : V → V → Type v) (w : V → K) :
    maxClosureWeight Q w = closureWeight w (Classical.choose (exists_max_closureWeight Q w)) := rfl

/-- Witness attaining `maxClosureWeight Q w` among `Q`-closed subsets. -/
theorem exists_isClosedSet_closureWeight_eq_maxClosureWeight [Finite V] [AddCommMonoid K]
    [LinearOrder K] (Q : V → V → Type v) (w : V → K) :
    ∃ U, IsClosedSet Q U ∧ closureWeight w U = maxClosureWeight Q w :=
  ⟨_, (Classical.choose_spec (exists_max_closureWeight Q w)).1, rfl⟩

/-- Every `Q`-closed subset has closure weight at most `maxClosureWeight Q w`. -/
theorem IsClosedSet.closureWeight_le_maxClosureWeight [Finite V] [AddCommMonoid K] [LinearOrder K]
    {U : Finset V} (hU : IsClosedSet Q U) (w : V → K) : closureWeight w U ≤ maxClosureWeight Q w :=
  (Classical.choose_spec (exists_max_closureWeight Q w)).2 U hU

/-- A `Q`-closed subset maximizes `closureWeight w` over `Q`-closed subsets iff its weight equals
`maxClosureWeight Q w`. -/
theorem IsClosedSet.forall_closureWeight_le_iff [Finite V] [AddCommMonoid K] [LinearOrder K]
    {U : Finset V} (hU : IsClosedSet Q U) {w : V → K} :
    (∀ U', IsClosedSet Q U' → closureWeight w U' ≤ closureWeight w U) ↔
      closureWeight w U = maxClosureWeight Q w :=
  ⟨fun h ↦ le_antisymm (hU.closureWeight_le_maxClosureWeight w)
      (h _ (Classical.choose_spec (exists_max_closureWeight Q w)).1),
    fun heq _ hU' ↦ heq ▸ hU'.closureWeight_le_maxClosureWeight w⟩

/-- **Picard's auxiliary capacity** on `AuxTerminalHom Q univ univ`: penalty `M` on original arrows,
`max (w v) 0` on source arrows `σ → v`, and `max (-w v) 0` on sink arrows `v → τ`. -/
def picardCapacity [Fintype V] [AddCommGroup K] [Max K]
    (Q : V → V → Type v) (w : V → K) (M : K) : Assignment (AuxTerminalHom Q univ univ) K :=
  auxTerminalCapacity (fun _ _ _ ↦ M) (fun v ↦ max (w v) 0) (fun v ↦ max (-w v) 0)

/-- Definitional unfolding of `TauCeti.picardCapacity`. -/
theorem picardCapacity_def [Fintype V] [AddCommGroup K] [Max K]
    (Q : V → V → Type v) (w : V → K) (M : K) : picardCapacity Q w M =
      auxTerminalCapacity (fun _ _ _ ↦ M) (fun v ↦ max (w v) 0) (fun v ↦ max (-w v) 0) := rfl

/-- Evaluation of `picardCapacity Q w M` on an original arrow `e : Q u v`. -/
@[simp, grind =] theorem picardCapacity_original [Fintype V] [AddCommGroup K] [Max K]
    (w : V → K) (M : K) {u v : V} (e : Q u v) :
    picardCapacity Q w M (AuxTerminalHom.original (A := univ) (B := univ) e) = M := by
  rw [picardCapacity_def, auxTerminalCapacity_original]

/-- Evaluation of `picardCapacity Q w M` on an auxiliary source arrow `σ → v`. -/
@[simp, grind =] theorem picardCapacity_source [Fintype V] [AddCommGroup K] [Max K]
    (w : V → K) (M : K) {v : V} (hv : v ∈ (univ : Finset V)) :
    picardCapacity Q w M (AuxTerminalHom.source (B := univ) hv) = max (w v) 0 := by
  rw [picardCapacity_def, auxTerminalCapacity_source]

/-- Evaluation of `picardCapacity Q w M` on an auxiliary sink arrow `v → τ`. -/
@[simp, grind =] theorem picardCapacity_sink [Fintype V] [AddCommGroup K] [Max K]
    (w : V → K) (M : K) {v : V} (hv : v ∈ (univ : Finset V)) :
    picardCapacity Q w M (AuxTerminalHom.sink (A := univ) hv) = max (-w v) 0 := by
  rw [picardCapacity_def, auxTerminalCapacity_sink]
end WeightsAndCapacity

section PicardLiftAdmissible
private lemma isAdmissible_insert_inr_false {V : Type u} [DecidableEq V] (U : Finset V) :
    TerminalCut.IsAdmissible {inr false} {inr true}
      (insert (inr false : V ⊕ Bool) (U.map (Function.Embedding.inl : V ↪ V ⊕ Bool))) := by
  rw [TerminalCut.isAdmissible_singleton]; simp
end PicardLiftAdmissible

section PicardDuality
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- A subset `U ⊆ V` is `Q`-closed iff the number of arrows crossing from `U` to `Uᶜ` is zero. -/
theorem isClosedSet_iff_sum_card_eq_zero {U : Finset V} :
    IsClosedSet Q U ↔ ∑ u ∈ U, ∑ v ∈ Uᶜ, Fintype.card (Q u v) = 0 := by
  simp only [isClosedSet_iff, sum_eq_zero_iff, mem_compl, Fintype.card_eq_zero_iff, isEmpty_iff]
  refine ⟨fun h u hu v hv e ↦ hv (h ⟨e⟩ hu), fun h u v ⟨e⟩ hu ↦ ?_⟩
  by_contra hv; exact h u hu v hv e

/-- **Exact cut-capacity formula for Picard's auxiliary network.** -/
theorem arrowSum_picardCapacity [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (w : V → K) (M : K) {S : Finset (V ⊕ Bool)}
    (hS : TerminalCut.IsAdmissible {inr false} {inr true} S) :
    arrowSum (picardCapacity Q w M) S Sᶜ = (posWeightSum w - closureWeight w S.toLeft) +
      (∑ u ∈ S.toLeft, ∑ v ∈ S.toLeftᶜ, Fintype.card (Q u v)) • M := by
  obtain ⟨hσ, hτ⟩ := TerminalCut.isAdmissible_singleton.mp hS
  rw [picardCapacity_def, arrowSum_auxTerminalCapacity _ _ _ hσ hτ]; set U := S.toLeft
  have huniv_sdiff : (univ : Finset V) \ U = Uᶜ := by ext v; simp
  have hmax : ∀ x : K, max (-x) 0 = max x 0 - x := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left (neg_nonneg.mpr hx), max_eq_right hx]; abel
    · rw [max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, sub_self]
  have hw_eq : ∑ a ∈ Uᶜ, max (w a) 0 + ∑ b ∈ U, max (-w b) 0 =
      posWeightSum w - closureWeight w U := by
    simp only [hmax, sum_sub_distrib, posWeightSum_eq_sum, closureWeight_apply]
    rw [← sum_add_sum_compl U (fun v ↦ max (w v) 0)]; abel
  have horig : arrowSum (Q := Q) (fun _ _ _ ↦ M) U Uᶜ =
      (∑ u ∈ U, ∑ v ∈ Uᶜ, Fintype.card (Q u v)) • M := by
    rw [arrowSum_def, sum_smul]; refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_smul]; exact sum_congr rfl fun v _ ↦ sum_const M
  rw [huniv_sdiff, univ_inter U, hw_eq, horig]

/-- On the lifted cut `insert (inr false) (U.map Embedding.inl)` of a `Q`-closed subset `U`,
Picard's auxiliary cut capacity equals `posWeightSum w - closureWeight w U`. -/
theorem IsClosedSet.arrowSum_picardCapacity_insert_inr_false
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {U : Finset V} (hU : IsClosedSet Q U) (w : V → K) (M : K) :
    arrowSum (picardCapacity Q w M)
        (insert (inr false : V ⊕ Bool) (U.map (Function.Embedding.inl : V ↪ V ⊕ Bool)))
        (insert (inr false : V ⊕ Bool) (U.map (Function.Embedding.inl : V ↪ V ⊕ Bool)))ᶜ =
      posWeightSum w - closureWeight w U := by
  have hleft : (insert (inr false : V ⊕ Bool)
      (U.map (Function.Embedding.inl : V ↪ V ⊕ Bool))).toLeft = U := by ext v; simp
  rw [arrowSum_picardCapacity w M (isAdmissible_insert_inr_false U), hleft,
    isClosedSet_iff_sum_card_eq_zero.mp hU, zero_smul, add_zero]

/-- **Picard optimality (part a, closure).** Whenever `posWeightSum w < M`, every minimum
`{σ}`–`{τ}` cut `S` of `picardCapacity Q w M` projects to a `Q`-closed subset `S.toLeft`. -/
theorem isClosedSet_toLeft_of_isMinimum_picardCapacity
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {w : V → K} {M : K}
    (hM : posWeightSum w < M) {S : Finset (V ⊕ Bool)}
    (hS : TerminalCut.IsMinimum (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ)
      {inr false} {inr true} S) : IsClosedSet Q S.toLeft := by
  rw [isClosedSet_iff_sum_card_eq_zero]; by_contra hne
  have hpos := Nat.one_le_iff_ne_zero.mpr hne
  have hcap_ge : M ≤ arrowSum (picardCapacity Q w M) S Sᶜ := by
    rw [arrowSum_picardCapacity w M hS.admissible]
    calc M = 0 + (1 : ℕ) • M := by rw [zero_add, one_smul]
      _ ≤ (posWeightSum w - closureWeight w S.toLeft) +
            (∑ u ∈ S.toLeft, ∑ v ∈ S.toLeftᶜ, Fintype.card (Q u v)) • M :=
        add_le_add (posWeightSum_sub_closureWeight_nonneg w S.toLeft)
          (nsmul_le_nsmul_left ((posWeightSum_nonneg w).trans hM.le) hpos)
  have hle_empty := hS.le (isAdmissible_insert_inr_false (∅ : Finset V))
  rw [isClosedSet_empty.arrowSum_picardCapacity_insert_inr_false w M,
    closureWeight_apply, sum_empty, sub_zero] at hle_empty
  exact (hM.trans_le hcap_ge).not_ge hle_empty

/-- **Picard optimality (part a, weight maximization).** Whenever `posWeightSum w < M`, every
minimum `{σ}`–`{τ}` cut `S` of `picardCapacity Q w M` maximizes `closureWeight w` on `S.toLeft`
over all `Q`-closed subsets of `V`. -/
theorem closureWeight_le_toLeft_of_isMinimum_picardCapacity
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {w : V → K} {M : K}
    (hM : posWeightSum w < M) {S : Finset (V ⊕ Bool)}
    (hS : TerminalCut.IsMinimum (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ)
      {inr false} {inr true} S) {U' : Finset V} (hU' : IsClosedSet Q U') :
    closureWeight w U' ≤ closureWeight w S.toLeft := by
  have hclosed := isClosedSet_toLeft_of_isMinimum_picardCapacity hM hS
  have hle := hS.le (isAdmissible_insert_inr_false U')
  rw [arrowSum_picardCapacity w M hS.admissible,
    isClosedSet_iff_sum_card_eq_zero.mp hclosed, zero_smul, add_zero,
    hU'.arrowSum_picardCapacity_insert_inr_false w M] at hle
  exact (sub_le_sub_iff_left (posWeightSum w)).mp hle

/-- **Picard optimality (part b, converse lifting).** Whenever `posWeightSum w < M`, every
maximum-weight `Q`-closed subset `U ⊆ V` lifts via `insert (inr false) (U.map Embedding.inl)` to a
minimum `{σ}`–`{τ}` cut of `picardCapacity Q w M`. -/
theorem isMinimum_picardCapacity_insert_inr_false
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {w : V → K} {M : K}
    (hM : posWeightSum w < M) {U : Finset V} (hU : IsClosedSet Q U)
    (hmax : ∀ U', IsClosedSet Q U' → closureWeight w U' ≤ closureWeight w U) :
    TerminalCut.IsMinimum (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ) {inr false} {inr true}
      (insert (inr false : V ⊕ Bool) (U.map (Function.Embedding.inl : V ↪ V ⊕ Bool))) := by
  refine TerminalCut.isMinimum_iff.mpr ⟨isAdmissible_insert_inr_false U, fun T hT ↦ ?_⟩
  rw [hU.arrowSum_picardCapacity_insert_inr_false w M, arrowSum_picardCapacity w M hT]
  by_cases hTclosed : IsClosedSet Q T.toLeft
  · rw [isClosedSet_iff_sum_card_eq_zero.mp hTclosed, zero_smul, add_zero]
    exact sub_le_sub_left (hmax T.toLeft hTclosed) (posWeightSum w)
  · have hpos := Nat.one_le_iff_ne_zero.mpr (mt isClosedSet_iff_sum_card_eq_zero.mpr hTclosed)
    have hwU : 0 ≤ closureWeight w U := by simpa using hmax ∅ isClosedSet_empty
    calc posWeightSum w - closureWeight w U ≤ M := (sub_le_self _ hwU).trans hM.le
      _ = 0 + (1 : ℕ) • M := by rw [zero_add, one_smul]
      _ ≤ (posWeightSum w - closureWeight w T.toLeft) +
            (∑ u ∈ T.toLeft, ∑ v ∈ T.toLeftᶜ, Fintype.card (Q u v)) • M :=
        add_le_add (posWeightSum_sub_closureWeight_nonneg w T.toLeft)
          (nsmul_le_nsmul_left ((posWeightSum_nonneg w).trans hM.le) hpos)

/-- Bidirectional characterization of minimum `{σ}`–`{τ}` cuts in Picard's auxiliary network when
`posWeightSum w < M`. -/
theorem isMinimum_picardCapacity_iff [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : V → K} {M : K} (hM : posWeightSum w < M) {S : Finset (V ⊕ Bool)} :
    TerminalCut.IsMinimum (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ) {inr false} {inr true} S ↔
      TerminalCut.IsAdmissible {inr false} {inr true} S ∧
        IsClosedSet Q S.toLeft ∧ closureWeight w S.toLeft = maxClosureWeight Q w := by
  refine ⟨fun hS ↦ ?_, fun ⟨hS_adm, hclosed, heq⟩ ↦ ?_⟩
  · have hcl := isClosedSet_toLeft_of_isMinimum_picardCapacity hM hS
    exact ⟨hS.admissible, hcl, hcl.forall_closureWeight_le_iff.mp
      fun _ hU' ↦ closureWeight_le_toLeft_of_isMinimum_picardCapacity hM hS hU'⟩
  · obtain ⟨hσ, hτ⟩ := TerminalCut.isAdmissible_singleton.mp hS_adm
    have hS_eq : insert (inr false : V ⊕ Bool)
        (S.toLeft.map (Function.Embedding.inl : V ↪ V ⊕ Bool)) = S := by
      ext (v | (_ | _)) <;> simp [hσ, hτ]
    exact hS_eq ▸ isMinimum_picardCapacity_insert_inr_false hM hclosed
      (hclosed.forall_closureWeight_le_iff.mpr heq)

/-- **Picard strong duality formula (part c).** Whenever `posWeightSum w < M`,
`maxClosureWeight Q w = posWeightSum w - minimumValue ...`. -/
theorem maxClosureWeight_eq_posWeightSum_sub_minimumValue
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {w : V → K} {M : K}
    (hM : posWeightSum w < M) : maxClosureWeight Q w = posWeightSum w -
      TerminalCut.minimumValue (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ)
        (disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true)) := by
  obtain ⟨U, hU, hU_eq⟩ := exists_isClosedSet_closureWeight_eq_maxClosureWeight Q w
  have hmin := isMinimum_picardCapacity_insert_inr_false hM hU
    (hU.forall_closureWeight_le_iff.mpr hU_eq)
  have hval := ((TerminalCut.isMinimum_iff_value_eq
    (fun T ↦ arrowSum (picardCapacity Q w M) T Tᶜ)
    (disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).mp hmin).2
  rw [← hval, hU.arrowSum_picardCapacity_insert_inr_false w M, ← hU_eq]; abel
end PicardDuality
end PicardClosure

/-! ### 4. Domain-Authentic `Fin 3` Witnesses -/

section Witnesses
/-- Two-arc path arrow family `0 → 1 → 2` on `Fin 3`. -/
def Fin3PathHom : Fin 3 → Fin 3 → Type | 0, 1 | 1, 2 => Unit | _, _ => Empty

/-- Scoped finite-arrow instance for the witness arrow family `Fin3PathHom`. -/
scoped instance instFintypeFin3PathHom : ∀ u v, Fintype (Fin3PathHom u v)
  | 0, 1 | 1, 2 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => inferInstanceAs (Fintype Empty)

/-- GGT parametric capacity family on `Fin3PathHom` (`s = 0`, `t = 2`): `0 → 1` has capacity `1`
(`l ≤ 0`) or `3` (`0 < l`), and `1 → 2` has constant capacity `2`. -/
def ggtWitnessCap (l : ℤ) : Assignment Fin3PathHom ℤ
  | 0, 1, () => if l ≤ 0 then 1 else 3
  | 1, 2, () => 2
  | 0, 0, e | 0, 2, e | 1, 0, e | 1, 1, e | 2, 0, e | 2, 1, e | 2, 2, e => e.elim

/-- Evaluation of `ggtWitnessCap l` on arrow `0 → 1`. -/
@[simp, grind =] theorem ggtWitnessCap_zero_one (l : ℤ) :
    ggtWitnessCap l (x := 0) (y := 1) () = if l ≤ 0 then 1 else 3 := rfl

/-- Evaluation of `ggtWitnessCap l` on arrow `1 → 2`. -/
@[simp, grind =] theorem ggtWitnessCap_one_two (l : ℤ) :
    ggtWitnessCap l (x := 1) (y := 2) () = 2 := rfl

/-- `ggtWitnessCap` satisfies all four GGT parametric capacity axioms for `(0, 2)` on `Fin 3`. -/
theorem isGGTParametricCapacity_ggtWitnessCap :
    IsGGTParametricCapacity ggtWitnessCap (0 : Fin 3) 2 := by
  refine isGGTParametricCapacity_iff.mpr ⟨fun l u v e ↦ ?_, fun l₁ l₂ hl v hvt e ↦ ?_,
    fun l₁ l₂ hl u hus e ↦ ?_, fun l₁ l₂ u v hus hvt e ↦ ?_⟩
  · change 0 ≤ ggtWitnessCap l e; match u, v, e with
    | 0, 1, () => simp only [ggtWitnessCap_zero_one]; split_ifs <;> norm_num
    | 1, 2, () => simp only [ggtWitnessCap_one_two]; norm_num
  · fin_cases v <;> first | exact e.elim |
      (cases e; simp only [ggtWitnessCap_zero_one]; split_ifs <;> omega)
  · fin_cases u <;> first | exact e.elim | (cases e; simp)
  · fin_cases u <;> fin_cases v
    all_goals first | exact e.elim | exact (hus rfl).elim | exact (hvt rfl).elim

private lemma arrowSum_fin3PathHom_zero (cap : Assignment Fin3PathHom ℤ) :
    arrowSum cap {0} ({0} : Finset (Fin 3))ᶜ = cap (x := 0) (y := 1) () := by
  have h01 : ∑ e : Fin3PathHom 0 1, cap e = cap (x := 0) (y := 1) () := add_zero _
  have h02 : ∑ e : Fin3PathHom 0 2, cap e = 0 := rfl
  simp [arrowSum_eq_sum_ite, Fin.sum_univ_three, h01, h02]

private lemma arrowSum_fin3PathHom_zero_one (cap : Assignment Fin3PathHom ℤ) :
    arrowSum cap {0, 1} ({0, 1} : Finset (Fin 3))ᶜ = cap (x := 1) (y := 2) () := by
  have h02 : ∑ e : Fin3PathHom 0 2, cap e = 0 := rfl
  have h12 : ∑ e : Fin3PathHom 1 2, cap e = cap (x := 1) (y := 2) () := add_zero _
  simp [arrowSum_eq_sum_ite, Fin.sum_univ_three, h02, h12]

private lemma adm_fin3_eq {T : Finset (Fin 3)} (h0 : (0 : Fin 3) ∈ T) (h2 : (2 : Fin 3) ∉ T) :
    T = {0} ∨ T = {0, 1} :=
  if h1 : (1 : Fin 3) ∈ T then Or.inr (by ext v; fin_cases v <;> simp_all)
  else Or.inl (by ext v; fin_cases v <;> simp_all)

private lemma smallest_fin3_eq_zero {cap : Assignment Fin3PathHom ℤ}
    (hsub : IsSubmodular (fun S : Finset (Fin 3) ↦ arrowSum cap S Sᶜ))
    (hle : cap (x := 0) (y := 1) () ≤ cap (x := 1) (y := 2) ()) :
    TerminalCut.smallest hsub (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2)) = {0} := by
  refine (TerminalCut.smallest_eq_iff _ _).mpr ⟨?_, fun S hS ↦ hS.admissible.subset⟩
  rw [Set.mem_ofPred_eq, TerminalCut.isMinimum_singleton_iff]
  refine ⟨by decide, by decide, fun T h0 h2 ↦ ?_⟩
  rcases adm_fin3_eq h0 h2 with rfl | rfl
  · rfl
  · rw [arrowSum_fin3PathHom_zero, arrowSum_fin3PathHom_zero_one]; exact hle

private lemma smallest_fin3_eq_zero_one {cap : Assignment Fin3PathHom ℤ}
    (hsub : IsSubmodular (fun S : Finset (Fin 3) ↦ arrowSum cap S Sᶜ))
    (hlt : cap (x := 1) (y := 2) () < cap (x := 0) (y := 1) ()) :
    TerminalCut.smallest hsub (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2)) = {0, 1} := by
  refine (TerminalCut.smallest_eq_iff _ _).mpr ⟨?_, fun S hS ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, TerminalCut.isMinimum_singleton_iff]
    refine ⟨by decide, by decide, fun T h0 h2 ↦ ?_⟩
    rcases adm_fin3_eq h0 h2 with rfl | rfl
    · rw [arrowSum_fin3PathHom_zero_one, arrowSum_fin3PathHom_zero]; exact hlt.le
    · rfl
  · obtain ⟨h0, h2, hle⟩ := TerminalCut.isMinimum_singleton_iff.mp hS
    rcases adm_fin3_eq h0 h2 with rfl | rfl
    · have hbad := hle {0, 1} (by decide) (by decide)
      rw [arrowSum_fin3PathHom_zero, arrowSum_fin3PathHom_zero_one] at hbad
      exact absurd hbad hlt.not_ge
    · exact Subset.rfl

/-- Strict growth witness `smallest (l = 0) ⊂ smallest (l = 1)` on `Fin 3`. -/
theorem ggtWitness_smallest_ssubset :
    TerminalCut.smallest (isGGTParametricCapacity_ggtWitnessCap.isSubmodular_arrowSum 0)
        (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2)) ⊂
      TerminalCut.smallest (isGGTParametricCapacity_ggtWitnessCap.isSubmodular_arrowSum 1)
        (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2)) := by
  rw [smallest_fin3_eq_zero _ (by simp), smallest_fin3_eq_zero_one _ (by simp)]; decide

/-- Non-vacuity witness on `Fin 3` separating `TerminalCut.HasSubmodularDominance` from
`¬ TerminalCut.HasSubmodularDominance` between two submodular cut functions. -/
theorem exists_nontrivial_hasSubmodularDominance_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (_ : DecidableEq V)
      (A B : Finset V) (f g : Finset V → ℤ),
      Disjoint A B ∧ IsSubmodular f ∧ IsSubmodular g ∧
      TerminalCut.HasSubmodularDominance A B f g ∧
      ¬ TerminalCut.HasSubmodularDominance A B g f := by
  let f : Finset (Fin 3) → ℤ := fun S ↦ arrowSum (ggtWitnessCap 0) S Sᶜ
  let g : Finset (Fin 3) → ℤ := fun S ↦ arrowSum (ggtWitnessCap 1) S Sᶜ
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, {0}, {2}, f, g, by decide,
    isGGTParametricCapacity_ggtWitnessCap.isSubmodular_arrowSum 0,
    isGGTParametricCapacity_ggtWitnessCap.isSubmodular_arrowSum 1,
    isGGTParametricCapacity_ggtWitnessCap.hasSubmodularDominance (by decide : (0 : ℤ) ≤ 1), ?_⟩
  intro hdom
  have hbad := hdom (S := {0, 1}) (T := {0})
    (TerminalCut.isAdmissible_singleton.mpr ⟨by decide, by decide⟩)
    (TerminalCut.isAdmissible_singleton.mpr ⟨by decide, by decide⟩)
  have hun : ({0, 1} : Finset (Fin 3)) ∪ {0} = {0, 1} := by decide
  have hin : ({0, 1} : Finset (Fin 3)) ∩ {0} = {0} := by decide
  rw [hun, hin] at hbad
  dsimp only [f, g] at hbad
  simp_rw [arrowSum_fin3PathHom_zero_one, arrowSum_fin3PathHom_zero] at hbad
  simp at hbad

/-- Non-vacuity witness on `Fin 3` separating `TerminalCut.HasStrictSubmodularDominance` from
`¬ TerminalCut.HasStrictSubmodularDominance` among submodular cut functions in weak dominance. -/
theorem exists_nontrivial_hasStrictSubmodularDominance_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (_ : DecidableEq V)
      (A B : Finset V) (f g : Finset V → ℤ),
      Disjoint A B ∧ TerminalCut.HasSubmodularDominance A B f f ∧
      TerminalCut.HasStrictSubmodularDominance A B f g ∧
      ¬ TerminalCut.HasStrictSubmodularDominance A B f f := by
  let f : Finset (Fin 3) → ℤ := fun S ↦ arrowSum (ggtWitnessCap 0) S Sᶜ
  let g : Finset (Fin 3) → ℤ := fun S ↦ arrowSum (ggtWitnessCap 1) S Sᶜ
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, {0}, {2}, f, g, by decide,
    (isGGTParametricCapacity_ggtWitnessCap.isSubmodular_arrowSum 0).hasSubmodularDominance _ _,
    ?_, ?_⟩
  · intro S T hS hT hnotSub
    obtain ⟨hS0, hS2⟩ := TerminalCut.isAdmissible_singleton.mp hS
    obtain ⟨hT0, hT2⟩ := TerminalCut.isAdmissible_singleton.mp hT
    rcases adm_fin3_eq hS0 hS2 with rfl | rfl <;> rcases adm_fin3_eq hT0 hT2 with rfl | rfl
    · exact (hnotSub Subset.rfl).elim
    · exact (hnotSub (by decide)).elim
    · have hun : ({0, 1} : Finset (Fin 3)) ∪ {0} = {0, 1} := by decide
      have hin : ({0, 1} : Finset (Fin 3)) ∩ {0} = {0} := by decide
      rw [hun, hin]; dsimp only [f, g]
      simp_rw [arrowSum_fin3PathHom_zero_one, arrowSum_fin3PathHom_zero]; simp
    · exact (hnotSub Subset.rfl).elim
  · intro hstrict
    have hbad := hstrict (S := {0, 1}) (T := {0})
      (TerminalCut.isAdmissible_singleton.mpr ⟨by decide, by decide⟩)
      (TerminalCut.isAdmissible_singleton.mpr ⟨by decide, by decide⟩) (by decide)
    have hun : ({0, 1} : Finset (Fin 3)) ∪ {0} = {0, 1} := by decide
    have hin : ({0, 1} : Finset (Fin 3)) ∩ {0} = {0} := by decide
    rw [hun, hin] at hbad; exact lt_irrefl _ hbad

/-- Non-GGT parametric capacity family on `Fin3PathHom` where the sink capacity `1 → 2` increases
from `1` (`l ≤ 0`) to `3` (`0 < l`), while `0 → 1` has constant capacity `2`. -/
def nonGGTWitnessCap (l : ℤ) : Assignment Fin3PathHom ℤ
  | 0, 1, () => 2
  | 1, 2, () => if l ≤ 0 then 1 else 3
  | 0, 0, e | 0, 2, e | 1, 0, e | 1, 1, e | 2, 0, e | 2, 1, e | 2, 2, e => e.elim

/-- Evaluation of `nonGGTWitnessCap l` on arrow `0 → 1`. -/
@[simp, grind =] theorem nonGGTWitnessCap_zero_one (l : ℤ) :
    nonGGTWitnessCap l (x := 0) (y := 1) () = 2 := rfl

/-- Evaluation of `nonGGTWitnessCap l` on arrow `1 → 2`. -/
@[simp, grind =] theorem nonGGTWitnessCap_one_two (l : ℤ) :
    nonGGTWitnessCap l (x := 1) (y := 2) () = if l ≤ 0 then 1 else 3 := rfl

/-- Each `nonGGTWitnessCap l` is nonnegative. -/
theorem nonGGTWitnessCap_nonneg (l : ℤ) : 0 ≤ nonGGTWitnessCap l := fun u v e ↦ by
  change 0 ≤ nonGGTWitnessCap l e; match u, v, e with
  | 0, 1, () => simp only [nonGGTWitnessCap_zero_one]; norm_num
  | 1, 2, () => simp only [nonGGTWitnessCap_one_two]; split_ifs <;> norm_num

/-- `nonGGTWitnessCap` violates the GGT sink-antitonicity condition on `1 → 2`. -/
theorem not_isGGTParametricCapacity_nonGGTWitnessCap :
    ¬ IsGGTParametricCapacity nonGGTWitnessCap (0 : Fin 3) 2 := fun h ↦ by
  have hanti := h.2.2.1 (l₁ := 0) (l₂ := 1) (by decide) (by decide : (1 : Fin 3) ≠ 0) ()
  simp at hanti

/-- When the sink capacity `1 → 2` increases from `1` (`l = 0`) to `3` (`l = 1`), `smallest`
shrinks from `{0, 1}` to `{0}`, violating inclusion monotonicity. -/
theorem nonGGTWitness_smallest_not_subset :
    ¬ (TerminalCut.smallest
        (isSubmodular_outgoingArrowSum (nonGGTWitnessCap 0) (nonGGTWitnessCap_nonneg 0))
        (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2)) ⊆
      TerminalCut.smallest
        (isSubmodular_outgoingArrowSum (nonGGTWitnessCap 1) (nonGGTWitnessCap_nonneg 1))
        (disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 2))) := by
  rw [smallest_fin3_eq_zero_one _ (by simp), smallest_fin3_eq_zero _ (by simp)]; decide

/-- Precedence arrow family on `Fin 3` with dependencies `0 → 1` and `2 → 1`. -/
def PicardWitnessHom : Fin 3 → Fin 3 → Type | 0, 1 | 2, 1 => Unit | _, _ => Empty

/-- Scoped finite-arrow instance for the witness arrow family `PicardWitnessHom`. -/
scoped instance instFintypePicardWitnessHom : ∀ u v, Fintype (PicardWitnessHom u v)
  | 0, 1 | 2, 1 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => inferInstanceAs (Fintype Empty)

/-- Vertex weights `w` on `Fin 3` (`w 0 = 4`, `w 1 = -3`, `w 2 = 2`, `W⁺(w) = 6`). -/
def picardWitnessWeight : Fin 3 → ℤ | 0 => 4 | 1 => -3 | 2 => 2

/-- Piecewise formula for `TauCeti.picardWitnessWeight`. -/
theorem picardWitnessWeight_def (v : Fin 3) :
    picardWitnessWeight v = if v = 0 then 4 else if v = 1 then -3 else 2 := by
  fin_cases v <;> rfl

/-- Evaluation of `picardWitnessWeight` at vertex `0`. -/
@[simp, grind =] theorem picardWitnessWeight_zero : picardWitnessWeight 0 = 4 := rfl

/-- Evaluation of `picardWitnessWeight` at vertex `1`. -/
@[simp, grind =] theorem picardWitnessWeight_one : picardWitnessWeight 1 = -3 := rfl

/-- Evaluation of `picardWitnessWeight` at vertex `2`. -/
@[simp, grind =] theorem picardWitnessWeight_two : picardWitnessWeight 2 = 2 := rfl

/-- `{0, 1}` is `PicardWitnessHom`-closed, whereas `{0}` is not (`0 → 1`). -/
theorem isClosedSet_picardWitness_zero_one_and_not_singleton_zero :
    IsClosedSet PicardWitnessHom ({0, 1} : Finset (Fin 3)) ∧
      ¬ IsClosedSet PicardWitnessHom ({0} : Finset (Fin 3)) := by
  refine ⟨fun u v ⟨e⟩ _ ↦ ?_, fun h ↦ absurd (h (u := 0) (v := 1) ⟨()⟩ (by decide)) (by decide)⟩
  fin_cases u <;> fin_cases v <;> first | exact e.elim | decide

/-- The maximum closure weight of `(PicardWitnessHom, picardWitnessWeight)` on `Fin 3` is `3`. -/
theorem maxClosureWeight_picardWitness :
    maxClosureWeight PicardWitnessHom picardWitnessWeight = 3 := by
  have huniv_wt : closureWeight picardWitnessWeight univ = 3 := by
    simp [closureWeight_apply, Fin.sum_univ_three]
  refine (huniv_wt ▸ (isClosedSet_univ.forall_closureWeight_le_iff
    (Q := PicardWitnessHom) (w := picardWitnessWeight)).mp ?_).symm
  rw [huniv_wt]; intro U hU
  have hcheck : ∀ S ∈ (univ : Finset (Finset (Fin 3))),
      (∀ u ∈ S, ∀ v, v ∉ S → Fintype.card (PicardWitnessHom u v) = 0) →
      closureWeight picardWitnessWeight S ≤ 3 := by decide
  exact hcheck U (mem_univ U) fun u hu v hv ↦ Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hv (hU ⟨e⟩ hu)⟩

/-- Concrete verification of Picard's duality formula on `(PicardWitnessHom, picardWitnessWeight)`
at penalty `M = 7 > 6 = W⁺(w)`: the minimum `{σ}`–`{τ}` cut value is `6 - 3 = 3`. -/
theorem picardWitness_duality_eq :
    TerminalCut.minimumValue
        (fun T ↦ arrowSum (picardCapacity PicardWitnessHom picardWitnessWeight 7) T Tᶜ)
        (disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true)) = 3 := by
  have hpos : posWeightSum picardWitnessWeight = 6 := by
    simp [posWeightSum_eq_sum, Fin.sum_univ_three]
  have hM : posWeightSum picardWitnessWeight < 7 := by rw [hpos]; norm_num
  have hdual := maxClosureWeight_eq_posWeightSum_sub_minimumValue (Q := PicardWitnessHom) hM
  rw [maxClosureWeight_picardWitness, hpos] at hdual; omega
end Witnesses
end TauCeti
