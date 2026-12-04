module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.GraphMinor.GridMinorFdn.WellLinkedBrambleDuality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Well-Linked Cluster Partitioning and Path-of-Sets Crossbar Routing

This module develops foundational results for scaled vertex well-linkedness in induced subgraphs,
recursive sparse-cut cluster partitioning via logarithmic potential analysis, and disjoint-path
crossbar routing across path-of-sets systems.

## Main Definitions

* `IsVertexSeparatorIn G C A B S`: vertex separation between `A` and `B` by `S` inside `G.induce C`.
* `IsCWellLinked G C T c`: `(1/c)`-well-linkedness of terminal set `T` inside `G.induce C` with
  `1 ≤ c`.
* `pathOfSetsVerts clusters bridgeVerts`: total vertex set occupied by clusters and bridges.
* `IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c`: canonical predicate on raw
  `Fin L → Set V` cluster/interface families and `Fin (L - 1) → Set V` bridge families.

## Main Results

* `IsCWellLinked.hasVertexLinkage_induce`: Menger linkage of size `min |A| |B| / c` inside a
  `(1/c)`-well-linked cluster.
* `exists_wellLinked_cluster_partition`, `exists_wellLinked_cluster_partition_half_surviving`,
  `exists_wellLinked_cluster_partition_of_treewidth`: recursive sparse-cut decomposition into
  pairwise disjoint `(1/c)`-well-linked clusters with logarithmic separator cost.
* `IsPathOfSetsSystem.min_le_mul_separator_ends`, `IsPathOfSetsSystem.hasVertexLinkage_ends`,
  `IsPathOfSetsSystem.isCWellLinked_end_interfaces`,
  `IsPathOfSetsSystem.hasVertexLinkage_between_clusters`: end-to-end and sub-interval crossbar
  routing across a path-of-sets system.
-/

public section

namespace PaperLib.Combinatorics.GraphMinor.GridMinorFdn.PathOfSetsCrossbar

open _root_.SimpleGraph
open PaperLib.Combinatorics.GraphMinor.GridMinorFdn.WellLinkedBrambleDuality

variable {V : Type*}

/-! ### Section 1: Induced-Subgraph Separators and Scaled Well-Linkedness -/

/-- A vertex subset `S` separates `A` from `B` inside the induced subgraph `G.induce C` if the
preimage of `S` in `C` is a vertex separator between the preimages of `A` and `B` in
`G.induce C`. -/
@[expose] def IsVertexSeparatorIn (G : SimpleGraph V) (C A B S : Set V) : Prop :=
  IsVertexSeparator (G.induce C) ((Subtype.val : C → V) ⁻¹' A)
    ((Subtype.val : C → V) ⁻¹' B) ((Subtype.val : C → V) ⁻¹' S)

/-- A terminal subset `T` is `(1/c)`-well-linked in the induced subgraph `G.induce C` if `1 ≤ c`
and every vertex separator `S ⊆ C` between subsets `A, B ⊆ T` in `G.induce C` satisfies
`min A.ncard B.ncard ≤ c * S.ncard`. -/
@[expose] def IsCWellLinked (G : SimpleGraph V) (C T : Set V) (c : ℕ) : Prop :=
  1 ≤ c ∧ ∀ A B S : Set V, A ⊆ T → B ⊆ T → S ⊆ C →
    IsVertexSeparatorIn G C A B S → min A.ncard B.ncard ≤ c * S.ncard

private lemma isVertexSeparator_symm {G : SimpleGraph V} {A B S : Set V}
    (h : IsVertexSeparator G A B S) : IsVertexSeparator G B A S := by
  intro u v hu hv w
  obtain ⟨x, hx, hxS⟩ := h hv hu w.reverse
  exact ⟨x, by simpa using hx, hxS⟩

private lemma hasVertexLinkage_symm [Finite V] {G : SimpleGraph V} {A B : Set V} {k : ℕ}
    (h : HasVertexLinkage G A B k) : HasVertexLinkage G B A k := by
  rw [hasVertexLinkage_iff_forall_isVertexSeparator] at h ⊢
  exact fun S hS => h S (isVertexSeparator_symm hS)

private lemma hasVertexLinkage_induce_congr {G : SimpleGraph V}
    {C₁ C₂ A₁ A₂ B₁ B₂ : Set V} {k : ℕ}
    (hC : C₁ = C₂) (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h : HasVertexLinkage (G.induce C₁)
      ((Subtype.val : C₁ → V) ⁻¹' A₁) ((Subtype.val : C₁ → V) ⁻¹' B₁) k) :
    HasVertexLinkage (G.induce C₂)
      ((Subtype.val : C₂ → V) ⁻¹' A₂) ((Subtype.val : C₂ → V) ⁻¹' B₂) k := by
  subst hC; subst hA; subst hB; exact h

/-- Every set vacuously separates the empty set from `B` inside `G.induce C`. -/
@[simp] lemma isVertexSeparatorIn_empty_left {G : SimpleGraph V} (C B S : Set V) :
    IsVertexSeparatorIn G C ∅ B S :=
  fun _ _ ha => False.elim ha

/-- Every set vacuously separates `A` from the empty set inside `G.induce C`. -/
@[simp] lemma isVertexSeparatorIn_empty_right {G : SimpleGraph V} (C A S : Set V) :
    IsVertexSeparatorIn G C A ∅ S :=
  fun _ _ _ hb => False.elim hb

/-- Induced-subgraph separation is monotone with respect to shrinking the ambient set `C`. -/
lemma isVertexSeparatorIn_subset {G : SimpleGraph V} {C₁ C₂ A B S : Set V}
    (hC : C₁ ⊆ C₂) (hsep : IsVertexSeparatorIn G C₂ A B S) :
    IsVertexSeparatorIn G C₁ A B S := by
  intro a b ha hb p
  let f : G.induce C₁ →g G.induce C₂ := ⟨fun x => ⟨x.1, hC x.2⟩, fun h => h⟩
  obtain ⟨v, hv, hvS⟩ := @hsep (f a) (f b) ha hb (p.map f)
  rw [Walk.support_map, List.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩
  exact ⟨u, hu, hvS⟩

/-- Separation inside `G.induce Set.univ` is equivalent to separation in `G`. -/
@[simp] lemma isVertexSeparatorIn_univ_iff {G : SimpleGraph V} {A B S : Set V} :
    IsVertexSeparatorIn G Set.univ A B S ↔ IsVertexSeparator G A B S := by
  constructor
  · intro h a b ha hb p
    let g : G →g G.induce Set.univ := ⟨fun v => ⟨v, trivial⟩, fun hadj => hadj⟩
    obtain ⟨v, hv, hvS⟩ := h ha hb (p.map g)
    rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩
    exact ⟨w, hw, hvS⟩
  · intro h a b ha hb p
    let f : G.induce Set.univ →g G := ⟨Subtype.val, fun hadj => hadj⟩
    obtain ⟨v, hv, hvS⟩ := h ha hb (p.map f)
    rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩
    exact ⟨w, hw, hvS⟩

/-- `1`-well-linkedness in `G.induce Set.univ` is equivalent to `IsWellLinked G X`. -/
@[simp] theorem isCWellLinked_univ_one_iff [Finite V] {G : SimpleGraph V} {X : Set V} :
    IsCWellLinked G Set.univ X 1 ↔ IsWellLinked G X := by
  rw [isWellLinked_iff_forall_isVertexSeparator]
  simp [IsCWellLinked]

/-- The empty terminal set is `(1/c)`-well-linked in any induced subgraph for `1 ≤ c`. -/
lemma isCWellLinked_empty (G : SimpleGraph V) (C : Set V) {c : ℕ} (hc : 1 ≤ c) :
    IsCWellLinked G C ∅ c := by
  refine ⟨hc, fun A _ S hA _ _ _ => ?_⟩
  rw [Set.subset_empty_iff.mp hA]
  simp

/-- The scaling factor of a `(1/c)`-well-linked set satisfies `1 ≤ c`. -/
lemma IsCWellLinked.one_le {G : SimpleGraph V} {C T : Set V} {c : ℕ}
    (h : IsCWellLinked G C T c) : 1 ≤ c :=
  h.1

/-- Scaled well-linkedness is downward closed in the terminal set. -/
lemma IsCWellLinked.mono_terminals {G : SimpleGraph V} {C T T' : Set V} {c : ℕ}
    (h : IsCWellLinked G C T c) (hT : T' ⊆ T) : IsCWellLinked G C T' c :=
  ⟨h.1, fun A B S hA hB hS hsep => h.2 A B S (hA.trans hT) (hB.trans hT) hS hsep⟩

/-- Scaled well-linkedness is upward closed in the factor `c`. -/
lemma IsCWellLinked.mono_factor {G : SimpleGraph V} {C T : Set V} {c c' : ℕ}
    (h : IsCWellLinked G C T c) (hc : c ≤ c') : IsCWellLinked G C T c' :=
  ⟨h.1.trans hc, fun A B S hA hB hS hsep =>
    (h.2 A B S hA hB hS hsep).trans (Nat.mul_le_mul_right _ hc)⟩

/-- A `(1/c)`-well-linked terminal set `T` inside `C` admits a vertex linkage of size
`min A.ncard B.ncard / c` in `G.induce C` between any subsets `A, B ⊆ T`. -/
theorem IsCWellLinked.hasVertexLinkage_induce [Finite V] {G : SimpleGraph V} {C T A B : Set V}
    {c : ℕ} (hW : IsCWellLinked G C T c) (hA : A ⊆ T) (hB : B ⊆ T) :
    HasVertexLinkage (G.induce C)
      ((Subtype.val : C → V) ⁻¹' A) ((Subtype.val : C → V) ⁻¹' B)
      (min A.ncard B.ncard / c) := by
  rw [hasVertexLinkage_iff_forall_isVertexSeparator]
  intro S' hS'
  have hsep : IsVertexSeparatorIn G C A B (Subtype.val '' S') := by
    simpa [IsVertexSeparatorIn, Set.preimage_image_eq _ Subtype.val_injective] using hS'
  have hle := hW.2 A B (Subtype.val '' S') hA hB (Subtype.coe_image_subset C S') hsep
  rw [Set.ncard_image_of_injective S' Subtype.val_injective] at hle
  exact Nat.div_le_of_le_mul hle

private lemma exists_reachability_split_of_isVertexSeparatorIn {G : SimpleGraph V}
    {C A B S : Set V}
    (hA : A ⊆ C) (_hB : B ⊆ C) (_hS : S ⊆ C) (hsep : IsVertexSeparatorIn G C A B S) :
    ∃ R : Set V,
      R ⊆ C \ S ∧
      A \ S ⊆ R ∧
      Disjoint B R ∧
      (∀ u ∈ R, ∀ v ∈ (C \ S) \ R, ¬ G.Adj u v) := by
  refine ⟨{v | ∃ hv : v ∈ C \ S, ∃ a : V, ∃ ha : a ∈ A \ S,
    (G.induce (C \ S)).Reachable ⟨a, hA ha.1, ha.2⟩ ⟨v, hv⟩}, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨hv, -⟩
    exact hv
  · rintro a ha
    exact ⟨⟨hA ha.1, ha.2⟩, a, ha, Reachable.refl _⟩
  · refine Set.disjoint_left.2 fun b hb ⟨hbCS, a, ha, hreach⟩ => ?_
    obtain ⟨p⟩ := hreach
    let f : G.induce (C \ S) →g G.induce C :=
      ⟨fun x => ⟨x.1, x.2.1⟩, fun h => h⟩
    obtain ⟨w, hw_supp, hw_S⟩ := hsep ha.1 hb (p.map f)
    rw [Walk.support_map, List.mem_map] at hw_supp
    obtain ⟨x, -, rfl⟩ := hw_supp
    exact x.2.2 hw_S
  · rintro u ⟨huCS, a, ha, hreach⟩ v ⟨hvCS, hvR⟩ huv
    exact hvR ⟨hvCS, a, ha, hreach.trans
      (Adj.reachable (show (G.induce (C \ S)).Adj ⟨u, huCS⟩ ⟨v, hvCS⟩ from huv))⟩

/-! ### Section 2: Logarithmic Potential and Well-Linked Cluster Partitioning -/

private lemma log_potential_split (a b n : ℕ) (h : a + b ≤ n) :
    a * Nat.log 2 a + b * Nat.log 2 b + min a b ≤ n * Nat.log 2 n := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (by omega) (by omega)
    rw [min_comm] at this
    omega
  rw [min_eq_left hab]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [zero_mul, zero_add, add_zero]
    exact Nat.mul_le_mul (by omega) (Nat.log_mono_right (by omega))
  · have h1 : Nat.log 2 a + 1 ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by norm_num)
      have hp : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha.ne'
      rw [pow_succ]
      omega
    have h2 : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have ha_le : a * (Nat.log 2 a + 1) ≤ a * Nat.log 2 n := Nat.mul_le_mul_left a h1
    have hb_le : b * Nat.log 2 b ≤ b * Nat.log 2 n := Nat.mul_le_mul_left b h2
    have hab_le : (a + b) * Nat.log 2 n ≤ n * Nat.log 2 n := Nat.mul_le_mul_right _ h
    rw [mul_add, mul_one] at ha_le
    rw [add_mul] at hab_le
    omega

/-- Recursive sparse-cut decomposition on an induced subgraph `G.induce C`: for any terminal set
`X` and sparsity parameter `c ≥ 2`, `C` decomposes into a deleted separator `D ⊆ C` and a finite
family `𝒞` of nonempty pairwise disjoint clusters partitioning `C \ D` such that every `U ∈ 𝒞`
is `(1/c)`-well-linked for `U ∩ X`, with logarithmic total separator cost. -/
theorem exists_wellLinked_cluster_partition_on [Finite V] (G : SimpleGraph V) (C X : Set V)
    {c : ℕ} (hc : 2 ≤ c) :
    ∃ (D : Set V) (𝒞 : Finset (Set V)),
      D ⊆ C ∧
      (∀ U ∈ 𝒞, U ⊆ C) ∧
      (∀ U ∈ 𝒞, U.Nonempty) ∧
      (∀ U ∈ 𝒞, Disjoint U D) ∧
      Set.Pairwise (𝒞 : Set (Set V)) Disjoint ∧
      (⋃ U ∈ 𝒞, U) ∪ D = C ∧
      (∀ U ∈ 𝒞, IsCWellLinked G U (U ∩ X) c) ∧
      (c - 1) * D.ncard + ∑ U ∈ 𝒞, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard ≤
        (C ∩ X).ncard * Nat.log 2 (C ∩ X).ncard := by
  classical
  suffices h : ∀ n : ℕ, ∀ C : Set V, C.ncard = n →
      ∃ (D : Set V) (𝒞 : Finset (Set V)),
        D ⊆ C ∧
        (∀ U ∈ 𝒞, U ⊆ C) ∧
        (∀ U ∈ 𝒞, U.Nonempty) ∧
        (∀ U ∈ 𝒞, Disjoint U D) ∧
        Set.Pairwise (𝒞 : Set (Set V)) Disjoint ∧
        (⋃ U ∈ 𝒞, U) ∪ D = C ∧
        (∀ U ∈ 𝒞, IsCWellLinked G U (U ∩ X) c) ∧
        (c - 1) * D.ncard + ∑ U ∈ 𝒞, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard ≤
          (C ∩ X).ncard * Nat.log 2 (C ∩ X).ncard by
    exact h C.ncard C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hC
    by_cases hC_empty : C = ∅
    · subst hC_empty
      refine ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    by_cases hW : IsCWellLinked G C (C ∩ X) c
    · refine ⟨∅, {C}, Set.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [Set.nonempty_iff_ne_empty.mpr hC_empty]
      · simp
      · simp
      · simp
      · simp [hW]
      · simp
    · have hc1 : 1 ≤ c := by omega
      simp only [IsCWellLinked, hc1, true_and, not_forall, not_le] at hW
      obtain ⟨A, B, S, hA, hB, hS, hsep, hlt⟩ := hW
      have hA_C : A ⊆ C := hA.trans Set.inter_subset_left
      have hB_C : B ⊆ C := hB.trans Set.inter_subset_left
      obtain ⟨R, hR_sub, hAS_R, hB_disj, _⟩ :=
        exists_reachability_split_of_isVertexSeparatorIn hA_C hB_C hS hsep
      set C₁ : Set V := R
      set C₂ : Set V := (C \ S) \ R
      have hC₁_sub : C₁ ⊆ C := hR_sub.trans Set.sdiff_subset
      have hC₂_sub : C₂ ⊆ C := Set.sdiff_subset.trans Set.sdiff_subset
      have hC₁₂_disj : Disjoint C₁ C₂ := disjoint_sdiff_self_right
      have hC₁S_disj : Disjoint C₁ S := Set.disjoint_of_subset_left hR_sub disjoint_sdiff_self_left
      have hC₂S_disj : Disjoint C₂ S :=
        Set.disjoint_of_subset_left Set.sdiff_subset disjoint_sdiff_self_left
      have hAS_sub : A \ S ⊆ C₁ ∩ X := fun x hx => ⟨hAS_R hx, (hA hx.1).2⟩
      have hBS_sub : B \ S ⊆ C₂ ∩ X := fun x hx =>
        ⟨⟨⟨hB_C hx.1, hx.2⟩, Set.disjoint_left.mp hB_disj hx.1⟩, (hB hx.1).2⟩
      have hA_le : A.ncard ≤ (A \ S).ncard + S.ncard := by
        calc A.ncard ≤ ((A \ S) ∪ S).ncard :=
              Set.ncard_le_ncard (fun x hx => by by_cases hxS : x ∈ S <;> simp [hx, hxS])
                (Set.toFinite _)
          _ ≤ (A \ S).ncard + S.ncard := Set.ncard_union_le _ _
      have hB_le : B.ncard ≤ (B \ S).ncard + S.ncard := by
        calc B.ncard ≤ ((B \ S) ∪ S).ncard :=
              Set.ncard_le_ncard (fun x hx => by by_cases hxS : x ∈ S <;> simp [hx, hxS])
                (Set.toFinite _)
          _ ≤ (B \ S).ncard + S.ncard := Set.ncard_union_le _ _
      have hAS_le_C₁ : (A \ S).ncard ≤ (C₁ ∩ X).ncard :=
        Set.ncard_le_ncard hAS_sub (Set.toFinite _)
      have hBS_le_C₂ : (B \ S).ncard ≤ (C₂ ∩ X).ncard :=
        Set.ncard_le_ncard hBS_sub (Set.toFinite _)
      have hC₁_pos : 0 < C₁.ncard := by
        have h1 : (C₁ ∩ X).ncard ≤ C₁.ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
        have h2 : S.ncard < A.ncard := by
          have : S.ncard ≤ c * S.ncard := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
      have hC₂_pos : 0 < C₂.ncard := by
        have h1 : (C₂ ∩ X).ncard ≤ C₂.ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
        have h2 : S.ncard < B.ncard := by
          have : S.ncard ≤ c * S.ncard := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
      have hC₁₂_sum : C₁.ncard + C₂.ncard ≤ n := by
        rw [← hC, ← Set.ncard_union_eq hC₁₂_disj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard (Set.union_subset hC₁_sub hC₂_sub) (Set.toFinite _)
      obtain ⟨D₁, 𝒞₁, hD₁_sub, h𝒞₁_sub, h𝒞₁_ne, h𝒞₁_disjD, h𝒞₁_pw, h𝒞₁_cov, h𝒞₁_wl, h𝒞₁_pot⟩ :=
        ih C₁.ncard (by omega) C₁ rfl
      obtain ⟨D₂, 𝒞₂, hD₂_sub, h𝒞₂_sub, h𝒞₂_ne, h𝒞₂_disjD, h𝒞₂_pw, h𝒞₂_cov, h𝒞₂_wl, h𝒞₂_pot⟩ :=
        ih C₂.ncard (by omega) C₂ rfl
      have h𝒞_disj : Disjoint 𝒞₁ 𝒞₂ := by
        rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        obtain ⟨x, hx⟩ := h𝒞₁_ne U hU₁
        exact Set.disjoint_left.mp hC₁₂_disj (h𝒞₁_sub U hU₁ hx) (h𝒞₂_sub U hU₂ hx)
      refine ⟨D₁ ∪ D₂ ∪ S, 𝒞₁ ∪ 𝒞₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.union_subset (Set.union_subset (hD₁_sub.trans hC₁_sub) (hD₂_sub.trans hC₂_sub)) hS
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · exact (h𝒞₁_sub U hU).trans hC₁_sub
        · exact (h𝒞₂_sub U hU).trans hC₂_sub
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · exact h𝒞₁_ne U hU
        · exact h𝒞₂_ne U hU
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · refine Disjoint.union_right (Disjoint.union_right (h𝒞₁_disjD U hU) ?_) ?_
          · exact hC₁₂_disj.mono (h𝒞₁_sub U hU) hD₂_sub
          · exact hC₁S_disj.mono_left (h𝒞₁_sub U hU)
        · refine Disjoint.union_right (Disjoint.union_right ?_ (h𝒞₂_disjD U hU)) ?_
          · exact hC₁₂_disj.symm.mono (h𝒞₂_sub U hU) hD₁_sub
          · exact hC₂S_disj.mono_left (h𝒞₂_sub U hU)
      · intro U hU W hW hUW
        simp only [Finset.mem_coe, Finset.mem_union] at hU hW
        rcases hU with hU | hU <;> rcases hW with hW | hW
        · exact h𝒞₁_pw hU hW hUW
        · exact hC₁₂_disj.mono (h𝒞₁_sub U hU) (h𝒞₂_sub W hW)
        · exact hC₁₂_disj.symm.mono (h𝒞₂_sub U hU) (h𝒞₁_sub W hW)
        · exact h𝒞₂_pw hU hW hUW
      · ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
        have hx₁ : x ∈ C₁ ↔ (∃ U ∈ 𝒞₁, x ∈ U) ∨ x ∈ D₁ := by
          rw [← h𝒞₁_cov]; simp
        have hx₂ : x ∈ C₂ ↔ (∃ U ∈ 𝒞₂, x ∈ U) ∨ x ∈ D₂ := by
          rw [← h𝒞₂_cov]; simp
        constructor
        · rintro ((⟨U, hU | hU, hxU⟩) | (hxD₁ | hxD₂) | hxS)
          · exact hC₁_sub (h𝒞₁_sub U hU hxU)
          · exact hC₂_sub (h𝒞₂_sub U hU hxU)
          · exact hC₁_sub (hD₁_sub hxD₁)
          · exact hC₂_sub (hD₂_sub hxD₂)
          · exact hS hxS
        · intro hxC
          by_cases hxS : x ∈ S
          · exact Or.inr (Or.inr hxS)
          · by_cases hxR : x ∈ R
            · rcases hx₁.mp hxR with ⟨U, hU, hxU⟩ | hxD₁
              · exact Or.inl ⟨U, Or.inl hU, hxU⟩
              · exact Or.inr (Or.inl (Or.inl hxD₁))
            · have hxC₂ : x ∈ C₂ := ⟨⟨hxC, hxS⟩, hxR⟩
              rcases hx₂.mp hxC₂ with ⟨U, hU, hxU⟩ | hxD₂
              · exact Or.inl ⟨U, Or.inr hU, hxU⟩
              · exact Or.inr (Or.inl (Or.inr hxD₂))
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · exact h𝒞₁_wl U hU
        · exact h𝒞₂_wl U hU
      · have hD_card : (D₁ ∪ D₂ ∪ S).ncard ≤ D₁.ncard + D₂.ncard + S.ncard := by
          calc (D₁ ∪ D₂ ∪ S).ncard ≤ (D₁ ∪ D₂).ncard + S.ncard := Set.ncard_union_le _ _
            _ ≤ D₁.ncard + D₂.ncard + S.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
        have hS_bound : (c - 1) * S.ncard ≤ min (C₁ ∩ X).ncard (C₂ ∩ X).ncard := by
          have hcS : (c - 1) * S.ncard + S.ncard = c * S.ncard := by
            cases c with
            | zero => omega
            | succ c' => simp [Nat.succ_mul]
          omega
        have hCX_sum : (C₁ ∩ X).ncard + (C₂ ∩ X).ncard ≤ (C ∩ X).ncard := by
          have hdisjX : Disjoint (C₁ ∩ X) (C₂ ∩ X) :=
            hC₁₂_disj.mono Set.inter_subset_left Set.inter_subset_left
          rw [← Set.ncard_union_eq hdisjX (Set.toFinite _) (Set.toFinite _)]
          exact Set.ncard_le_ncard
            (Set.union_subset (Set.inter_subset_inter_left X hC₁_sub)
              (Set.inter_subset_inter_left X hC₂_sub))
            (Set.toFinite _)
        rw [Finset.sum_union h𝒞_disj]
        calc (c - 1) * (D₁ ∪ D₂ ∪ S).ncard +
              ((∑ U ∈ 𝒞₁, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard) +
               (∑ U ∈ 𝒞₂, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard))
            ≤ (c - 1) * (D₁.ncard + D₂.ncard + S.ncard) +
              ((∑ U ∈ 𝒞₁, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard) +
               (∑ U ∈ 𝒞₂, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard)) := by
              gcongr
          _ = ((c - 1) * D₁.ncard + ∑ U ∈ 𝒞₁, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard) +
              ((c - 1) * D₂.ncard + ∑ U ∈ 𝒞₂, (U ∩ X).ncard * Nat.log 2 (U ∩ X).ncard) +
              (c - 1) * S.ncard := by ring
          _ ≤ (C₁ ∩ X).ncard * Nat.log 2 (C₁ ∩ X).ncard +
              (C₂ ∩ X).ncard * Nat.log 2 (C₂ ∩ X).ncard +
              min (C₁ ∩ X).ncard (C₂ ∩ X).ncard := by
              gcongr
          _ ≤ (C ∩ X).ncard * Nat.log 2 (C ∩ X).ncard :=
              log_potential_split _ _ _ hCX_sum

/-- Well-linked cluster partitioning theorem: for any finite graph `G`, terminal set `X`, and
sparsity parameter `c ≥ 2`, there exist a deleted separator `D` and pairwise disjoint nonempty
clusters `𝒞` partitioning `Dᶜ` such that every `U ∈ 𝒞` is `(1/c)`-well-linked for `U ∩ X` and
`(c - 1) * D.ncard ≤ X.ncard * Nat.log 2 X.ncard`. -/
theorem exists_wellLinked_cluster_partition [Finite V] (G : SimpleGraph V) (X : Set V)
    {c : ℕ} (hc : 2 ≤ c) :
    ∃ (D : Set V) (𝒞 : Finset (Set V)),
      (∀ U ∈ 𝒞, U.Nonempty) ∧
      (∀ U ∈ 𝒞, Disjoint U D) ∧
      Set.Pairwise (𝒞 : Set (Set V)) Disjoint ∧
      (⋃ U ∈ 𝒞, U) ∪ D = Set.univ ∧
      (∀ U ∈ 𝒞, IsCWellLinked G U (U ∩ X) c) ∧
      (c - 1) * D.ncard ≤ X.ncard * Nat.log 2 X.ncard := by
  obtain ⟨D, 𝒞, _, _, hne, hD, hpw, hunion, hwl, hpot⟩ :=
    exists_wellLinked_cluster_partition_on G Set.univ X hc
  refine ⟨D, 𝒞, hne, hD, hpw, hunion, hwl, ?_⟩
  simp only [Set.univ_inter] at hpot
  exact le_trans (Nat.le_add_right _ _) hpot

/-- When `2 * Nat.log 2 X.ncard + 2 ≤ c`, well-linked cluster partitioning retains at least half
of the terminals `X` inside the `(1/c)`-well-linked clusters. -/
theorem exists_wellLinked_cluster_partition_half_surviving [Finite V] (G : SimpleGraph V)
    (X : Set V) {c : ℕ} (hc : 2 * Nat.log 2 X.ncard + 2 ≤ c) :
    ∃ (D : Set V) (𝒞 : Finset (Set V)),
      (∀ U ∈ 𝒞, U.Nonempty) ∧
      (∀ U ∈ 𝒞, Disjoint U D) ∧
      Set.Pairwise (𝒞 : Set (Set V)) Disjoint ∧
      (⋃ U ∈ 𝒞, U) ∪ D = Set.univ ∧
      (∀ U ∈ 𝒞, IsCWellLinked G U (U ∩ X) c) ∧
      X.ncard ≤ 2 * (X \ D).ncard := by
  obtain ⟨D, 𝒞, hne, hD, hpw, hunion, hwl, hpot⟩ :=
    exists_wellLinked_cluster_partition G X (by omega : 2 ≤ c)
  refine ⟨D, 𝒞, hne, hD, hpw, hunion, hwl, ?_⟩
  have h1 : (2 * Nat.log 2 X.ncard + 1) * D.ncard ≤ X.ncard * Nat.log 2 X.ncard :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hpot
  have h2 : 2 * D.ncard ≤ X.ncard := by
    by_cases hL : Nat.log 2 X.ncard = 0
    · rw [hL] at h1
      omega
    · have hLpos : 0 < Nat.log 2 X.ncard := Nat.pos_of_ne_zero hL
      have h3 : (2 * D.ncard) * Nat.log 2 X.ncard ≤ X.ncard * Nat.log 2 X.ncard := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right h3 hLpos
  have hsub : X ⊆ (X \ D) ∪ D := fun x hx => by
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · exact Or.inl ⟨hx, hxD⟩
  have hcard : X.ncard ≤ (X \ D).ncard + D.ncard :=
    le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (Set.ncard_union_le (X \ D) D)
  omega

/-- Combining treewidth–well-linkedness duality with sparse-cut cluster partitioning: every finite
nonempty graph `G` admits a well-linked set `W` of size at least `G.treewidth + 1` and a
partition into `(1/c)`-well-linked clusters (with `c = 2 * Nat.log 2 W.ncard + 2`) retaining at
least half of `W`. -/
theorem exists_wellLinked_cluster_partition_of_treewidth [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (W D : Set V) (𝒞 : Finset (Set V)),
      IsWellLinked G W ∧
      G.treewidth + 1 ≤ W.ncard ∧
      (∀ U ∈ 𝒞, U.Nonempty) ∧
      (∀ U ∈ 𝒞, Disjoint U D) ∧
      Set.Pairwise (𝒞 : Set (Set V)) Disjoint ∧
      (⋃ U ∈ 𝒞, U) ∪ D = Set.univ ∧
      (∀ U ∈ 𝒞, IsCWellLinked G U (U ∩ W) (2 * Nat.log 2 W.ncard + 2)) ∧
      G.treewidth + 1 ≤ 2 * (W \ D).ncard := by
  obtain ⟨W, hW, hWcard⟩ := exists_isWellLinked_ncard_eq_wellLinkedNumber G
  have htw : G.treewidth + 1 ≤ W.ncard := by
    rw [hWcard]
    exact treewidth_add_one_le_wellLinkedNumber G
  obtain ⟨D, 𝒞, hne, hD, hpw, hunion, hwl, hhalf⟩ :=
    exists_wellLinked_cluster_partition_half_surviving G W (le_refl _)
  exact ⟨W, D, 𝒞, hW, htw, hne, hD, hpw, hunion, hwl, htw.trans hhalf⟩

/-! ### Section 3: Path-of-Sets Predicate and Composition -/

/-- The total vertex set occupied by a family of `L` clusters and `L - 1` bridges. -/
@[expose] def pathOfSetsVerts {L : ℕ} (clusters : Fin L → Set V)
    (bridgeVerts : Fin (L - 1) → Set V) : Set V :=
  (⋃ i, clusters i) ∪ (⋃ i, bridgeVerts i)

/-- Every cluster is contained in `pathOfSetsVerts`. -/
lemma subset_pathOfSetsVerts_clusters {L : ℕ} (clusters : Fin L → Set V)
    (bridgeVerts : Fin (L - 1) → Set V) (i : Fin L) :
    clusters i ⊆ pathOfSetsVerts clusters bridgeVerts :=
  (Set.subset_iUnion _ i).trans Set.subset_union_left

/-- Every bridge vertex set is contained in `pathOfSetsVerts`. -/
lemma subset_pathOfSetsVerts_bridges {L : ℕ} (clusters : Fin L → Set V)
    (bridgeVerts : Fin (L - 1) → Set V) (i : Fin (L - 1)) :
    bridgeVerts i ⊆ pathOfSetsVerts clusters bridgeVerts :=
  (Set.subset_iUnion _ i).trans Set.subset_union_right

/-- A path-of-sets system of length `L`, interface width `w`, and cluster well-linkedness factor
`c ≥ 1` in a graph `G`, formulated directly as a predicate on raw families
`clusters leftIface rightIface : Fin L → Set V` and `bridgeVerts : Fin (L - 1) → Set V`.
Each cluster carries disjoint left and right interfaces of cardinality `w` whose union is
`(1/c)`-well-linked inside the cluster, and consecutive interfaces are linked by `w`
vertex-disjoint paths through pairwise disjoint bridges disjoint from all clusters. -/
@[expose] def IsPathOfSetsSystem (G : SimpleGraph V) {L : ℕ}
    (clusters leftIface rightIface : Fin L → Set V)
    (bridgeVerts : Fin (L - 1) → Set V) (w c : ℕ) : Prop :=
  1 ≤ c ∧
  Pairwise (fun i j => Disjoint (clusters i) (clusters j)) ∧
  (∀ i, leftIface i ⊆ clusters i) ∧
  (∀ i, rightIface i ⊆ clusters i) ∧
  (∀ i, Disjoint (leftIface i) (rightIface i)) ∧
  (∀ i, (leftIface i).ncard = w) ∧
  (∀ i, (rightIface i).ncard = w) ∧
  (∀ i, IsCWellLinked G (clusters i) (leftIface i ∪ rightIface i) c) ∧
  Pairwise (fun i j => Disjoint (bridgeVerts i) (bridgeVerts j)) ∧
  (∀ i j, Disjoint (bridgeVerts i) (clusters j)) ∧
  (∀ i : Fin (L - 1),
    let iL : Fin L := ⟨i.1, by omega⟩
    let iR : Fin L := ⟨i.1 + 1, by omega⟩
    let Bset : Set V := rightIface iL ∪ bridgeVerts i ∪ leftIface iR
    HasVertexLinkage (G.induce Bset)
      ((Subtype.val : Bset → V) ⁻¹' rightIface iL)
      ((Subtype.val : Bset → V) ⁻¹' leftIface iR) w)

/-- A single `(1/c)`-well-linked cluster with disjoint interfaces `A, B` of size `w` forms a
length-`1` path-of-sets system. -/
lemma isPathOfSetsSystem_single {G : SimpleGraph V} {C A B : Set V} {w c : ℕ}
    (hA : A ⊆ C) (hB : B ⊆ C) (hdisj : Disjoint A B)
    (hAc : A.ncard = w) (hBc : B.ncard = w)
    (hW : IsCWellLinked G C (A ∪ B) c) :
    IsPathOfSetsSystem G (fun _ : Fin 1 => C) (fun _ => A) (fun _ => B) Fin.elim0 w c :=
  ⟨hW.1,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => hA,
    fun _ => hB,
    fun _ => hdisj,
    fun _ => hAc,
    fun _ => hBc,
    fun _ => hW,
    fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩

/-- Any well-linked set `W` of cardinality at least `2 * w` in a finite graph `G` yields a
length-`1`, width-`w`, factor-`1` path-of-sets system with disjoint interfaces. -/
theorem exists_isPathOfSetsSystem_single_of_isWellLinked [Finite V] {G : SimpleGraph V}
    {W : Set V} {w : ℕ} (hW : IsWellLinked G W) (hw : 2 * w ≤ W.ncard) :
    ∃ (clusters leftIface rightIface : Fin 1 → Set V) (bridgeVerts : Fin 0 → Set V),
      IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w 1 := by
  obtain ⟨A, hAW, hAcard⟩ := Set.exists_subset_card_eq (show w ≤ W.ncard by omega)
  have hWA : w ≤ (W \ A).ncard := by
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard W A (Set.toFinite W)
    rw [Set.inter_eq_right.mpr hAW] at hsplit
    omega
  obtain ⟨B, hBWA, hBcard⟩ := Set.exists_subset_card_eq hWA
  have hBW : B ⊆ W := hBWA.trans Set.sdiff_subset
  have hAB_disj : Disjoint A B := Set.disjoint_of_subset_right hBWA disjoint_sdiff_self_right
  refine ⟨fun _ => Set.univ, fun _ => A, fun _ => B, Fin.elim0, ?_⟩
  exact isPathOfSetsSystem_single (Set.subset_univ A) (Set.subset_univ B) hAB_disj
    hAcard hBcard ((isCWellLinked_univ_one_iff.mpr hW).mono_terminals (Set.union_subset hAW hBW))

/-- Extracting a contiguous sub-interval `[p, q]` of clusters from a path-of-sets system preserves
`IsPathOfSetsSystem` with length `q - p + 1`. -/
lemma IsPathOfSetsSystem.slice {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin L → Set V}
    {bridgeVerts : Fin (L - 1) → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c)
    (p q : ℕ) (hpq : p ≤ q) (hq : q < L) :
    IsPathOfSetsSystem G
      (fun i : Fin (q - p + 1) => clusters ⟨p + i.1, by omega⟩)
      (fun i : Fin (q - p + 1) => leftIface ⟨p + i.1, by omega⟩)
      (fun i : Fin (q - p + 1) => rightIface ⟨p + i.1, by omega⟩)
      (fun i : Fin (q - p) => bridgeVerts ⟨p + i.1, by omega⟩) w c := by
  rcases h𝒮 with ⟨hc, hcl_disj, hL_sub, hR_sub, hLR_disj, hL_card, hR_card,
    hcl_wl, hbr_disj, hbr_cl, hbr_link⟩
  refine ⟨hc, ?_, fun i => hL_sub _, fun i => hR_sub _, fun i => hLR_disj _,
    fun i => hL_card _, fun i => hR_card _, fun i => hcl_wl _, ?_, fun i j => hbr_cl _ _, ?_⟩
  · intro i j hij
    exact hcl_disj fun h => hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i j hij
    exact hbr_disj fun h => hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i
    dsimp only
    have hidx : (⟨p + i.1 + 1, by omega⟩ : Fin L) = ⟨p + (i.1 + 1), by omega⟩ := by
      ext; dsimp; omega
    have hlink := hbr_link ⟨p + i.1, by omega⟩
    dsimp only at hlink
    exact hasVertexLinkage_induce_congr (by rw [hidx]) rfl (by rw [hidx]) hlink

/-- Reversing the order of clusters and swapping left/right interfaces preserves a path-of-sets
system. -/
lemma IsPathOfSetsSystem.reverse [Finite V] {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin L → Set V}
    {bridgeVerts : Fin (L - 1) → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c) :
    IsPathOfSetsSystem G
      (fun i : Fin L => clusters ⟨L - 1 - i.1, by omega⟩)
      (fun i : Fin L => rightIface ⟨L - 1 - i.1, by omega⟩)
      (fun i : Fin L => leftIface ⟨L - 1 - i.1, by omega⟩)
      (fun i : Fin (L - 1) => bridgeVerts ⟨L - 2 - i.1, by omega⟩) w c := by
  rcases h𝒮 with ⟨hc, hcl_disj, hL_sub, hR_sub, hLR_disj, hL_card, hR_card,
    hcl_wl, hbr_disj, hbr_cl, hbr_link⟩
  refine ⟨hc, ?_, fun i => hR_sub _, fun i => hL_sub _, fun i => (hLR_disj _).symm,
    fun i => hR_card _, fun i => hL_card _, ?_, ?_, fun i j => hbr_cl _ _, ?_⟩
  · intro i j hij
    exact hcl_disj fun h => hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i
    rw [Set.union_comm]
    exact hcl_wl ⟨L - 1 - i.1, by omega⟩
  · intro i j hij
    exact hbr_disj fun h => hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i
    dsimp only
    have hL1 : (⟨L - 2 - i.1, by omega⟩ : Fin L) = ⟨L - 1 - (i.1 + 1), by omega⟩ := by
      ext; dsimp; omega
    have hR1 : (⟨L - 2 - i.1 + 1, by omega⟩ : Fin L) = ⟨L - 1 - i.1, by omega⟩ := by
      ext; dsimp; omega
    have hset :
        rightIface ⟨L - 2 - i.1, by omega⟩ ∪ bridgeVerts ⟨L - 2 - i.1, by omega⟩ ∪
          leftIface ⟨L - 2 - i.1 + 1, by omega⟩ =
        leftIface ⟨L - 1 - i.1, by omega⟩ ∪ bridgeVerts ⟨L - 2 - i.1, by omega⟩ ∪
          rightIface ⟨L - 1 - (i.1 + 1), by omega⟩ := by
      rw [hL1, hR1]
      ext x
      simp only [Set.mem_union]
      tauto
    have hlink := hasVertexLinkage_symm (hbr_link ⟨L - 2 - i.1, by omega⟩)
    dsimp only at hlink
    exact hasVertexLinkage_induce_congr hset (by rw [hR1]) (by rw [hL1]) hlink

/-- Concatenating two vertex-disjoint path-of-sets systems along a disjoint bridge carrying a
`w`-linkage produces a path-of-sets system of length `L₁ + L₂`. -/
lemma IsPathOfSetsSystem.append {G : SimpleGraph V} {L₁ L₂ w c : ℕ}
    {clusters₁ leftIface₁ rightIface₁ : Fin L₁ → Set V}
    {bridgeVerts₁ : Fin (L₁ - 1) → Set V}
    {clusters₂ leftIface₂ rightIface₂ : Fin L₂ → Set V}
    {bridgeVerts₂ : Fin (L₂ - 1) → Set V}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h𝒮₁ : IsPathOfSetsSystem G clusters₁ leftIface₁ rightIface₁ bridgeVerts₁ w c)
    (h𝒮₂ : IsPathOfSetsSystem G clusters₂ leftIface₂ rightIface₂ bridgeVerts₂ w c)
    (hdisj : Disjoint (pathOfSetsVerts clusters₁ bridgeVerts₁)
      (pathOfSetsVerts clusters₂ bridgeVerts₂))
    (B : Set V)
    (hB₁ : Disjoint B (pathOfSetsVerts clusters₁ bridgeVerts₁))
    (hB₂ : Disjoint B (pathOfSetsVerts clusters₂ bridgeVerts₂))
    (hlink :
      let Bset : Set V := rightIface₁ ⟨L₁ - 1, by omega⟩ ∪ B ∪ leftIface₂ ⟨0, hL₂⟩
      HasVertexLinkage (G.induce Bset)
        ((Subtype.val : Bset → V) ⁻¹' rightIface₁ ⟨L₁ - 1, by omega⟩)
        ((Subtype.val : Bset → V) ⁻¹' leftIface₂ ⟨0, hL₂⟩) w) :
    IsPathOfSetsSystem G
      (fun i : Fin (L₁ + L₂) =>
        if h : i.1 < L₁ then clusters₁ ⟨i.1, h⟩ else clusters₂ ⟨i.1 - L₁, by omega⟩)
      (fun i : Fin (L₁ + L₂) =>
        if h : i.1 < L₁ then leftIface₁ ⟨i.1, h⟩ else leftIface₂ ⟨i.1 - L₁, by omega⟩)
      (fun i : Fin (L₁ + L₂) =>
        if h : i.1 < L₁ then rightIface₁ ⟨i.1, h⟩ else rightIface₂ ⟨i.1 - L₁, by omega⟩)
      (fun i : Fin (L₁ + L₂ - 1) =>
        if h₁ : i.1 < L₁ - 1 then bridgeVerts₁ ⟨i.1, h₁⟩
        else if h₂ : i.1 = L₁ - 1 then B
        else bridgeVerts₂ ⟨i.1 - L₁, by omega⟩) w c := by
  rcases h𝒮₁ with ⟨hc, hcl_disj₁, hL_sub₁, hR_sub₁, hLR_disj₁, hL_card₁, hR_card₁,
    hcl_wl₁, hbr_disj₁, hbr_cl₁, hbr_link₁⟩
  rcases h𝒮₂ with ⟨_, hcl_disj₂, hL_sub₂, hR_sub₂, hLR_disj₂, hL_card₂, hR_card₂,
    hcl_wl₂, hbr_disj₂, hbr_cl₂, hbr_link₂⟩
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact hcl_disj₁ fun h => hij (by ext; simpa using congrArg Fin.val h)
    · exact hdisj.mono (subset_pathOfSetsVerts_clusters _ _ _)
        (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hdisj.symm.mono (subset_pathOfSetsVerts_clusters _ _ _)
        (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hcl_disj₂ fun h =>
        hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i; dsimp only; split_ifs <;> [exact hL_sub₁ _; exact hL_sub₂ _]
  · intro i; dsimp only; split_ifs <;> [exact hR_sub₁ _; exact hR_sub₂ _]
  · intro i; dsimp only; split_ifs <;> [exact hLR_disj₁ _; exact hLR_disj₂ _]
  · intro i; dsimp only; split_ifs <;> [exact hL_card₁ _; exact hL_card₂ _]
  · intro i; dsimp only; split_ifs <;> [exact hR_card₁ _; exact hR_card₂ _]
  · intro i; dsimp only; split_ifs <;> [exact hcl_wl₁ _; exact hcl_wl₂ _]
  · intro i j hij
    dsimp only
    split_ifs with hi₁ hi₂ hj₁ hj₂ hj₁ hj₂ hj₁ hj₂
    · exact hbr_disj₁ fun h => hij (by ext; simpa using congrArg Fin.val h)
    · exact hB₁.symm.mono_left (subset_pathOfSetsVerts_bridges _ _ _)
    · exact hdisj.mono (subset_pathOfSetsVerts_bridges _ _ _)
        (subset_pathOfSetsVerts_bridges _ _ _)
    · exact hB₁.mono_right (subset_pathOfSetsVerts_bridges _ _ _)
    · exact absurd (by ext; omega) hij
    · exact hB₂.mono_right (subset_pathOfSetsVerts_bridges _ _ _)
    · exact hdisj.symm.mono (subset_pathOfSetsVerts_bridges _ _ _)
        (subset_pathOfSetsVerts_bridges _ _ _)
    · exact hB₂.symm.mono_left (subset_pathOfSetsVerts_bridges _ _ _)
    · exact hbr_disj₂ fun h =>
        hij (by ext; have := congrArg Fin.val h; dsimp at this; omega)
  · intro i j
    dsimp only
    split_ifs with hi₁ hi₂ hj hj hj
    · exact hbr_cl₁ _ _
    · exact hdisj.mono (subset_pathOfSetsVerts_bridges _ _ _)
        (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hB₁.mono_right (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hB₂.mono_right (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hdisj.symm.mono (subset_pathOfSetsVerts_bridges _ _ _)
        (subset_pathOfSetsVerts_clusters _ _ _)
    · exact hbr_cl₂ _ _
  · intro i
    dsimp only
    by_cases h₁ : i.1 < L₁ - 1
    · have hlt : i.1 < L₁ := by omega
      have hlt' : i.1 + 1 < L₁ := by omega
      rw [dite_eq_left h₁, dite_eq_left hlt, dite_eq_left hlt']
      exact hbr_link₁ ⟨i.1, h₁⟩
    · by_cases h₂ : i.1 = L₁ - 1
      · have hlt : i.1 < L₁ := by omega
        have hnlt : ¬ (i.1 + 1 < L₁) := by omega
        rw [dite_eq_right h₁, dite_eq_left h₂, dite_eq_left hlt, dite_eq_right hnlt]
        have hiL : (⟨L₁ - 1, by omega⟩ : Fin L₁) = ⟨i.1, hlt⟩ := by ext; dsimp; omega
        have hiR : (⟨0, hL₂⟩ : Fin L₂) = ⟨i.1 + 1 - L₁, by omega⟩ := by ext; dsimp; omega
        dsimp only at hlink
        exact hasVertexLinkage_induce_congr (by rw [hiL, hiR]) (by rw [hiL]) (by rw [hiR]) hlink
      · have hnlt : ¬ (i.1 < L₁) := by omega
        have hnlt' : ¬ (i.1 + 1 < L₁) := by omega
        rw [dite_eq_right h₁, dite_eq_right h₂, dite_eq_right hnlt, dite_eq_right hnlt']
        have hiR : (⟨i.1 - L₁ + 1, by omega⟩ : Fin L₂) = ⟨i.1 + 1 - L₁, by omega⟩ := by
          ext; dsimp; omega
        have h2 := hbr_link₂ ⟨i.1 - L₁, by omega⟩
        dsimp only at h2
        exact hasVertexLinkage_induce_congr (by rw [hiR]) rfl (by rw [hiR]) h2

/-! ### Section 4: Disjoint-Path Crossbar Routing across a Path-of-Sets System -/

private lemma cluster_min_le_of_reachSplit {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin L → Set V}
    {bridgeVerts : Fin (L - 1) → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c)
    {R S : Set V}
    (_hR : R ⊆ pathOfSetsVerts clusters bridgeVerts \ S)
    (hnoEdge : ∀ u ∈ R, ∀ v ∈ (pathOfSetsVerts clusters bridgeVerts \ S) \ R, ¬ G.Adj u v)
    (i : Fin L) :
    min (leftIface i ∩ R).ncard (rightIface i \ (R ∪ S)).ncard ≤
      c * (S ∩ clusters i).ncard := by
  have hwl := h𝒮.2.2.2.2.2.2.2.1 i
  refine hwl.2 (leftIface i ∩ R) (rightIface i \ (R ∪ S)) (S ∩ clusters i)
    (Set.inter_subset_left.trans Set.subset_union_left)
    (Set.sdiff_subset.trans Set.subset_union_right)
    Set.inter_subset_right ?_
  intro u v hu hv p
  have hwalk : ∀ {a b : clusters i} (q : (G.induce (clusters i)).Walk a b),
      a.1 ∈ R → b.1 ∉ R → ∃ x ∈ q.support, x.1 ∈ S ∩ clusters i := by
    intro a b q
    induction q with
    | nil =>
      intro haR hbR
      exact absurd haR hbR
    | @cons a w b hadj q' ih =>
      intro haR hbR
      by_cases hwS : w.1 ∈ S
      · exact ⟨w, List.mem_cons_of_mem a q'.start_mem_support, hwS, w.2⟩
      · have hwR : w.1 ∈ R := by
          by_contra hwR
          exact hnoEdge a.1 haR w.1
            ⟨⟨subset_pathOfSetsVerts_clusters clusters bridgeVerts i w.2, hwS⟩, hwR⟩ hadj
        obtain ⟨x, hx, hxS⟩ := ih hwR hbR
        exact ⟨x, List.mem_cons_of_mem a hx, hxS⟩
  exact hwalk p hu.2 (fun h => hv.2 (Or.inl h))

private lemma bridge_step_le_of_reachSplit [Finite V] {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin L → Set V}
    {bridgeVerts : Fin (L - 1) → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c)
    {R S : Set V}
    (_hR : R ⊆ pathOfSetsVerts clusters bridgeVerts \ S)
    (hnoEdge : ∀ u ∈ R, ∀ v ∈ (pathOfSetsVerts clusters bridgeVerts \ S) \ R, ¬ G.Adj u v)
    (i : Fin (L - 1)) :
    (rightIface ⟨i.1, by omega⟩ ∩ R).ncard ≤
      (leftIface ⟨i.1 + 1, by omega⟩ ∩ R).ncard +
      (S ∩ bridgeVerts i).ncard +
      (S ∩ clusters ⟨i.1 + 1, by omega⟩).ncard := by
  rcases h𝒮 with ⟨_, _, hL_sub, hR_sub, _, _, hR_card, _, _, _, hbr_link⟩
  let iL : Fin L := ⟨i.1, by omega⟩
  let iR : Fin L := ⟨i.1 + 1, by omega⟩
  let Bset : Set V := rightIface iL ∪ bridgeVerts i ∪ leftIface iR
  let T : Set V :=
    (rightIface iL \ R) ∪ (S ∩ bridgeVerts i) ∪ (S ∩ leftIface iR) ∪
      (leftIface iR ∩ R)
  have hBsub : Bset ⊆ pathOfSetsVerts clusters bridgeVerts := by
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact subset_pathOfSetsVerts_clusters clusters bridgeVerts iL (hR_sub iL hx)
    · exact subset_pathOfSetsVerts_bridges clusters bridgeVerts i hx
    · exact subset_pathOfSetsVerts_clusters clusters bridgeVerts iR (hL_sub iR hx)
  have hsep : IsVertexSeparator (G.induce Bset)
      ((Subtype.val : Bset → V) ⁻¹' rightIface iL)
      ((Subtype.val : Bset → V) ⁻¹' leftIface iR)
      ((Subtype.val : Bset → V) ⁻¹' T) := by
    intro a b ha hb p
    by_contra hnone
    push Not at hnone
    have haR : a.1 ∈ R := by
      by_contra haR
      exact hnone a p.start_mem_support (Or.inl (Or.inl (Or.inl ⟨ha, haR⟩)))
    have hbR : b.1 ∉ R := by
      intro hbR
      exact hnone b p.end_mem_support (Or.inr ⟨hb, hbR⟩)
    have hwalk : ∀ {u z : Bset} (q : (G.induce Bset).Walk u z),
        u.1 ∈ R → z.1 ∉ R → (∀ v ∈ q.support, v.1 ∉ T) → False := by
      intro u z q
      induction q with
      | nil =>
        intro huR hzR _
        exact hzR huR
      | @cons u v z hadj q ih =>
        intro huR hzR hq
        by_cases hvR : v.1 ∈ R
        · exact ih hvR hzR (fun x hx => hq x (List.mem_cons_of_mem u hx))
        · have hvT : v.1 ∉ T := hq v (List.mem_cons_of_mem u q.start_mem_support)
          have hvS : v.1 ∉ S := by
            intro hvS
            rcases v.2 with (hv | hv) | hv
            · exact hvT (Or.inl (Or.inl (Or.inl ⟨hv, hvR⟩)))
            · exact hvT (Or.inl (Or.inl (Or.inr ⟨hvS, hv⟩)))
            · exact hvT (Or.inl (Or.inr ⟨hvS, hv⟩))
          exact hnoEdge u.1 huR v.1 ⟨⟨hBsub v.2, hvS⟩, hvR⟩ hadj
    exact hwalk p haR hbR hnone
  have hw : w ≤ ((Subtype.val : Bset → V) ⁻¹' T).ncard :=
    hasVertexLinkage_le_ncard_of_isVertexSeparator (hbr_link i) hsep
  have hTcard : ((Subtype.val : Bset → V) ⁻¹' T).ncard ≤ T.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
  have hTle : T.ncard ≤
      (rightIface iL \ R).ncard + (S ∩ bridgeVerts i).ncard +
      (S ∩ leftIface iR).ncard + (leftIface iR ∩ R).ncard := by
    calc T.ncard
        ≤ ((rightIface iL \ R) ∪ (S ∩ bridgeVerts i) ∪ (S ∩ leftIface iR)).ncard +
            (leftIface iR ∩ R).ncard := Set.ncard_union_le _ _
      _ ≤ ((rightIface iL \ R) ∪ (S ∩ bridgeVerts i)).ncard +
            (S ∩ leftIface iR).ncard + (leftIface iR ∩ R).ncard := by
            gcongr; exact Set.ncard_union_le _ _
      _ ≤ (rightIface iL \ R).ncard + (S ∩ bridgeVerts i).ncard +
            (S ∩ leftIface iR).ncard + (leftIface iR ∩ R).ncard := by
            gcongr; exact Set.ncard_union_le _ _
  have hSleft : (S ∩ leftIface iR).ncard ≤ (S ∩ clusters iR).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right S (hL_sub iR))
  have hsplit : (rightIface iL ∩ R).ncard + (rightIface iL \ R).ncard = w := by
    rw [Set.ncard_inter_add_ncard_sdiff_eq_ncard, hR_card iL]
  change (rightIface iL ∩ R).ncard ≤
    (leftIface iR ∩ R).ncard + (S ∩ bridgeVerts i).ncard + (S ∩ clusters iR).ncard
  omega

/-- End-to-end separator lower bound across an ordered sequence of well-linked clusters: any
vertex separator `S ⊆ pathOfSetsVerts clusters bridgeVerts` between `A ⊆ leftIface 0` and
`B ⊆ rightIface (Fin.last L)` in `G.induce (pathOfSetsVerts clusters bridgeVerts)` satisfies
`min A.ncard B.ncard ≤ (c + 1) * S.ncard`. -/
theorem IsPathOfSetsSystem.min_le_mul_separator_ends [Finite V] {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin (L + 1) → Set V}
    {bridgeVerts : Fin L → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c) :
    ∀ {A B S : Set V},
      A ⊆ leftIface 0 →
      B ⊆ rightIface (Fin.last L) →
      S ⊆ pathOfSetsVerts clusters bridgeVerts →
      IsVertexSeparatorIn G (pathOfSetsVerts clusters bridgeVerts) A B S →
      min A.ncard B.ncard ≤ (c + 1) * S.ncard := by
  have h𝒮' := h𝒮
  rcases h𝒮' with ⟨_, hcl_disj, hL_sub, hR_sub, _, hL_card, hR_card, _, _, hbr_cl, _⟩
  intro A B S hA hB hS hsep
  have hA_verts : A ⊆ pathOfSetsVerts clusters bridgeVerts :=
    hA.trans ((hL_sub 0).trans (subset_pathOfSetsVerts_clusters clusters bridgeVerts 0))
  have hB_verts : B ⊆ pathOfSetsVerts clusters bridgeVerts :=
    hB.trans ((hR_sub (Fin.last L)).trans
      (subset_pathOfSetsVerts_clusters clusters bridgeVerts (Fin.last L)))
  obtain ⟨R, hR, hAR, hBR, hnoEdge⟩ :=
    exists_reachability_split_of_isVertexSeparatorIn hA_verts hB_verts hS hsep
  by_cases hEx : ∃ j : ℕ, ∃ hj : j < L + 1,
      (leftIface ⟨j, hj⟩ ∩ R).ncard < (rightIface ⟨j, hj⟩ \ (R ∪ S)).ncard
  · classical
    obtain ⟨hj, hj_lt⟩ := Nat.find_spec hEx
    generalize hj_eq : Nat.find hEx = j at hj hj_lt
    have hcl_j := cluster_min_le_of_reachSplit h𝒮 hR hnoEdge ⟨j, hj⟩
    rw [min_eq_left (le_of_lt hj_lt)] at hcl_j
    cases j with
    | zero =>
      have h0 : (⟨0, hj⟩ : Fin (L + 1)) = 0 := by ext; simp
      rw [h0] at hcl_j
      have hA_sub : A ⊆ (leftIface 0 ∩ R) ∪ S := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · exact Or.inl ⟨hA hx, hAR ⟨hx, hxS⟩⟩
      have hA_le : A.ncard ≤ (leftIface 0 ∩ R).ncard + S.ncard :=
        (Set.ncard_le_ncard hA_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have hS_le : (S ∩ clusters 0).ncard ≤ S.ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      have hA_bound : A.ncard ≤ (c + 1) * S.ncard := by
        calc A.ncard ≤ (leftIface 0 ∩ R).ncard + S.ncard := hA_le
          _ ≤ c * (S ∩ clusters 0).ncard + S.ncard := Nat.add_le_add_right hcl_j _
          _ ≤ c * S.ncard + S.ncard := Nat.add_le_add_right (Nat.mul_le_mul_left c hS_le) _
          _ = (c + 1) * S.ncard := by ring
      exact (min_le_left _ _).trans hA_bound
    | succ k =>
      have hk : k < L + 1 := by omega
      have hk' : k < L := by omega
      have hk_min : ¬ (leftIface ⟨k, hk⟩ ∩ R).ncard < (rightIface ⟨k, hk⟩ \ (R ∪ S)).ncard := by
        have hnot := Nat.find_min hEx (show k < Nat.find hEx by omega)
        push Not at hnot
        exact not_lt.mpr (hnot hk)
      have hcl_k := cluster_min_le_of_reachSplit h𝒮 hR hnoEdge ⟨k, hk⟩
      rw [min_eq_right (not_lt.mp hk_min)] at hcl_k
      have hbr := bridge_step_le_of_reachSplit h𝒮 hR hnoEdge ⟨k, hk'⟩
      have hR_sub' : rightIface ⟨k, hk⟩ ⊆
          (rightIface ⟨k, hk⟩ ∩ R) ∪ (S ∩ clusters ⟨k, hk⟩) ∪
          (rightIface ⟨k, hk⟩ \ (R ∪ S)) := by
        intro x hx
        by_cases hxR : x ∈ R
        · exact Or.inl (Or.inl ⟨hx, hxR⟩)
        · by_cases hxS : x ∈ S
          · exact Or.inl (Or.inr ⟨hxS, hR_sub ⟨k, hk⟩ hx⟩)
          · exact Or.inr ⟨hx, by rintro (h | h) <;> contradiction⟩
      have hw_le : w ≤ (rightIface ⟨k, hk⟩ ∩ R).ncard +
          (S ∩ clusters ⟨k, hk⟩).ncard + (rightIface ⟨k, hk⟩ \ (R ∪ S)).ncard :=
        calc w = (rightIface ⟨k, hk⟩).ncard := (hR_card ⟨k, hk⟩).symm
          _ ≤ _ := (Set.ncard_le_ncard hR_sub' (Set.toFinite _)).trans
              ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
      have hd1 : Disjoint (S ∩ clusters ⟨k, hk⟩) (S ∩ bridgeVerts ⟨k, hk'⟩) :=
        (hbr_cl ⟨k, hk'⟩ ⟨k, hk⟩).symm.mono
          Set.inter_subset_right Set.inter_subset_right
      have hd2 : Disjoint (S ∩ clusters ⟨k, hk⟩ ∪ S ∩ bridgeVerts ⟨k, hk'⟩)
          (S ∩ clusters ⟨k + 1, hj⟩) := by
        refine Disjoint.union_left ?_ ?_
        · have hne : (⟨k, hk⟩ : Fin (L + 1)) ≠ ⟨k + 1, hj⟩ := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega
          exact (hcl_disj hne).mono Set.inter_subset_right Set.inter_subset_right
        · exact (hbr_cl ⟨k, hk'⟩ ⟨k + 1, hj⟩).mono Set.inter_subset_right Set.inter_subset_right
      have hS_sum : (S ∩ clusters ⟨k, hk⟩).ncard + (S ∩ bridgeVerts ⟨k, hk'⟩).ncard +
          (S ∩ clusters ⟨k + 1, hj⟩).ncard ≤ S.ncard := by
        rw [← Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
            ← Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        exact Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
          Set.inter_subset_left
      have hA_le_w : A.ncard ≤ w := by
        rw [← hL_card 0]
        exact Set.ncard_le_ncard hA (Set.toFinite _)
      have hw_bound : w ≤ (c + 1) * S.ncard := by
        have h1 : w ≤ (c + 1) * ((S ∩ clusters ⟨k, hk⟩).ncard +
            (S ∩ bridgeVerts ⟨k, hk'⟩).ncard + (S ∩ clusters ⟨k + 1, hj⟩).ncard) := by
          nlinarith
        exact h1.trans (Nat.mul_le_mul_left (c + 1) hS_sum)
      exact (min_le_left _ _).trans (hA_le_w.trans hw_bound)
  · push Not at hEx
    have hlast : (rightIface (Fin.last L) \ (R ∪ S)).ncard ≤
        (leftIface (Fin.last L) ∩ R).ncard := hEx L (Nat.lt_succ_self L)
    have hcl := cluster_min_le_of_reachSplit h𝒮 hR hnoEdge (Fin.last L)
    rw [min_eq_right hlast] at hcl
    have hB_sub : B ⊆ (rightIface (Fin.last L) \ (R ∪ S)) ∪ S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · refine Or.inl ⟨hB hx, ?_⟩
        rintro (hxR | hxS')
        · exact Set.disjoint_left.mp hBR hx hxR
        · exact hxS hxS'
    have hB_le : B.ncard ≤ (rightIface (Fin.last L) \ (R ∪ S)).ncard + S.ncard :=
      (Set.ncard_le_ncard hB_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hS_le : (S ∩ clusters (Fin.last L)).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have hB_bound : B.ncard ≤ (c + 1) * S.ncard := by
      calc B.ncard ≤ (rightIface (Fin.last L) \ (R ∪ S)).ncard + S.ncard := hB_le
        _ ≤ c * (S ∩ clusters (Fin.last L)).ncard + S.ncard := Nat.add_le_add_right hcl _
        _ ≤ c * S.ncard + S.ncard := Nat.add_le_add_right (Nat.mul_le_mul_left c hS_le) _
        _ = (c + 1) * S.ncard := by ring
    exact (min_le_right _ _).trans hB_bound

/-- Disjoint-path crossbar routing across a path-of-sets system: for any subsets
`A ⊆ leftIface 0` and `B ⊆ rightIface (Fin.last L)`, there exist `min A.ncard B.ncard / (c + 1)`
pairwise vertex-disjoint paths from `A` to `B` entirely inside
`G.induce (pathOfSetsVerts clusters bridgeVerts)`. -/
theorem IsPathOfSetsSystem.hasVertexLinkage_ends [Finite V] {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin (L + 1) → Set V}
    {bridgeVerts : Fin L → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c)
    {A B : Set V}
    (hA : A ⊆ leftIface 0)
    (hB : B ⊆ rightIface (Fin.last L)) :
    let verts := pathOfSetsVerts clusters bridgeVerts
    HasVertexLinkage (G.induce verts)
      ((Subtype.val : verts → V) ⁻¹' A)
      ((Subtype.val : verts → V) ⁻¹' B)
      (min A.ncard B.ncard / (c + 1)) := by
  dsimp only
  rw [hasVertexLinkage_iff_forall_isVertexSeparator]
  intro S' hS'
  let S : Set V := Subtype.val '' S'
  have hS_sub : S ⊆ pathOfSetsVerts clusters bridgeVerts := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hpre : (Subtype.val : pathOfSetsVerts clusters bridgeVerts → V) ⁻¹' S = S' :=
    Set.preimage_image_eq S' Subtype.val_injective
  have hsep : IsVertexSeparatorIn G (pathOfSetsVerts clusters bridgeVerts) A B S := by
    rw [IsVertexSeparatorIn, hpre]
    exact hS'
  have hle : min A.ncard B.ncard ≤ (c + 1) * S.ncard :=
    h𝒮.min_le_mul_separator_ends hA hB hS_sub hsep
  have hcard : S.ncard = S'.ncard :=
    Set.ncard_image_of_injective S' Subtype.val_injective
  rw [hcard] at hle
  exact Nat.div_le_of_le_mul hle

/-- Full crossbar well-linkedness of the two end interfaces of a path-of-sets system: the union
`leftIface 0 ∪ rightIface (Fin.last L)` is `(1 / (2 * (c + 1)))`-well-linked inside
`G.induce (pathOfSetsVerts clusters bridgeVerts)`. -/
theorem IsPathOfSetsSystem.isCWellLinked_end_interfaces [Finite V] {G : SimpleGraph V} {L w c : ℕ}
    {clusters leftIface rightIface : Fin (L + 1) → Set V}
    {bridgeVerts : Fin L → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c) :
    IsCWellLinked G (pathOfSetsVerts clusters bridgeVerts)
      (leftIface 0 ∪ rightIface (Fin.last L)) (2 * (c + 1)) := by
  refine ⟨by omega, fun A B S hA hB hS hsep => ?_⟩
  set A₀ := A ∩ leftIface 0
  set A₁ := A ∩ rightIface (Fin.last L)
  set B₀ := B ∩ leftIface 0
  set B₁ := B ∩ rightIface (Fin.last L)
  have hA_card : A.ncard ≤ A₀.ncard + A₁.ncard := by
    have hsub : A ⊆ A₀ ∪ A₁ := fun x hx =>
      (hA hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hB_card : B.ncard ≤ B₀.ncard + B₁.ncard := by
    have hsub : B ⊆ B₀ ∪ B₁ := fun x hx =>
      (hB hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hsep_mono : ∀ {A' B' : Set V}, A' ⊆ A → B' ⊆ B →
      IsVertexSeparatorIn G (pathOfSetsVerts clusters bridgeVerts) A' B' S :=
    fun hA' hB' _ _ hu hv p => hsep (hA' hu) (hB' hv) p
  have hsame : ∀ (i : Fin (L + 1)) {A' B' : Set V},
      A' ⊆ A → B' ⊆ B →
      A' ⊆ leftIface i ∪ rightIface i →
      B' ⊆ leftIface i ∪ rightIface i →
      min A'.ncard B'.ncard ≤ (c + 1) * S.ncard := by
    intro i A' B' hA' hB' hAi hBi
    have hsep_i : IsVertexSeparatorIn G (clusters i) A' B' (S ∩ clusters i) := by
      have hpre :
          (Subtype.val : clusters i → V) ⁻¹' (S ∩ clusters i) =
          (Subtype.val : clusters i → V) ⁻¹' S := by
        ext ⟨x, hx⟩; simp
      unfold IsVertexSeparatorIn
      rw [hpre]
      exact isVertexSeparatorIn_subset (subset_pathOfSetsVerts_clusters clusters bridgeVerts i)
        (hsep_mono hA' hB')
    have hwl_i := h𝒮.2.2.2.2.2.2.2.1 i
    have h1 := hwl_i.2 A' B' (S ∩ clusters i) hAi hBi Set.inter_subset_right hsep_i
    have h2 : (S ∩ clusters i).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite S)
    exact h1.trans ((Nat.mul_le_mul_left c h2).trans (Nat.mul_le_mul_right _ (Nat.le_succ c)))
  have h00 : min A₀.ncard B₀.ncard ≤ (c + 1) * S.ncard :=
    hsame 0 Set.inter_subset_left Set.inter_subset_left
      (Set.inter_subset_right.trans Set.subset_union_left)
      (Set.inter_subset_right.trans Set.subset_union_left)
  have h11 : min A₁.ncard B₁.ncard ≤ (c + 1) * S.ncard :=
    hsame (Fin.last L) Set.inter_subset_left Set.inter_subset_left
      (Set.inter_subset_right.trans Set.subset_union_right)
      (Set.inter_subset_right.trans Set.subset_union_right)
  have h01 : min A₀.ncard B₁.ncard ≤ (c + 1) * S.ncard :=
    h𝒮.min_le_mul_separator_ends Set.inter_subset_right Set.inter_subset_right hS
      (hsep_mono Set.inter_subset_left Set.inter_subset_left)
  have h10 : min A₁.ncard B₀.ncard ≤ (c + 1) * S.ncard := by
    rw [min_comm]
    exact h𝒮.min_le_mul_separator_ends Set.inter_subset_right Set.inter_subset_right hS
      (isVertexSeparator_symm (hsep_mono Set.inter_subset_left Set.inter_subset_left))
  have hstep : ∀ {a b : ℕ}, A.ncard ≤ 2 * a → B.ncard ≤ 2 * b →
      min a b ≤ (c + 1) * S.ncard → min A.ncard B.ncard ≤ 2 * (c + 1) * S.ncard := by
    intro a b ha hb hmin
    calc min A.ncard B.ncard ≤ 2 * min a b := by omega
      _ ≤ 2 * ((c + 1) * S.ncard) := Nat.mul_le_mul_left 2 hmin
      _ = 2 * (c + 1) * S.ncard := by ring
  rcases le_total A₀.ncard A₁.ncard with hA01 | hA10 <;>
  rcases le_total B₀.ncard B₁.ncard with hB01 | hB10
  · exact hstep (by omega) (by omega) h11
  · exact hstep (by omega) (by omega) h10
  · exact hstep (by omega) (by omega) h01
  · exact hstep (by omega) (by omega) h00

/-- Sub-interval crossbar routing: for any two cluster indices `p ≤ q < L`, any
`A ⊆ leftIface ⟨p, _⟩` and `B ⊆ rightIface ⟨q, _⟩`, there exist `min A.ncard B.ncard / (c + 1)`
pairwise vertex-disjoint paths from `A` to `B` inside the induced subgraph on the sliced
sub-system. -/
theorem IsPathOfSetsSystem.hasVertexLinkage_between_clusters [Finite V] {G : SimpleGraph V}
    {L w c : ℕ} {clusters leftIface rightIface : Fin L → Set V}
    {bridgeVerts : Fin (L - 1) → Set V}
    (h𝒮 : IsPathOfSetsSystem G clusters leftIface rightIface bridgeVerts w c)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < L)
    {A B : Set V}
    (hA : A ⊆ leftIface ⟨p, by omega⟩)
    (hB : B ⊆ rightIface ⟨q, hq⟩) :
    let verts : Set V :=
      pathOfSetsVerts (fun i : Fin (q - p + 1) => clusters ⟨p + i.1, by omega⟩)
        (fun i : Fin (q - p) => bridgeVerts ⟨p + i.1, by omega⟩)
    HasVertexLinkage (G.induce verts)
      ((Subtype.val : verts → V) ⁻¹' A)
      ((Subtype.val : verts → V) ⁻¹' B)
      (min A.ncard B.ncard / (c + 1)) := by
  have hslice := h𝒮.slice p q hpq hq
  have hA' : A ⊆ leftIface ⟨p + (0 : Fin (q - p + 1)).1, by omega⟩ := by simpa using hA
  have hB' : B ⊆ rightIface ⟨p + (Fin.last (q - p)).1, by omega⟩ := by
    have hidx : p + (q - p) = q := by omega
    simpa [Fin.last, hidx] using hB
  exact hslice.hasVertexLinkage_ends hA' hB'

/-- Non-vacuity witness: the complete graph on `Fin 5` admits a length-`2`, width-`1`, factor-`1`
path-of-sets system with clusters `{0, 1}` and `{3, 4}`, disjoint interfaces `{0}, {1}` and
`{3}, {4}`, and bridge `{2}`. -/
example :
    let clusters : Fin 2 → Set (Fin 5) := fun i => if i = 0 then {0, 1} else {3, 4}
    let leftIface : Fin 2 → Set (Fin 5) := fun i => if i = 0 then {0} else {3}
    let rightIface : Fin 2 → Set (Fin 5) := fun i => if i = 0 then {1} else {4}
    let bridgeVerts : Fin 1 → Set (Fin 5) := fun _ => {2}
    IsPathOfSetsSystem (⊤ : SimpleGraph (Fin 5)) clusters leftIface rightIface bridgeVerts 1 1 := by
  dsimp only
  have htop_wl : ∀ C T : Set (Fin 5), T ⊆ C → IsCWellLinked (⊤ : SimpleGraph (Fin 5)) C T 1 := by
    intro C T hTC
    refine ⟨le_refl 1, fun A B S hA hB _ hsep => ?_⟩
    rw [one_mul]
    by_cases hAS : A ⊆ S
    · exact (min_le_left _ _).trans (Set.ncard_le_ncard hAS (Set.toFinite S))
    · obtain ⟨a, haA, haS⟩ := Set.not_subset.mp hAS
      have hBS : B ⊆ S := by
        intro b hbB
        by_contra hbS
        by_cases hab : a = b
        · subst hab
          obtain ⟨x, hx, hxS⟩ := @hsep ⟨a, hTC (hA haA)⟩ ⟨a, hTC (hA haA)⟩ haA hbB Walk.nil
          simp only [Walk.support_nil, List.mem_singleton] at hx
          subst hx
          exact haS hxS
        · have hadj : ((⊤ : SimpleGraph (Fin 5)).induce C).Adj ⟨a, hTC (hA haA)⟩
              ⟨b, hTC (hB hbB)⟩ := hab
          obtain ⟨x, hx, hxS⟩ := hsep haA hbB hadj.toWalk
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl
          · exact haS hxS
          · exact hbS hxS
      exact (min_le_right _ _).trans (Set.ncard_le_ncard hBS (Set.toFinite S))
  refine ⟨le_refl 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left]
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · intro i
    fin_cases i <;> exact htop_wl _ _ (fun x hx => by simp_all [or_comm])
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i j; fin_cases i; fin_cases j <;> simp
  · intro i
    fin_cases i
    dsimp only
    rw [hasVertexLinkage_iff_forall_isVertexSeparator]
    intro S' hS'
    have h1 : (1 : Fin 5) ∈ ({1} : Set (Fin 5)) ∪ {2} ∪ {3} := by simp
    have h3 : (3 : Fin 5) ∈ ({1} : Set (Fin 5)) ∪ {2} ∪ {3} := by simp
    have hadj : ((⊤ : SimpleGraph (Fin 5)).induce (({1} : Set (Fin 5)) ∪ {2} ∪ {3})).Adj
        ⟨1, h1⟩ ⟨3, h3⟩ := by
      change (1 : Fin 5) ≠ 3
      decide
    obtain ⟨x, -, hxS⟩ := hS' (show (1 : Fin 5) ∈ ({1} : Set (Fin 5)) by simp)
      (show (3 : Fin 5) ∈ ({3} : Set (Fin 5)) by simp) hadj.toWalk
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite S')).mpr ⟨x, hxS⟩)

end PaperLib.Combinatorics.GraphMinor.GridMinorFdn.PathOfSetsCrossbar
