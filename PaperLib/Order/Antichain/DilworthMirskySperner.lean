module

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Order.Chain.SymmetricChain
public import PaperLib.Order.UpperLower.Dilworth

import PaperLib.Order.UpperLower.InfiniteDilworth
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Dilworth, Mirsky, Hall–Kőnig, LYM, and Sperner Poset Duality

Unified development of finite and infinite poset duality theorems in
`PaperLib.Order.HigmanBourbakiDilworth`: Mirsky's chain-height vs. antichain-partition duality,
Perles's inductive proof of Dilworth's theorem and its compactness extension, Hall's Marriage and
Kőnig's Bipartite Matching theorems deduced from Dilworth, `lym_inequality_finset` and de Bruijn–
Tengbergen–Kruyswijk symmetric-chain decomposition of `Finset (Fin n)`, and concrete witnesses.
-/

public section

open scoped Finset

namespace PaperLib.Order.HigmanBourbakiDilworth

/-! ### 1. Mirsky's Chain-Height vs. Minimum Antichain-Partition Duality -/

section MirskyDefs

variable (P : Type*) [LE P]

/-- A finite family `𝒜` of finite subsets of `P` is an *antichain cover* of `P`. -/
def IsAntichainCover (𝒜 : Finset (Finset P)) : Prop :=
  (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P)) ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A

theorem isAntichainCover_def (𝒜 : Finset (Finset P)) : IsAntichainCover P 𝒜 =
    ((∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P)) ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A) := by rfl

@[grind =] theorem isAntichainCover_iff (𝒜 : Finset (Finset P)) : IsAntichainCover P 𝒜 ↔
    (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P)) ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A := by rfl

/-- A finite family `𝒜` of finite subsets of `P` is an *antichain partition* of `P`. -/
def IsAntichainPartition (𝒜 : Finset (Finset P)) : Prop :=
  (∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
    (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A

theorem isAntichainPartition_def (𝒜 : Finset (Finset P)) : IsAntichainPartition P 𝒜 =
    ((∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
      (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A) := by rfl

@[grind =] theorem isAntichainPartition_iff (𝒜 : Finset (Finset P)) :
    IsAntichainPartition P 𝒜 ↔ (∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
      (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A := by rfl

/-- `P` admits an antichain partition of cardinality at most `k`. -/
def HasAntichainPartition (k : ℕ) : Prop :=
  ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainPartition P 𝒜

theorem hasAntichainPartition_def (k : ℕ) : HasAntichainPartition P k =
    ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainPartition P 𝒜 := by rfl

@[grind =] theorem hasAntichainPartition_iff (k : ℕ) : HasAntichainPartition P k ↔
    ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainPartition P 𝒜 := by rfl

/-- The minimum cardinality of a finite antichain cover of `P` (defaulting to `0` via `sInf ∅`
when no finite antichain cover exists, e.g. on infinite `P`). -/
noncomputable def minAntichainCover : ℕ :=
  sInf {k : ℕ | ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainCover P 𝒜}

theorem minAntichainCover_def : minAntichainCover P =
    sInf {k : ℕ | ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainCover P 𝒜} := by rfl

/-- The maximum cardinality of a finite chain in a finite type `P` equipped with `≤`. -/
noncomputable def maxChainCard [Fintype P] : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = m}

theorem maxChainCard_def [Fintype P] : maxChainCard P = sSup {m : ℕ | m ≤ Fintype.card P ∧
    ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = m} := by rfl

end MirskyDefs

section MirskyAPI

variable {P Q : Type*} [LE P] [LE Q]

/-- Every antichain partition is an antichain cover. -/
theorem IsAntichainPartition.isAntichainCover {𝒜 : Finset (Finset P)}
    (h : IsAntichainPartition P 𝒜) : IsAntichainCover P 𝒜 := ⟨fun A hA ↦ (h.1 A hA).2, h.2.2⟩

/-- In an antichain partition of `P`, every element belongs to a unique block. -/
theorem IsAntichainPartition.exists_unique_mem {𝒜 : Finset (Finset P)}
    (h : IsAntichainPartition P 𝒜) (x : P) : ∃! A : Finset P, A ∈ 𝒜 ∧ x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := h.2.2 x
  exact ⟨A, ⟨hA, hxA⟩, fun B ⟨hB, hxB⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (h.2.1 hB hA hne) hxB hxA⟩

/-- `HasAntichainPartition` is monotone in the cardinality bound. -/
theorem HasAntichainPartition.mono {k m : ℕ} (h : HasAntichainPartition P k) (hkm : k ≤ m) :
    HasAntichainPartition P m := ⟨h.choose, h.choose_spec.1.trans hkm, h.choose_spec.2⟩

private lemma antichainCover_refine_step :
    ∀ (𝒜 : Finset (Finset P)), (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P)) →
      ∃ ℬ : Finset (Finset P), ℬ.card ≤ 𝒜.card ∧
        (∀ B ∈ ℬ, B.Nonempty ∧ IsAntichain (· ≤ ·) (B : Set P)) ∧
        (ℬ : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x, (∃ A ∈ 𝒜, x ∈ A) → ∃ B ∈ ℬ, x ∈ B := by
  classical
  intro 𝒜; induction 𝒜 using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨∅, le_rfl, by simp, by simp, fun _ ⟨_, hA, _⟩ ↦ by simp at hA⟩
  | @insert A 𝒜 ha ih =>
    intro h𝒜; obtain ⟨ℬ, hc, hm, hd, hcov⟩ := ih fun B hB ↦ h𝒜 B (Finset.mem_insert_of_mem hB)
    let A' := A \ ℬ.biUnion id
    have hAa : IsAntichain (· ≤ ·) (A' : Set P) := fun x hx y hy ↦
      h𝒜 A (Finset.mem_insert_self A 𝒜) (Finset.sdiff_subset hx) (Finset.sdiff_subset hy)
    have hAd : ∀ B ∈ ℬ, Disjoint A' B := fun B hB ↦ Finset.disjoint_left.mpr fun x hx hxB ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩)
    rcases A'.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
    · refine ⟨ℬ, hc.trans (by rw [Finset.card_insert_of_notMem ha]; exact Nat.le_succ _),
        hm, hd, fun x ⟨C, hC, hxC⟩ ↦ (Finset.mem_insert.mp hC).elim (fun e ↦ by
          subst e; by_contra hxℬ; exact Finset.notMem_empty x <| hE ▸ Finset.mem_sdiff.mpr
            ⟨hxC, fun hu ↦ let ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hu; hxℬ ⟨B, hB, hxB⟩⟩)
          (fun hC' ↦ hcov x ⟨C, hC', hxC⟩)⟩
    · have hnot : A' ∉ ℬ := fun h ↦ Finset.disjoint_left.mp (hAd A' h) hx₀ hx₀
      refine ⟨insert A' ℬ, ?_,
        fun B hB ↦ (Finset.mem_insert.mp hB).elim (fun h ↦ h ▸ ⟨⟨x₀, hx₀⟩, hAa⟩) (hm B), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem ha]
        exact Nat.succ_le_succ hc
      · rw [Finset.coe_insert]; exact hd.insert fun B hB _ ↦ hAd B hB
      · intro x ⟨C, hC, hxC⟩; rcases Finset.mem_insert.mp hC with rfl | hC'
        · by_cases hxℬ : ∃ B ∈ ℬ, x ∈ B
          · obtain ⟨B, hB, hxB⟩ := hxℬ; exact ⟨B, Finset.mem_insert_of_mem hB, hxB⟩
          · exact ⟨A', Finset.mem_insert_self A' ℬ, Finset.mem_sdiff.mpr ⟨hxC, fun hu ↦
              let ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hu; hxℬ ⟨B, hB, hxB⟩⟩⟩
        · obtain ⟨B, hB, hxB⟩ := hcov x ⟨C, hC', hxC⟩; exact ⟨B, Finset.mem_insert_of_mem hB, hxB⟩

/-- Every antichain cover refines to an antichain partition of at most the same cardinality. -/
theorem IsAntichainCover.exists_isAntichainPartition {𝒜 : Finset (Finset P)}
    (h𝒜 : IsAntichainCover P 𝒜) :
    ∃ ℬ : Finset (Finset P), ℬ.card ≤ 𝒜.card ∧ IsAntichainPartition P ℬ := by
  classical
  obtain ⟨ℬ, hc, hm, hd, hcov⟩ := antichainCover_refine_step 𝒜 h𝒜.1
  exact ⟨ℬ, hc, hm, hd, fun x ↦ hcov x (h𝒜.2 x)⟩

/-- `HasAntichainPartition P k` holds iff `P` admits an antichain cover of size `≤ k`. -/
theorem hasAntichainPartition_iff_exists_antichainCover (P : Type*) [LE P] (k : ℕ) :
    HasAntichainPartition P k ↔ ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainCover P 𝒜 :=
  ⟨fun ⟨𝒜, hc, hp⟩ ↦ ⟨𝒜, hc, hp.isAntichainCover⟩, fun ⟨_, hc, hcov⟩ ↦
    let ⟨ℬ, hle, hp⟩ := hcov.exists_isAntichainPartition; ⟨ℬ, hle.trans hc, hp⟩⟩

private lemma hasAntichainPartition_of_orderIso (e : P ≃o Q) {k : ℕ}
    (h : HasAntichainPartition P k) : HasAntichainPartition Q k := by
  classical
  obtain ⟨𝒜, hcard, hmem, hdisj, hcov⟩ := h
  refine ⟨𝒜.image (Finset.image e), Finset.card_image_le.trans hcard, ?_, ?_, ?_⟩
  · intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨(hmem A hA).1.image e, fun _ hx _ hy hne hle ↦ ?_⟩
    rw [Finset.coe_image] at hx hy; obtain ⟨x, hxA, rfl⟩ := hx; obtain ⟨y, hyA, rfl⟩ := hy
    exact (hmem A hA).2 hxA hyA (fun h ↦ hne (congrArg e h)) (e.le_iff_le.mp hle)
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁; obtain ⟨A₂, hA₂, rfl⟩ :=
      Finset.mem_image.mp hB₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hz₂
    exact Finset.disjoint_left.mp (hdisj hA₁ hA₂ fun h ↦ hne (congrArg (Finset.image e) h))
      hx (e.injective hyx ▸ hy)
  · intro y; obtain ⟨A, hA, hyA⟩ := hcov (e.symm y)
    exact ⟨A.image e, Finset.mem_image_of_mem _ hA,
      Finset.mem_image.mpr ⟨e.symm y, hyA, e.apply_symm_apply y⟩⟩

/-- Order-isomorphism invariance of `HasAntichainPartition`. -/
theorem hasAntichainPartition_iff_of_orderIso (e : P ≃o Q) (k : ℕ) :
    HasAntichainPartition P k ↔ HasAntichainPartition Q k :=
  ⟨hasAntichainPartition_of_orderIso e, hasAntichainPartition_of_orderIso e.symm⟩

/-- Order-isomorphism invariance of `minAntichainCover`. -/
theorem minAntichainCover_eq_of_orderIso (e : P ≃o Q) :
    minAntichainCover P = minAntichainCover Q := by
  have heq : {k : ℕ | ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainCover P 𝒜} =
      {k : ℕ | ∃ 𝒜 : Finset (Finset Q), 𝒜.card ≤ k ∧ IsAntichainCover Q 𝒜} := by
    ext k; simp only [Set.mem_ofPred_eq, ← hasAntichainPartition_iff_exists_antichainCover]
    exact hasAntichainPartition_iff_of_orderIso e k
  rw [minAntichainCover_def, minAntichainCover_def, heq]

private lemma isChain_image_orderIso {A B : Type*} [LE A] [LE B] [DecidableEq B] (f : A ≃o B)
    {C : Finset A} (hC : IsChain (· ≤ ·) (C : Set A)) :
    IsChain (· ≤ ·) ((C.image f : Finset B) : Set B) := by
  rw [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact (hC hx hy fun h ↦ hne (congrArg f h)).imp f.le_iff_le.mpr f.le_iff_le.mpr

/-- Order-isomorphism invariance of `maxChainCard`. -/
theorem maxChainCard_eq_of_orderIso [Fintype P] [Fintype Q] (e : P ≃o Q) :
    maxChainCard P = maxChainCard Q := by
  classical
  have heq : {m : ℕ | m ≤ Fintype.card P ∧
        ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = m} =
      {m : ℕ | m ≤ Fintype.card Q ∧
        ∃ C : Finset Q, IsChain (· ≤ ·) (C : Set Q) ∧ C.card = m} := by
    ext m; simp only [Set.mem_ofPred_eq, Fintype.card_congr e.toEquiv]
    exact ⟨fun ⟨hm, C, hC, hc⟩ ↦ ⟨hm, C.image e, isChain_image_orderIso e hC,
        (Finset.card_image_of_injective C e.injective).trans hc⟩,
      fun ⟨hm, C, hC, hc⟩ ↦ ⟨hm, C.image e.symm, isChain_image_orderIso e.symm hC,
        (Finset.card_image_of_injective C e.symm.injective).trans hc⟩⟩
  rw [maxChainCard_def, maxChainCard_def, heq]

end MirskyAPI

section MirskyWeakDuality

/-- **Weak Mirsky duality on subsets**: any chain `C ⊆ s` covered by an antichain family `𝒜`
has cardinality at most `𝒜.card`. -/
theorem card_le_card_of_subset_antichain_cover {P : Type*} [PartialOrder P] {C s : Finset P}
    {𝒜 : Finset (Finset P)} (hCs : C ⊆ s) (hC : IsChain (· ≤ ·) (C : Set P))
    (h𝒜_anti : ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P))
    (h𝒜_cov : ∀ x ∈ s, ∃ A ∈ 𝒜, x ∈ A) : C.card ≤ 𝒜.card := by
  classical
  have hmap : ∀ x : P, x ∈ C → ∃ A ∈ 𝒜, x ∈ A := fun x hx ↦ h𝒜_cov x (hCs hx)
  let f : P → Finset P := fun x ↦ if hx : x ∈ C then (hmap x hx).choose else ∅
  have hfsp : ∀ x ∈ C, f x ∈ 𝒜 ∧ x ∈ f x :=
    fun x hx ↦ by simp only [f, dite_eq_left hx]; exact (hmap x hx).choose_spec
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ (hfsp x hx).1) fun x hx y hy hxy ↦ by_contra
    fun hne ↦ (hC.total hx hy).elim
      (h𝒜_anti (f y) (hfsp y hy).1 (hxy ▸ (hfsp x hx).2) (hfsp y hy).2 hne)
      (h𝒜_anti (f y) (hfsp y hy).1 (hfsp y hy).2 (hxy ▸ (hfsp x hx).2) (Ne.symm hne))

/-- **Weak Mirsky duality**: `C.card ≤ 𝒜.card` for any chain `C` and antichain cover `𝒜`. -/
theorem card_le_card_of_isAntichainCover {P : Type*} [PartialOrder P] {C : Finset P}
    {𝒜 : Finset (Finset P)} (hC : IsChain (· ≤ ·) (C : Set P)) (h𝒜 : IsAntichainCover P 𝒜) :
    C.card ≤ 𝒜.card :=
  card_le_card_of_subset_antichain_cover (Finset.Subset.refl C) hC h𝒜.1 fun x _ ↦ h𝒜.2 x

private lemma maxChainCard_set_nonempty (P : Type*) [LE P] [Fintype P] :
    {m : ℕ | m ≤ Fintype.card P ∧
      ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = m}.Nonempty :=
  ⟨0, Nat.zero_le _, ∅, by simp, rfl⟩

private lemma maxChainCard_set_bddAbove (P : Type*) [LE P] [Fintype P] :
    BddAbove {m : ℕ | m ≤ Fintype.card P ∧
      ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = m} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

/-- Every chain `C : Finset P` has cardinality at most `maxChainCard P`. -/
theorem card_le_maxChainCard {P : Type*} [LE P] [Fintype P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) : C.card ≤ maxChainCard P :=
  le_csSup (maxChainCard_set_bddAbove P) ⟨C.card_le_univ, C, hC, rfl⟩

/-- Every finite partial order admits a chain achieving `maxChainCard P`. -/
theorem exists_isChain_card_eq_maxChainCard (P : Type*) [LE P] [Fintype P] :
    ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = maxChainCard P :=
  let ⟨_, C, hC, hc⟩ := Nat.sSup_mem (maxChainCard_set_nonempty P) (maxChainCard_set_bddAbove P)
  ⟨C, hC, hc⟩

/-- Weak duality: `maxChainCard P ≤ minAntichainCover P` for any finite partial order `P`. -/
theorem maxChainCard_le_minAntichainCover (P : Type*) [PartialOrder P] [Fintype P] :
    maxChainCard P ≤ minAntichainCover P := by
  have hne : {k : ℕ | ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧ IsAntichainCover P 𝒜}.Nonempty :=
    ⟨Fintype.card P, Finset.univ.map ⟨singleton, Finset.singleton_injective⟩, by simp,
      fun A hA ↦ let ⟨x, _, h⟩ := Finset.mem_map.mp hA; h ▸ by simp,
      fun x ↦ ⟨{x}, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_singleton_self x⟩⟩
  obtain ⟨𝒜, hcard, h𝒜⟩ := Nat.sInf_mem hne
  obtain ⟨C, hC, hCcard⟩ := exists_isChain_card_eq_maxChainCard P
  exact hCcard ▸ (card_le_card_of_isAntichainCover hC h𝒜).trans hcard

end MirskyWeakDuality

section MirskyTheorem

/-- **Mirsky's theorem (finite-subset explicit inductive peeling form)**: if every chain
`C ⊆ s` in a partial order `P` has cardinality at most `h`, then `s` can be partitioned into at
most `h` nonempty pairwise-disjoint antichains by peeling minimal elements. -/
theorem exists_antichain_partition_of_forall_chain_le {P : Type*} [PartialOrder P]
    [DecidableEq P] (s : Finset P) {h : ℕ}
    (hh : ∀ C : Finset P, C ⊆ s → IsChain (· ≤ ·) (C : Set P) → C.card ≤ h) :
    ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ h ∧
      (∀ A ∈ 𝒜, A.Nonempty ∧ A ⊆ s ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
      (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ 𝒜.biUnion id = s := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s h with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Nat.zero_le h, by simp, by simp, by simp⟩
    obtain ⟨m₀, hm₀⟩ := s.exists_minimal hs
    have hpos : 1 ≤ h := by
      simpa using hh {m₀} (Finset.singleton_subset_iff.mpr hm₀.prop) (by simp)
    let M := s.filter (fun x ↦ ∀ y ∈ s, y ≤ x → y = x)
    have hMs : M ⊆ s := Finset.filter_subset _ _
    have hm₀M : m₀ ∈ M := Finset.mem_filter.mpr ⟨hm₀.prop, fun y hy hle ↦ hm₀.eq_of_le hy hle⟩
    have hMa : IsAntichain (· ≤ ·) (M : Set P) :=
      fun x hx y hy hne hle ↦ hne ((Finset.mem_filter.mp hy).2 x (hMs hx) hle)
    let s' := s \ M
    have hs'_lt : s'.card < n := hn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
      (Finset.mem_sdiff.mp (hsub (hMs hm₀M))).2 hm₀M⟩
    have hs'_bound : ∀ C : Finset P, C ⊆ s' → IsChain (· ≤ ·) (C : Set P) → C.card ≤ h - 1 := by
      intro C hCs' hC; rcases C.eq_empty_or_nonempty with rfl | hCne; · simp
      obtain ⟨c₀, hc₀⟩ := C.exists_minimal hCne
      have hc₀_l : ∀ y ∈ C, c₀ ≤ y := fun y hy ↦ (eq_or_ne c₀ y).elim (fun e ↦ e ▸ le_rfl)
        fun hne ↦ (hC hc₀.prop hy hne).elim id fun hyc ↦ (hc₀.eq_of_le hy hyc).symm.le
      have hc₀_s' := Finset.mem_sdiff.mp (hCs' hc₀.prop)
      obtain ⟨b, hbs, hbc₀⟩ : ∃ b ∈ s, b < c₀ := by
        by_contra hnone; push Not at hnone; apply hc₀_s'.2
        exact Finset.mem_filter.mpr ⟨hc₀_s'.1, fun y hy hle ↦ by_contra fun hyne ↦
          hnone y hy (lt_of_le_of_ne hle hyne)⟩
      have hb_not_C : b ∉ C := fun hbC ↦ not_lt_of_ge (hc₀_l b hbC) hbc₀
      have hC'_ch : IsChain (· ≤ ·) ((insert b C : Finset P) : Set P) := fun x hx y hy hxy ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
        · exact absurd rfl hxy
        · exact Or.inl (hbc₀.le.trans (hc₀_l y hyC))
        · exact Or.inr (hbc₀.le.trans (hc₀_l x hxC))
        · exact hC hxC hyC hxy
      have hle := hh (insert b C)
        (Finset.insert_subset hbs (hCs'.trans Finset.sdiff_subset)) hC'_ch
      rw [Finset.card_insert_of_notMem hb_not_C] at hle; omega
    obtain ⟨𝒜', h𝒜'_c, h𝒜'_m, h𝒜'_d, h𝒜'_u⟩ := ih s'.card hs'_lt s' hs'_bound rfl
    have hMn : M ∉ 𝒜' := fun hMm ↦ (Finset.mem_sdiff.mp ((h𝒜'_m M hMm).2.1 hm₀M)).2 hm₀M
    refine ⟨insert M 𝒜', by rw [Finset.card_insert_of_notMem hMn]; omega, fun A hA ↦
        (Finset.mem_insert.mp hA).elim (fun h ↦ h ▸ ⟨⟨m₀, hm₀M⟩, hMs, hMa⟩) fun hA' ↦
          ⟨(h𝒜'_m A hA').1, (h𝒜'_m A hA').2.1.trans Finset.sdiff_subset, (h𝒜'_m A hA').2.2⟩,
      ?_, by rw [Finset.biUnion_insert, id_eq, h𝒜'_u, Finset.union_sdiff_of_subset hMs]⟩
    rw [Finset.coe_insert]; exact h𝒜'_d.insert fun A hA _ ↦ Finset.disjoint_left.mpr
      fun x hxM hxA ↦ (Finset.mem_sdiff.mp ((h𝒜'_m A hA).2.1 hxA)).2 hxM

section MirskyGlobal

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- Every finite partial order admits an antichain partition of size `maxChainCard P`. -/
theorem exists_antichain_partition_card_eq_maxChainCard :
    ∃ 𝒜 : Finset (Finset P), 𝒜.card = maxChainCard P ∧ IsAntichainPartition P 𝒜 := by
  classical
  obtain ⟨𝒜, hcard, hmem, hdisj, hunion⟩ :=
    exists_antichain_partition_of_forall_chain_le (Finset.univ : Finset P)
      (fun C _ hC ↦ card_le_maxChainCard hC)
  have hpart : IsAntichainPartition P 𝒜 := ⟨fun A hA ↦ ⟨(hmem A hA).1, (hmem A hA).2.2⟩,
    hdisj, fun x ↦ Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ x)⟩
  obtain ⟨C, hC, hCcard⟩ := exists_isChain_card_eq_maxChainCard P
  exact ⟨𝒜, le_antisymm hcard
    (hCcard ▸ card_le_card_of_isAntichainCover hC hpart.isAntichainCover), hpart⟩

/-- `HasAntichainPartition P k` holds if and only if `maxChainCard P ≤ k`. -/
theorem hasAntichainPartition_iff_maxChainCard_le (k : ℕ) :
    HasAntichainPartition P k ↔ maxChainCard P ≤ k := by
  refine ⟨fun ⟨𝒜, hcard, hpart⟩ ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨C, hC, hCcard⟩ := exists_isChain_card_eq_maxChainCard P
    exact (hCcard ▸ card_le_card_of_isAntichainCover hC hpart.isAntichainCover).trans hcard
  · obtain ⟨𝒜, hcard, hpart⟩ := exists_antichain_partition_card_eq_maxChainCard P
    exact ⟨𝒜, hcard ▸ hk, hpart⟩

/-- **Mirsky's theorem (min–max duality)**: in any finite partial order `P`, the maximum
cardinality of a chain equals the minimum cardinality of an antichain cover. -/
theorem mirsky_height_eq_minAntichainCover : maxChainCard P = minAntichainCover P := by
  refine le_antisymm (maxChainCard_le_minAntichainCover P) ?_
  obtain ⟨𝒜, hcard, hpart⟩ := exists_antichain_partition_card_eq_maxChainCard P
  rw [minAntichainCover_def]; exact Nat.sInf_le ⟨𝒜, hcard.le, hpart.isAntichainCover⟩

end MirskyGlobal

end MirskyTheorem

/-! ### 2. Dilworth's Theorem: Perles's Inductive Proof, Width Duality & Compactness -/

section DilworthPerles

private lemma card_le_card_of_subset_chains {P : Type*} [PartialOrder P] {A s : Finset P}
    {𝒞 : Finset (Finset P)} (hAs : A ⊆ s) (hA : IsAntichain (· ≤ ·) (A : Set P))
    (h𝒞_ch : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) (h𝒞_cov : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C) :
    A.card ≤ 𝒞.card := by
  classical
  have hmap : ∀ a : P, a ∈ A → ∃ C ∈ 𝒞, a ∈ C := fun a ha ↦ h𝒞_cov a (hAs ha)
  let f : P → Finset P := fun a ↦ if ha : a ∈ A then (hmap a ha).choose else ∅
  have hfm : ∀ a ∈ A, f a ∈ 𝒞 :=
    fun a ha ↦ by simp only [f, dite_eq_left ha]; exact (hmap a ha).choose_spec.1
  have hfa : ∀ a ∈ A, a ∈ f a :=
    fun a ha ↦ by simp only [f, dite_eq_left ha]; exact (hmap a ha).choose_spec.2
  refine Finset.card_le_card_of_injOn f (fun a ha ↦ hfm a ha) fun a ha b hb hab ↦ by_contra
    fun hne ↦ ((h𝒞_ch (f b) (hfm b hb)).total (hab ▸ hfa a ha) (hfa b hb)).elim
      (hA ha hb hne) (hA hb ha (fun h ↦ hne h.symm))

private lemma chain_meet_max_antichain_unique {P : Type*} [PartialOrder P] {A C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    ∀ a₁ ∈ A, a₁ ∈ C → ∀ a₂ ∈ A, a₂ ∈ C → a₁ = a₂ := fun a₁ _ h₁C a₂ _ h₂C ↦
  by_contra fun hne ↦ (hC.total h₁C h₂C).elim (hA ‹_› ‹_› hne) (hA ‹_› ‹_› (fun h ↦ hne h.symm))

private lemma perles_nonextremal_split_aux {P : Type*} [PartialOrder P] [DecidableEq P]
    {s A M N sP sM : Finset P} {w : ℕ}
    (hw : ∀ B : Finset P, B ⊆ s → IsAntichain (· ≤ ·) (B : Set P) → B.card ≤ w)
    (hAs : A ⊆ s) (hAa : IsAntichain (· ≤ ·) (A : Set P)) (hAc : A.card = w)
    (hM : ∀ x, x ∈ M ↔ x ∈ s ∧ ∀ y ∈ s, x ≤ y → y = x)
    (hN : ∀ x, x ∈ N ↔ x ∈ s ∧ ∀ y ∈ s, y ≤ x → y = x)
    (hsP : ∀ x, x ∈ sP ↔ x ∈ s ∧ ∃ a ∈ A, a ≤ x)
    (hsM : ∀ x, x ∈ sM ↔ x ∈ s ∧ ∃ a ∈ A, x ≤ a) (hAneM : A ≠ M) (hAneN : A ≠ N) :
    sP.card < s.card ∧ sM.card < s.card ∧ sP ∪ sM = s ∧ sP ∩ sM = A := by
  classical
  have hMs : M ⊆ s := fun x hx ↦ ((hM x).mp hx).1
  have hNs : N ⊆ s := fun x hx ↦ ((hN x).mp hx).1
  have hMa : IsAntichain (· ≤ ·) (M : Set P) :=
    fun x hx y hy hne hle ↦ hne (((hM x).mp hx).2 y (hMs hy) hle).symm
  have hNa : IsAntichain (· ≤ ·) (N : Set P) :=
    fun x hx y hy hne hle ↦ hne (((hN y).mp hy).2 x (hNs hx) hle)
  obtain ⟨a₁, ha₁A, ha₁M⟩ := Finset.not_subset.mp fun hsub ↦
    hAneM (Finset.eq_of_subset_of_card_le hsub (hAc.symm ▸ hw M hMs hMa))
  obtain ⟨a₂, ha₂A, ha₂N⟩ := Finset.not_subset.mp fun hsub ↦
    hAneN (Finset.eq_of_subset_of_card_le hsub (hAc.symm ▸ hw N hNs hNa))
  obtain ⟨y, hys, ha₁y⟩ : ∃ y ∈ s, a₁ < y := by_contra fun hn ↦ by
    push Not at hn; exact ha₁M <| (hM a₁).mpr ⟨hAs ha₁A, fun u hus hle ↦
      by_contra fun hu ↦ hn u hus (lt_of_le_of_ne hle (fun h ↦ hu h.symm))⟩
  obtain ⟨z, hzs, hza₂⟩ : ∃ z ∈ s, z < a₂ := by_contra fun hn ↦ by
    push Not at hn; exact ha₂N <| (hN a₂).mpr ⟨hAs ha₂A, fun u hus hle ↦
      by_contra fun hu ↦ hn u hus (lt_of_le_of_ne hle hu)⟩
  have hsPs : sP ⊆ s := fun x hx ↦ ((hsP x).mp hx).1
  have hsMs : sM ⊆ s := fun x hx ↦ ((hsM x).mp hx).1
  have hznP : z ∉ sP := fun hz ↦ let ⟨_, a, haA, haz⟩ := (hsP z).mp hz
    let hlt := lt_of_le_of_lt haz hza₂; hAa haA ha₂A hlt.ne hlt.le
  have hynM : y ∉ sM := fun hy ↦ let ⟨_, a, haA, hya⟩ := (hsM y).mp hy
    let hlt := lt_of_lt_of_le ha₁y hya; hAa ha₁A haA hlt.ne hlt.le
  have hAp : A ⊆ sP := fun a ha ↦ (hsP a).mpr ⟨hAs ha, a, ha, le_rfl⟩
  have hAm : A ⊆ sM := fun a ha ↦ (hsM a).mpr ⟨hAs ha, a, ha, le_rfl⟩
  refine ⟨Finset.card_lt_card ⟨hsPs, fun h ↦ hznP (h hzs)⟩,
    Finset.card_lt_card ⟨hsMs, fun h ↦ hynM (h hys)⟩, ?_, ?_⟩
  · refine Finset.Subset.antisymm (Finset.union_subset hsPs hsMs) fun x hxs ↦ ?_
    by_cases hxp : x ∈ sP; · exact Finset.mem_union_left _ hxp
    by_cases hxm : x ∈ sM; · exact Finset.mem_union_right _ hxm
    have hanti' : IsAntichain (· ≤ ·) ((insert x A : Finset P) : Set P) := fun u hu v hv huv
      hle ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · exact huv rfl
      · exact hxm ((hsM u).mpr ⟨hxs, v, hvA, hle⟩)
      · exact hxp ((hsP v).mpr ⟨hxs, u, huA, hle⟩)
      · exact hAa huA hvA huv hle
    have hle_w := hw (insert x A) (Finset.insert_subset hxs hAs) hanti'
    rw [Finset.card_insert_of_notMem (fun hx ↦ hxp (hAp hx)), hAc] at hle_w; omega
  · refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.subset_inter hAp hAm)
    obtain ⟨hxp, hxm⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, a, haA, hax⟩ := (hsP x).mp hxp; obtain ⟨_, b, hbA, hxb⟩ := (hsM x).mp hxm
    exact (le_antisymm ((by_contra fun hne ↦ hAa haA hbA hne (hax.trans hxb) : a = b) ▸ hxb)
      hax) ▸ haA

private lemma perles_glue_partitions {P : Type*} [PartialOrder P] [DecidableEq P]
    {s A sP sM : Finset P} {w : ℕ}
    (hAs : A ⊆ s) (hAa : IsAntichain (· ≤ ·) (A : Set P)) (hAc : A.card = w)
    (hsP : ∀ x, x ∈ sP ↔ x ∈ s ∧ ∃ a ∈ A, a ≤ x)
    (hsM : ∀ x, x ∈ sM ↔ x ∈ s ∧ ∃ a ∈ A, x ≤ a) (hs_union : sP ∪ sM = s) (hs_inter : sP ∩ sM = A)
    {𝒞₁ 𝒞₂ : Finset (Finset P)}
    (h𝒞₁_le : 𝒞₁.card ≤ w) (h𝒞₁_m : ∀ C ∈ 𝒞₁, C.Nonempty ∧ C ⊆ sP ∧ IsChain (· ≤ ·) (C : Set P))
    (h𝒞₁_d : (𝒞₁ : Set (Finset P)).PairwiseDisjoint id) (h𝒞₁_u : 𝒞₁.biUnion id = sP)
    (h𝒞₂_le : 𝒞₂.card ≤ w) (h𝒞₂_m : ∀ D ∈ 𝒞₂, D.Nonempty ∧ D ⊆ sM ∧ IsChain (· ≤ ·) (D : Set P))
    (h𝒞₂_d : (𝒞₂ : Set (Finset P)).PairwiseDisjoint id) (h𝒞₂_u : 𝒞₂.biUnion id = sM) :
    ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ w ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
      (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ 𝒞.biUnion id = s := by
  classical
  have hsPs : sP ⊆ s := fun x hx ↦ ((hsP x).mp hx).1
  have hsMs : sM ⊆ s := fun x hx ↦ ((hsM x).mp hx).1
  have hAp : A ⊆ sP := fun a ha ↦ (hsP a).mpr ⟨hAs ha, a, ha, le_rfl⟩
  have hAm : A ⊆ sM := fun a ha ↦ (hsM a).mpr ⟨hAs ha, a, ha, le_rfl⟩
  have hcov : ∀ {U : Finset P} {𝒞₀ : Finset (Finset P)},
      𝒞₀.biUnion id = U → ∀ x ∈ U, ∃ C ∈ 𝒞₀, x ∈ C :=
    fun hu x hx ↦ Finset.mem_biUnion.mp (hu.symm ▸ hx)
  have h1cov := hcov h𝒞₁_u; have h2cov := hcov h𝒞₂_u
  have h1c : 𝒞₁.card = w := le_antisymm h𝒞₁_le
    (hAc ▸ card_le_card_of_subset_chains hAp hAa (fun C hC ↦ (h𝒞₁_m C hC).2.2) h1cov)
  have h2c : 𝒞₂.card = w := le_antisymm h𝒞₂_le
    (hAc ▸ card_le_card_of_subset_chains hAm hAa (fun D hD ↦ (h𝒞₂_m D hD).2.2) h2cov)
  let Cf : P → Finset P := fun a ↦ if ha : a ∈ A then (h1cov a (hAp ha)).choose else ∅
  let Df : P → Finset P := fun a ↦ if ha : a ∈ A then (h2cov a (hAm ha)).choose else ∅
  have hCsp : ∀ a ∈ A, Cf a ∈ 𝒞₁ ∧ a ∈ Cf a :=
    fun a ha ↦ by simp only [Cf, dite_eq_left ha]; exact (h1cov a (hAp ha)).choose_spec
  have hDsp : ∀ a ∈ A, Df a ∈ 𝒞₂ ∧ a ∈ Df a :=
    fun a ha ↦ by simp only [Df, dite_eq_left ha]; exact (h2cov a (hAm ha)).choose_spec
  have hCi : Set.InjOn Cf (A : Set P) := fun a₁ h₁ a₂ h₂ eq ↦ chain_meet_max_antichain_unique
    (h𝒞₁_m _ (hCsp a₁ h₁).1).2.2 hAa a₁ h₁ (hCsp a₁ h₁).2 a₂ h₂ (eq ▸ (hCsp a₂ h₂).2)
  have hDi : Set.InjOn Df (A : Set P) := fun a₁ h₁ a₂ h₂ eq ↦ chain_meet_max_antichain_unique
    (h𝒞₂_m _ (hDsp a₁ h₁).1).2.2 hAa a₁ h₁ (hDsp a₁ h₁).2 a₂ h₂ (eq ▸ (hDsp a₂ h₂).2)
  have hsurj : ∀ {𝒞₀ : Finset (Finset P)} {f : P → Finset P},
      (∀ a ∈ A, f a ∈ 𝒞₀) → Set.InjOn f (A : Set P) → 𝒞₀.card = w →
      ∀ C ∈ 𝒞₀, ∃ a ∈ A, f a = C := fun hm hi hc C hC ↦ Finset.mem_image.mp <|
    (Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hm)
      (by rw [Finset.card_image_of_injOn hi, hAc, hc])).symm ▸ hC
  have hCs := hsurj (fun a h ↦ (hCsp a h).1) hCi h1c
  have hDs := hsurj (fun a h ↦ (hDsp a h).1) hDi h2c
  have hCl : ∀ a ∈ A, ∀ x ∈ Cf a, a ≤ x := fun a ha x hxC ↦ by
    obtain ⟨_, a', ha'A, ha'x⟩ := (hsP x).mp ((h𝒞₁_m _ (hCsp a ha).1).2.1 hxC)
    exact ((h𝒞₁_m _ (hCsp a ha).1).2.2.total (hCsp a ha).2 hxC).elim id fun hxa ↦
      (by_contra fun hne ↦ hAa ha'A ha hne (ha'x.trans hxa) : a' = a) ▸ ha'x
  have hDg : ∀ a ∈ A, ∀ x ∈ Df a, x ≤ a := fun a ha x hxD ↦ by
    obtain ⟨_, a', ha'A, hxa'⟩ := (hsM x).mp ((h𝒞₂_m _ (hDsp a ha).1).2.1 hxD)
    exact ((h𝒞₂_m _ (hDsp a ha).1).2.2.total hxD (hDsp a ha).2).elim id fun hax ↦
      (by_contra fun hne ↦ hAa ha ha'A (fun h ↦ hne h.symm) (hax.trans hxa') : a' = a) ▸ hxa'
  have hcross : ∀ {x a₁ a₂}, a₁ ∈ A → a₂ ∈ A → x ∈ Df a₁ → x ∈ Cf a₂ → a₁ = a₂ :=
    fun {x a₁ a₂} h₁ h₂ hxD hxC ↦
      have hxA : x ∈ A := hs_inter ▸ Finset.mem_inter.mpr
        ⟨(h𝒞₁_m _ (hCsp a₂ h₂).1).2.1 hxC, (h𝒞₂_m _ (hDsp a₁ h₁).1).2.1 hxD⟩
      (chain_meet_max_antichain_unique (h𝒞₂_m _ (hDsp a₁ h₁).1).2.2 hAa x hxA hxD a₁ h₁
        (hDsp a₁ h₁).2).symm.trans (chain_meet_max_antichain_unique
          (h𝒞₁_m _ (hCsp a₂ h₂).1).2.2 hAa x hxA hxC a₂ h₂ (hCsp a₂ h₂).2)
  let glue : P → Finset P := fun a ↦ Df a ∪ Cf a
  have hgsub : ∀ a ∈ A, glue a ⊆ s := fun a ha ↦ Finset.union_subset
    ((h𝒞₂_m _ (hDsp a ha).1).2.1.trans hsMs) ((h𝒞₁_m _ (hCsp a ha).1).2.1.trans hsPs)
  refine ⟨A.image glue, Finset.card_image_le.trans hAc.le, fun K hK ↦ ?_,
      fun K₁ hK₁ K₂ hK₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨⟨a, Finset.mem_union_right _ (hCsp a haA).2⟩, hgsub a haA, fun u hu v hv huv ↦ ?_⟩
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, glue] at hu hv
    rcases hu with huD | huC <;> rcases hv with hvD | hvC
    · exact (h𝒞₂_m _ (hDsp a haA).1).2.2 huD hvD huv
    · exact Or.inl ((hDg a haA u huD).trans (hCl a haA v hvC))
    · exact Or.inr ((hDg a haA v hvD).trans (hCl a haA u huC))
    · exact (h𝒞₁_m _ (hCsp a haA).1).2.2 huC hvC huv
  · obtain ⟨a₁, h₁, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨a₂, h₂, rfl⟩ := Finset.mem_image.mp hK₂
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg glue h)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_union.mp hx₁ with hxD₁ | hxC₁ <;>
      rcases Finset.mem_union.mp hx₂ with hxD₂ | hxC₂
    · exact Finset.disjoint_left.mp
        (h𝒞₂_d (hDsp a₁ h₁).1 (hDsp a₂ h₂).1 fun h ↦ ha_ne (hDi h₁ h₂ h)) hxD₁ hxD₂
    · exact ha_ne (hcross h₁ h₂ hxD₁ hxC₂)
    · exact ha_ne (hcross h₂ h₁ hxD₂ hxC₁).symm
    · exact Finset.disjoint_left.mp
        (h𝒞₁_d (hCsp a₁ h₁).1 (hCsp a₂ h₂).1 fun h ↦ ha_ne (hCi h₁ h₂ h)) hxC₁ hxC₂
  · refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun K hK ↦
        let ⟨a, haA, h⟩ := Finset.mem_image.mp hK; h ▸ hgsub a haA) fun x hxs ↦ ?_
    rw [← hs_union] at hxs; rcases Finset.mem_union.mp hxs with hxp | hxm
    · obtain ⟨C, hC, hxC⟩ := h1cov x hxp; obtain ⟨a, haA, rfl⟩ := hCs C hC
      exact Finset.mem_biUnion.mpr ⟨glue a, Finset.mem_image_of_mem _ haA,
        Finset.mem_union_right _ hxC⟩
    · obtain ⟨D, hD, hxD⟩ := h2cov x hxm; obtain ⟨a, haA, rfl⟩ := hDs D hD
      exact Finset.mem_biUnion.mpr ⟨glue a, Finset.mem_image_of_mem _ haA,
        Finset.mem_union_left _ hxD⟩

/-- **Perles's inductive proof of Dilworth's chain-partition theorem**: on any finite subset
`s : Finset P` whose antichains all have cardinality at most `w`, `s` admits a partition into at
most `w` nonempty pairwise-disjoint chains. -/
theorem dilworth_perles_finset_partition {P : Type*} [PartialOrder P] [DecidableEq P]
    (s : Finset P) {w : ℕ}
    (hw : ∀ A : Finset P, A ⊆ s → IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) :
    ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ w ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
      (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ 𝒞.biUnion id = s := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s w with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Nat.zero_le w, by simp, by simp, by simp⟩
    obtain ⟨x₀, hx₀⟩ := hs
    have hpos : 1 ≤ w := by simpa using hw {x₀} (Finset.singleton_subset_iff.mpr hx₀) (by simp)
    let M := s.filter (fun x ↦ ∀ y ∈ s, x ≤ y → y = x)
    let N := s.filter (fun x ↦ ∀ y ∈ s, y ≤ x → y = x)
    by_cases hne : ∃ A : Finset P,
        A ⊆ s ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = w ∧ A ≠ M ∧ A ≠ N
    · obtain ⟨A, hAs, hAa, hAc, hAneM, hAneN⟩ := hne
      let sP := s.filter (fun x ↦ ∃ a ∈ A, a ≤ x); let sM := s.filter (fun x ↦ ∃ a ∈ A, x ≤ a)
      have hsp := perles_nonextremal_split_aux hw hAs hAa hAc (fun _ ↦ Finset.mem_filter)
        (fun _ ↦ Finset.mem_filter) (fun _ ↦ Finset.mem_filter) (fun _ ↦ Finset.mem_filter)
        hAneM hAneN
      obtain ⟨𝒞₁, h1, h1m, h1d, h1u⟩ := ih sP.card (hn ▸ hsp.1) sP
        (fun B hB ↦ hw B (hB.trans (Finset.filter_subset _ _))) rfl
      obtain ⟨𝒞₂, h2, h2m, h2d, h2u⟩ := ih sM.card (hn ▸ hsp.2.1) sM
        (fun B hB ↦ hw B (hB.trans (Finset.filter_subset _ _))) rfl
      exact perles_glue_partitions hAs hAa hAc (fun _ ↦ Finset.mem_filter)
        (fun _ ↦ Finset.mem_filter) hsp.2.2.1 hsp.2.2.2 h1 h1m h1d h1u h2 h2m h2d h2u
    · push Not at hne
      obtain ⟨b, hb_min⟩ := s.exists_minimal ⟨x₀, hx₀⟩
      have hbN : b ∈ N := Finset.mem_filter.mpr ⟨hb_min.prop, fun y hy ↦ hb_min.eq_of_le hy⟩
      obtain ⟨m, hm_max⟩ := (s.filter (fun x ↦ b ≤ x)).exists_maximal
        ⟨b, Finset.mem_filter.mpr ⟨hb_min.prop, le_rfl⟩⟩
      have hms : m ∈ s := (Finset.mem_filter.mp hm_max.prop).1
      have hbm : b ≤ m := (Finset.mem_filter.mp hm_max.prop).2
      have hmM : m ∈ M := Finset.mem_filter.mpr ⟨hms, fun y hy hmy ↦
        hm_max.eq_of_ge (Finset.mem_filter.mpr ⟨hy, hbm.trans hmy⟩) hmy⟩
      let K : Finset P := {b, m}; let s' := s \ K
      have hs'_lt : s'.card < n := hn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs' ↦
        (Finset.mem_sdiff.mp (hs' hms)).2 (by simp [K])⟩
      have hs'_bound : ∀ B : Finset P, B ⊆ s' → IsAntichain (· ≤ ·) (B : Set P) →
          B.card ≤ w - 1 := fun B hBs' hBa ↦ by
        have hBs := hBs'.trans Finset.sdiff_subset; have hBle := hw B hBs hBa
        by_contra hgt; have hBeq : B.card = w := by omega
        rcases (by_cases (fun h : B = M ↦ Or.inl h) (fun h ↦ Or.inr (hne B hBs hBa hBeq h)) :
            B = M ∨ B = N) with rfl | rfl
        · exact (Finset.mem_sdiff.mp (hBs' hmM)).2 (by simp [K])
        · exact (Finset.mem_sdiff.mp (hBs' hbN)).2 (Finset.mem_insert_self b _)
      obtain ⟨𝒞', h𝒞'_le, h𝒞'_m, h𝒞'_d, h𝒞'_u⟩ := ih s'.card hs'_lt s' hs'_bound rfl
      have hKs : K ⊆ s := Finset.insert_subset hb_min.prop (Finset.singleton_subset_iff.mpr hms)
      have hKc : IsChain (· ≤ ·) (K : Set P) := fun u hu v hv huv ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, K] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
      have hKn : K ∉ 𝒞' := fun hm ↦ (Finset.mem_sdiff.mp
        ((h𝒞'_m K hm).2.1 (Finset.mem_insert_self b _))).2 (Finset.mem_insert_self b _)
      refine ⟨insert K 𝒞', by rw [Finset.card_insert_of_notMem hKn]; omega, fun C hC ↦
        (Finset.mem_insert.mp hC).elim (fun h ↦ h ▸ ⟨⟨b, Finset.mem_insert_self b _⟩, hKs, hKc⟩)
          fun hC' ↦ ⟨(h𝒞'_m C hC').1, (h𝒞'_m C hC').2.1.trans Finset.sdiff_subset,
            (h𝒞'_m C hC').2.2⟩,
        ?_, by rw [Finset.biUnion_insert, id_eq, h𝒞'_u, Finset.union_sdiff_of_subset hKs]⟩
      rw [Finset.coe_insert]; exact h𝒞'_d.insert fun C hC _ ↦ Finset.disjoint_left.mpr
        fun x hxK hxC ↦ (Finset.mem_sdiff.mp ((h𝒞'_m C hC).2.1 hxC)).2 hxK

/-- **Dilworth's min–max duality on finite partial orders**:
`Order.antichainWidth P = Order.minChainCover P`. -/
theorem dilworth_width_eq_minChainCover (P : Type*) [PartialOrder P] [Fintype P] :
    _root_.Order.antichainWidth P = _root_.Order.minChainCover P :=
  (_root_.Order.minChainCover_eq_antichainWidth P).symm

/-- **Infinite Dilworth theorem (compactness extension)**: chain coloring, indexed chain family,
and finite chain set-partition for arbitrary posets of bounded antichain width `w`. -/
theorem dilworth_infinite_width_chainCover {P : Type*} [PartialOrder P] {w : ℕ}
    (hw : _root_.Order.HasBoundedAntichainWidth P w) :
    (∃ c : P → Fin w, ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a) ∧
    (∃ C : Fin w → Set P, (∀ i, IsChain (· ≤ ·) (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = Set.univ) ∧
    (∃ 𝒞 : Finset (Set P), 𝒞.card ≤ w ∧ (∀ S ∈ 𝒞, S.Nonempty ∧ IsChain (· ≤ ·) S) ∧
      (𝒞 : Set (Set P)).PairwiseDisjoint id ∧ ⋃₀ (𝒞 : Set (Set P)) = Set.univ) :=
  ⟨_root_.Order.exists_chain_coloring_of_hasBoundedAntichainWidth hw,
   _root_.Order.exists_chain_family_of_hasBoundedAntichainWidth hw,
   _root_.Order.exists_chain_set_partition_of_hasBoundedAntichainWidth hw⟩

end DilworthPerles

/-! ### 3. Hall's Marriage Theorem and Kőnig's Bipartite Matching Theorem from Dilworth -/

section HallAndKonigFromDilworth

private structure HallBipartitePoset (ι B : Type*) where
  val : ι ⊕ B
  deriving DecidableEq

private def hallPosetLE {ι α : Type*} (t : ι → Finset α) (B : Finset α) :
    HallBipartitePoset ι B → HallBipartitePoset ι B → Prop
  | ⟨Sum.inl i⟩, ⟨Sum.inl j⟩ => i = j
  | ⟨Sum.inl i⟩, ⟨Sum.inr b⟩ => b.1 ∈ t i
  | ⟨Sum.inr _⟩, ⟨Sum.inl _⟩ => False
  | ⟨Sum.inr b⟩, ⟨Sum.inr c⟩ => b = c

@[instance_reducible]
private def hallPoset_partialOrder {ι α : Type*} (t : ι → Finset α) (B : Finset α) :
    PartialOrder (HallBipartitePoset ι B) where
  le := hallPosetLE t B; le_refl x := by rcases x with ⟨i | b⟩ <;> rfl
  le_trans x y z hxy hyz := by
    rcases x with ⟨i | b⟩ <;> rcases y with ⟨j | c⟩ <;> rcases z with ⟨k | d⟩ <;>
      first | exact hxy.trans hyz | exact False.elim hxy | exact False.elim hyz |
        (subst hxy; exact hyz) | (subst hyz; exact hxy)
  le_antisymm x y hxy hyx := by
    rcases x with ⟨i | b⟩ <;> rcases y with ⟨j | c⟩
    · exact congrArg (HallBipartitePoset.mk ∘ Sum.inl) hxy
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg (HallBipartitePoset.mk ∘ Sum.inr) hxy

private lemma hall_poset_width_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ι → Finset α) (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card)
    (A : Finset (HallBipartitePoset ι (Finset.univ.biUnion t)))
    (hAanti : @IsAntichain (HallBipartitePoset ι (Finset.univ.biUnion t))
      (fun x y ↦ hallPosetLE t (Finset.univ.biUnion t) x y) (A : Set _)) :
    A.card ≤ (Finset.univ.biUnion t).card := by
  classical
  let B := Finset.univ.biUnion t; let P := HallBipartitePoset ι B
  let Aι := Finset.univ.filter fun i : ι ↦ (⟨Sum.inl i⟩ : P) ∈ A
  let AB := Finset.univ.filter fun b : B ↦ (⟨Sum.inr b⟩ : P) ∈ A
  have hdisj : Disjoint (AB.image Subtype.val) (Aι.biUnion t) :=
    Finset.disjoint_left.mpr fun _ hxAB hxAι ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxAB
      obtain ⟨i, hi, hbt⟩ := Finset.mem_biUnion.mp hxAι
      exact hAanti (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hb).2
        (fun h ↦ by cases h) hbt
  have hsum : AB.card + (Aι.biUnion t).card ≤ B.card := by
    rw [← Finset.card_image_of_injective AB Subtype.val_injective,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (fun _ hx ↦
        let ⟨b, _, h⟩ := Finset.mem_image.mp hx; h ▸ b.2)
      (Finset.biUnion_subset.mpr fun i _ ↦ Finset.subset_biUnion_of_mem t (Finset.mem_univ i)))
  have hA_eq : A = Aι.image (fun i ↦ (⟨Sum.inl i⟩ : P)) ∪
      AB.image (fun b ↦ (⟨Sum.inr b⟩ : P)) := by
    ext ⟨i | b⟩ <;> simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Aι, AB]
    · exact ⟨fun h ↦ Or.inl ⟨i, h, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, hj, e⟩ ↦ e ▸ hj) (fun ⟨_, _, c⟩ ↦ by cases c)⟩
    · exact ⟨fun h ↦ Or.inr ⟨b, h, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, _, c⟩ ↦ by cases c) (fun ⟨_, hc, e⟩ ↦ e ▸ hc)⟩
  have hAd : Disjoint (Aι.image (fun i ↦ (⟨Sum.inl i⟩ : P)))
      (AB.image (fun b ↦ (⟨Sum.inr b⟩ : P))) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ :=
      Finset.mem_image.mp h2; cases h
  have hAc : A.card = Aι.card + AB.card := by
    rw [hA_eq, Finset.card_union_of_disjoint hAd,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  exact hAc.symm ▸ (Nat.add_le_add_right (ht Aι) AB.card).trans (by rw [add_comm]; exact hsum)

/-- **Hall's Marriage Theorem deduced from Dilworth's theorem**: if `t : ι → Finset α`
satisfies `s.card ≤ (s.biUnion t).card` for all `s : Finset ι`, there exists an injective
system of distinct representatives `f : ι → α` with `∀ i, f i ∈ t i`. -/
theorem hallMarriage_of_dilworth {ι α : Type*} [Finite ι] [DecidableEq α]
    (t : ι → Finset α) (ht : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  have _ftι : Fintype ι := Fintype.ofFinite ι
  let B := Finset.univ.biUnion t; let P := HallBipartitePoset ι B
  let _po : PartialOrder P := hallPoset_partialOrder t B
  let _ftP : Fintype P := Fintype.ofEquiv (ι ⊕ B)
    ⟨fun x ↦ ⟨x⟩, fun ⟨x⟩ ↦ x, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  obtain ⟨𝒞, h𝒞_le, h𝒞_mem, _, h𝒞_u⟩ := dilworth_perles_finset_partition
    (Finset.univ : Finset P) fun A _ hA ↦ hall_poset_width_le t ht A hA
  choose CB hCBm hbCB using fun b : B ↦
    Finset.mem_biUnion.mp (h𝒞_u.symm ▸ Finset.mem_univ (⟨Sum.inr b⟩ : P))
  have hCBi : Function.Injective CB := fun b₁ b₂ heq ↦ by_contra fun hne ↦
    ((h𝒞_mem _ (hCBm b₁)).2.2 (hbCB b₁) (heq ▸ hbCB b₂) (fun h ↦ hne (by cases h; rfl))).elim
      (fun (h : b₁ = b₂) ↦ hne h) (fun (h : b₂ = b₁) ↦ hne h.symm)
  have himg : Finset.univ.image CB = 𝒞 := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun b _ ↦ hCBm b) (by
      rw [Finset.card_image_of_injective _ hCBi, Finset.card_univ, Fintype.card_coe]; exact h𝒞_le)
  choose Cι hCιm hiCι using fun i : ι ↦
    Finset.mem_biUnion.mp (h𝒞_u.symm ▸ Finset.mem_univ (⟨Sum.inl i⟩ : P))
  choose fι hfι using fun i : ι ↦
    let ⟨b, _, hb⟩ := Finset.mem_image.mp (himg.symm ▸ hCιm i); (⟨b, hb⟩ : ∃ b : B, CB b = Cι i)
  refine ⟨fun i ↦ (fι i).1, fun i j hij ↦ by_contra fun hne ↦ ?_, fun i ↦ ?_⟩
  · have hCeq : Cι i = Cι j := by rw [← hfι i, ← hfι j, Subtype.ext hij]
    exact ((h𝒞_mem _ (hCιm i)).2.2 (hiCι i) (hCeq ▸ hiCι j) (fun h ↦ hne (by cases h; rfl))).elim
      (fun (h : i = j) ↦ hne h) (fun (h : j = i) ↦ hne h.symm)
  · exact ((h𝒞_mem _ (hCιm i)).2.2 (hiCι i) (hfι i ▸ hbCB (fι i))
      (fun h ↦ by cases h)).elim id False.elim

private structure KonigBipartitePoset {V : Type*} (G : SimpleGraph V) (s t : Set V) where
  val : V
  mem : val ∈ s ∪ t
  deriving DecidableEq

private def konigPosetLE {V : Type*} (G : SimpleGraph V) (s t : Set V)
    (u v : KonigBipartitePoset G s t) : Prop :=
  u = v ∨ (u.val ∈ s ∧ v.val ∈ t ∧ G.Adj u.val v.val)

@[instance_reducible]
private def konigPoset_partialOrder {V : Type*} (G : SimpleGraph V) (s t : Set V)
    (hdisj : Disjoint s t) : PartialOrder (KonigBipartitePoset G s t) where
  le := konigPosetLE G s t; le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy, hadj⟩; · exact hyz
    rcases hyz with rfl | ⟨hy', _, _⟩; · exact Or.inr ⟨hx, hy, hadj⟩
    exact False.elim (Set.disjoint_left.mp hdisj hy' hy)
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨_, hy, _⟩; · rfl
    rcases hyx with rfl | ⟨hy', _, _⟩; · rfl
    exact False.elim (Set.disjoint_left.mp hdisj hy' hy)

private lemma konig_poset_chain_card_le_two {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hdisj : Disjoint s t) {C : Finset (KonigBipartitePoset G s t)} (hne : C.Nonempty)
    (hch : @IsChain (KonigBipartitePoset G s t) (fun u v ↦ konigPosetLE G s t u v) (C : Set _)) :
    C.card = 1 ∨ C.card = 2 := by
  classical
  rcases Nat.lt_trichotomy C.card 2 with _ | heq | _
  · exact Or.inl (by have := Finset.card_pos.mpr hne; omega)
  · exact Or.inr heq
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    obtain ⟨w, hw, hwu, hwv⟩ : ∃ w ∈ C, w ≠ u ∧ w ≠ v := by_contra fun hnone ↦ by
      push Not at hnone
      have h1 := Finset.card_le_card (s := C) (t := {u, v}) fun x hx ↦ (eq_or_ne x u).elim
        (fun h ↦ h ▸ Finset.mem_insert_self u {v})
        fun hxu ↦ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hnone x hx hxu))
      have h2 : ({u, v} : Finset _).card ≤ 2 := Finset.card_le_two; omega
    exfalso
    have step : ∀ a b c : KonigBipartitePoset G s t,
        a ≠ b → konigPosetLE G s t a b → b ≠ c → konigPosetLE G s t b c → False :=
      fun _ _ _ hab_ne hab hbc_ne hbc ↦ by
        rcases hab with rfl | ⟨_, hbt, _⟩; · exact hab_ne rfl
        rcases hbc with rfl | ⟨hbs, _, _⟩; · exact hbc_ne rfl
        exact Set.disjoint_left.mp hdisj hbs hbt
    rcases hch hu hv huv with h | h <;> rcases hch hw hu hwu with h1 | h1
    · exact step w u v hwu h1 huv h
    · exact (hch hw hv hwv).elim (step u w v hwu.symm h1 hwv) (step u v w huv h hwv.symm)
    · exact (hch hw hv hwv).elim (fun h2 ↦ step w v u hwv h2 huv.symm h)
        (fun h2 ↦ step v w u hwv.symm h2 hwu h1)
    · exact step v u w huv.symm h hwu.symm h1

/-- **Kőnig's Bipartite Matching Theorem deduced from Dilworth's theorem**: in any finite
bipartite simple graph `G.IsBipartiteWith s t`, there exist a matching `M` and a vertex cover `K`
such that `M.edgeSet.ncard = K.card`. -/
theorem konigBipartite_of_dilworth {V : Type*} (G : SimpleGraph V) [Finite V]
    {s t : Set V} (h : G.IsBipartiteWith s t) :
    ∃ (M : G.Subgraph) (K : Finset V),
      M.IsMatching ∧ G.IsVertexCover (K : Set V) ∧ M.edgeSet.ncard = K.card := by
  classical
  have _ftV : Fintype V := Fintype.ofFinite V; let P := KonigBipartitePoset G s t
  let _po : PartialOrder P := konigPoset_partialOrder G s t h.disjoint
  let _ftSub : Fintype {v : V // v ∈ s ∪ t} := Fintype.ofFinite _
  let _ftP : Fintype P := Fintype.ofEquiv {v : V // v ∈ s ∪ t}
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun v ↦ ⟨v.1, v.2⟩, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  obtain ⟨𝒞, h𝒞_card, h𝒞_part⟩ := _root_.Order.exists_chain_partition_card_eq_antichainWidth P
  obtain ⟨A, hA_anti, hA_card⟩ := _root_.Order.exists_isAntichain_card_eq_antichainWidth P
  have hcl : ∀ C ∈ 𝒞, C.card = 1 ∨ C.card = 2 := fun C hC ↦
    konig_poset_chain_card_le_two h.disjoint (h𝒞_part.1 C hC).1 (h𝒞_part.1 C hC).2
  let 𝒞₂ := 𝒞.filter (fun C ↦ C.card = 2); let 𝒞₁ := 𝒞.filter (fun C ↦ C.card = 1)
  have h𝒞_split : 𝒞 = 𝒞₂ ∪ 𝒞₁ := by
    ext C; simp only [Finset.mem_union, Finset.mem_filter, 𝒞₂, 𝒞₁]
    exact ⟨fun hC ↦ (hcl C hC).elim (fun h1 ↦ Or.inr ⟨hC, h1⟩) (fun h2 ↦ Or.inl ⟨hC, h2⟩),
      fun hC ↦ hC.elim And.left And.left⟩
  have h𝒞_disj : Disjoint 𝒞₂ 𝒞₁ := Finset.disjoint_left.mpr fun C h2 h1 ↦ by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hP_card : Fintype.card P = 2 * 𝒞₂.card + 𝒞₁.card := by
    have hu : 𝒞.biUnion id = Finset.univ := by ext x; simpa using h𝒞_part.2.2 x
    calc Fintype.card P = (𝒞.biUnion id).card := by rw [← Finset.card_univ, hu]
      _ = ∑ C ∈ 𝒞, C.card := Finset.card_biUnion h𝒞_part.2.1
      _ = ∑ C ∈ 𝒞₂, C.card + ∑ C ∈ 𝒞₁, C.card := by rw [h𝒞_split, Finset.sum_union h𝒞_disj]
      _ = ∑ _C ∈ 𝒞₂, 2 + ∑ _C ∈ 𝒞₁, 1 := by
          congr 1 <;> exact Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2
      _ = 2 * 𝒞₂.card + 𝒞₁.card := by simp [mul_comm]
  have hpair2 : ∀ C ∈ 𝒞₂, ∃ u ∈ C, ∃ v ∈ C, u.val ∈ s ∧ v.val ∈ t ∧ G.Adj u.val v.val := by
    intro C hC; have hCm := (Finset.mem_filter.mp hC).1; have hCc := (Finset.mem_filter.mp hC).2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    rcases (h𝒞_part.1 C hCm).2.total hu hv with hle | hle
    · rcases hle with rfl | ⟨h1, h2, ha⟩; · exact absurd rfl huv
      exact ⟨u, hu, v, hv, h1, h2, ha⟩
    · rcases hle with rfl | ⟨h1, h2, ha⟩; · exact absurd rfl huv
      exact ⟨v, hv, u, hu, h1, h2, ha⟩
  choose uC huC vC hvC _ _ hadjC using hpair2
  let edgeOf : 𝒞₂ → Sym2 V := fun C ↦ s((uC C.1 C.2).val, (vC C.1 C.2).val)
  let E₀ : Finset (Sym2 V) := 𝒞₂.attach.image edgeOf
  have hvi : ∀ {x y : P}, x.val = y.val → x = y :=
    fun {x y} h ↦ by cases x; cases y; simp only at h; subst h; rfl
  have hE₀_inj : Function.Injective edgeOf := fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq ↦ by_contra fun hne ↦ by
    have hd := h𝒞_part.2.1 (Finset.mem_filter.mp hC₁).1
      (Finset.mem_filter.mp hC₂).1 (fun h ↦ hne (Subtype.ext h))
    have hms : (uC C₁ hC₁).val ∈ s((uC C₂ hC₂).val, (vC C₂ hC₂).val) := by
      have h1 : (uC C₁ hC₁).val ∈ edgeOf ⟨C₁, hC₁⟩ := Sym2.mem_mk_left _ _; rwa [heq] at h1
    rcases Sym2.mem_iff.mp hms with h1 | h2
    · exact Finset.disjoint_left.mp hd (huC C₁ hC₁) (hvi h1 ▸ huC C₂ hC₂)
    · exact Finset.disjoint_left.mp hd (huC C₁ hC₁) (hvi h2 ▸ hvC C₂ hC₂)
  have hE₀_sub : (E₀ : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    let ⟨⟨C, hC⟩, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); heq ▸ hadjC C hC
  have hE₀_disj : ∀ ⦃e₁⦄, e₁ ∈ (E₀ : Set (Sym2 V)) → ∀ ⦃e₂⦄, e₂ ∈ (E₀ : Set (Sym2 V)) →
      ∀ ⦃v : V⦄, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ w hw₁ hw₂
    obtain ⟨⟨C₁, hC₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨⟨C₂, hC₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    by_cases hCeq : C₁ = C₂; · subst hCeq; rfl
    have hd := h𝒞_part.2.1 (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hCeq
    have aux : ∀ {a b : P}, a ∈ C₁ → b ∈ C₂ → a.val = w → b.val = w → False :=
      fun ha hb hae hbe ↦ Finset.disjoint_left.mp hd ha (hvi (hae.trans hbe.symm) ▸ hb)
    rcases Sym2.mem_iff.mp hw₁ with h1 | h1 <;> rcases Sym2.mem_iff.mp hw₂ with h2 | h2 <;>
      exact False.elim (aux (by first | exact huC C₁ hC₁ | exact hvC C₁ hC₁)
        (by first | exact huC C₂ hC₂ | exact hvC C₂ hC₂) h1.symm h2.symm)
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ (E₀ : Set (Sym2 V)), v ∈ e}
      Adj := fun u v ↦ s(u, v) ∈ (E₀ : Set (Sym2 V))
      adj_sub := fun h ↦ hE₀_sub h, edge_vert := fun h ↦ ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
      symm.symm := fun _ _ h ↦ by simpa [Sym2.eq_swap] using h }
  have hM_match : M.IsMatching := fun v ⟨e, he, hve⟩ ↦ by
    refine ⟨Sym2.Mem.other hve, ?_, fun w hw ↦ ?_⟩
    · change s(v, Sym2.Mem.other hve) ∈ (E₀ : Set (Sym2 V)); rwa [Sym2.other_spec hve]
    · have he1 : s(v, Sym2.Mem.other hve) ∈ (E₀ : Set (Sym2 V)) := by rwa [Sym2.other_spec hve]
      rcases Sym2.eq_iff.mp (hE₀_disj hw he1 (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v _))
        with ⟨_, hww⟩ | ⟨_, hwv⟩
      · exact hww
      · exact absurd hwv.symm (G.ne_of_adj (G.mem_edgeSet.mp (hE₀_sub hw)))
  have hM_edges : M.edgeSet = (E₀ : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  let K : Finset V := ((Finset.univ : Finset P) \ A).image KonigBipartitePoset.val
  have hK_card : K.card = 𝒞₂.card := by
    have h𝒞_c : 𝒞.card = 𝒞₂.card + 𝒞₁.card := by
      rw [h𝒞_split, Finset.card_union_of_disjoint h𝒞_disj]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hvi h),
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card, ← h𝒞_card,
      hP_card, h𝒞_c]; omega
  have hK_cov : G.IsVertexCover (K : Set V) := fun u v huv ↦ by_contra fun hne ↦ by
    push Not at hne; have huv_st := h.mem_of_adj huv
    let pu : P := ⟨u, huv_st.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)⟩
    let pv : P := ⟨v, huv_st.elim (fun h1 ↦ Or.inr h1.2) (fun h2 ↦ Or.inl h2.2)⟩
    have hpuA : pu ∈ A := by_contra fun hnot ↦ hne.1 (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨pu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ pu, hnot⟩, rfl⟩))
    have hpvA : pv ∈ A := by_contra fun hnot ↦ hne.2 (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨pv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ pv, hnot⟩, rfl⟩))
    have hpne : pu ≠ pv := fun heq ↦ G.ne_of_adj huv (congrArg KonigBipartitePoset.val heq)
    rcases huv_st with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · exact hA_anti hpuA hpvA hpne (Or.inr ⟨hus, hvt, huv⟩)
    · exact hA_anti hpvA hpuA hpne.symm (Or.inr ⟨hvs, hut, huv.symm⟩)
  exact ⟨M, K, hM_match, hK_cov, by rw [hM_edges, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ hE₀_inj, Finset.card_attach, hK_card]⟩

/-- Kőnig's min–max theorem (`(G.matchingNumber : ℕ∞) = G.vertexCoverNum`) deduced via
`konigBipartite_of_dilworth`. -/
theorem konigBipartite_matchingNumber_eq_vertexCoverNum {V : Type*} (G : SimpleGraph V) [Finite V]
    {s t : Set V} (h : G.IsBipartiteWith s t) : (G.matchingNumber : ℕ∞) = G.vertexCoverNum := by
  refine le_antisymm (SimpleGraph.matchingNumber_le_vertexCoverNum G) ?_
  obtain ⟨M, K, hM, hK, hcard⟩ := konigBipartite_of_dilworth G h
  have hcoe : M.coe.edgeSet.ncard = M.edgeSet.ncard := by
    rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe M]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  calc G.vertexCoverNum ≤ (K : Set V).encard := hK.vertexCoverNum_le
    _ = (K.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard K
    _ = (M.edgeSet.ncard : ℕ∞) := by rw [hcard]
    _ = (M.coe.edgeSet.ncard : ℕ∞) := by rw [hcoe]
    _ ≤ (G.matchingNumber : ℕ∞) := Nat.cast_le.mpr hM.ncard_coe_edgeSet_le_matchingNumber

end HallAndKonigFromDilworth

/-! ### 4. LYM Inequality and Sperner's Constructive Symmetric-Chain Decomposition -/

section LYMAndSperner

/-- **LYM inequality** over any strictly ordered semifield `𝕜`: for any antichain `𝒜` of subsets
of `Fin n`, `∑ A ∈ 𝒜, (n.choose A.card : 𝕜)⁻¹ ≤ 1`. -/
theorem lym_inequality_finset {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    ∑ A ∈ 𝒜, ((n.choose A.card : 𝕜))⁻¹ ≤ 1 := by
  simpa using Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := 𝕜) h𝒜

/-- **LYM inequality over `ℚ`**: for any antichain `𝒜 : Finset (Finset (Fin n))`,
`∑ A ∈ 𝒜, ((n.choose A.card : ℚ))⁻¹ ≤ 1`. -/
theorem lym_inequality_finset_rat {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    ∑ A ∈ 𝒜, ((n.choose A.card : ℚ))⁻¹ ≤ 1 := lym_inequality_finset (𝕜 := ℚ) h𝒜

/-- **Sperner's theorem**: any antichain `𝒜 : Finset (Finset (Fin n))` has cardinality at most
`n.choose (n / 2)`. -/
theorem sperner_maxAntichain_card {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) : 𝒜.card ≤ n.choose (n / 2) := by
  have hlym := lym_inequality_finset_rat h𝒜
  have hmid : (0 : ℚ) < n.choose (n / 2) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hterm : ∀ A ∈ 𝒜, ((n.choose (n / 2) : ℚ))⁻¹ ≤ ((n.choose A.card : ℚ))⁻¹ := fun A _ ↦ by
    rcases le_or_gt A.card n with hle | _
    · exact inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos hle))
        (Nat.cast_le.mpr (Nat.choose_le_middle A.card n))
    · have : A.card ≤ n := le_trans (Finset.card_le_univ A) (by simp); omega
  have hsum : (𝒜.card : ℚ) * ((n.choose (n / 2) : ℚ))⁻¹ ≤ 1 := calc
    (𝒜.card : ℚ) * ((n.choose (n / 2) : ℚ))⁻¹ = ∑ _A ∈ 𝒜, ((n.choose (n / 2) : ℚ))⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ 𝒜, ((n.choose A.card : ℚ))⁻¹ := Finset.sum_le_sum hterm
    _ ≤ 1 := hlym
  exact_mod_cast (by rwa [mul_inv_le_iff₀ hmid, one_mul] at hsum :
    (𝒜.card : ℚ) ≤ n.choose (n / 2))

/-- Lift `A : Finset (Fin n)` into `Finset (Fin (n + 1))` via `Fin.castSucc`. -/
def liftCastSucc {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  A.map Fin.castSuccEmb

theorem liftCastSucc_def {n : ℕ} (A : Finset (Fin n)) :
    liftCastSucc A = A.map Fin.castSuccEmb := by rfl

@[grind =] theorem mem_liftCastSucc_iff {n : ℕ} {A : Finset (Fin n)} {i : Fin (n + 1)} :
    i ∈ liftCastSucc A ↔ ∃ j ∈ A, j.castSucc = i := by
  unfold liftCastSucc; exact Finset.mem_map

/-- Lift `A : Finset (Fin n)` into `Finset (Fin (n + 1))` and adjoin `Fin.last n`. -/
def liftInsertLast {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (liftCastSucc A)

theorem liftInsertLast_def {n : ℕ} (A : Finset (Fin n)) :
    liftInsertLast A = insert (Fin.last n) (liftCastSucc A) := by rfl

@[grind =] theorem mem_liftInsertLast_iff {n : ℕ} {A : Finset (Fin n)} {i : Fin (n + 1)} :
    i ∈ liftInsertLast A ↔ i = Fin.last n ∨ ∃ j ∈ A, j.castSucc = i := by
  simp [liftInsertLast_def, liftCastSucc_def]

private lemma last_notMem_liftCastSucc {n : ℕ} (A : Finset (Fin n)) :
    Fin.last n ∉ liftCastSucc A :=
  fun h ↦ let ⟨j, _, hj⟩ := mem_liftCastSucc_iff.mp h; (Fin.castSucc_lt_last j).ne hj

private lemma card_liftCastSucc {n : ℕ} (A : Finset (Fin n)) : (liftCastSucc A).card = A.card :=
  Finset.card_map _

private lemma card_liftInsertLast {n : ℕ} (A : Finset (Fin n)) :
    (liftInsertLast A).card = A.card + 1 :=
  (Finset.card_insert_of_notMem (last_notMem_liftCastSucc A)).trans
    (congrArg (· + 1) (card_liftCastSucc A))

private lemma liftCastSucc_injective (n : ℕ) : Function.Injective (liftCastSucc (n := n)) :=
  Finset.map_injective Fin.castSuccEmb

private lemma liftInsertLast_injective (n : ℕ) : Function.Injective (liftInsertLast (n := n)) :=
  fun A B h ↦ liftCastSucc_injective n <| by
    simpa [liftInsertLast_def, Finset.erase_insert (last_notMem_liftCastSucc A),
      Finset.erase_insert (last_notMem_liftCastSucc B)] using
      congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase (Fin.last n)) h

private lemma liftCastSucc_ne_liftInsertLast {n : ℕ} (A B : Finset (Fin n)) :
    liftCastSucc A ≠ liftInsertLast B :=
  fun h ↦ last_notMem_liftCastSucc A (h ▸ Finset.mem_insert_self _ _)

private lemma liftCastSucc_mono {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    liftCastSucc A ⊆ liftCastSucc B := Finset.map_subset_map.mpr h

private lemma liftInsertLast_mono {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    liftInsertLast A ⊆ liftInsertLast B := Finset.insert_subset_insert _ (liftCastSucc_mono h)

private lemma liftCastSucc_subset_liftInsertLast {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    liftCastSucc A ⊆ liftInsertLast B := (liftCastSucc_mono h).trans (Finset.subset_insert _ _)

private lemma not_liftInsertLast_subset_liftCastSucc {n : ℕ} (A B : Finset (Fin n)) :
    ¬ (liftInsertLast A ⊆ liftCastSucc B) :=
  fun h ↦ last_notMem_liftCastSucc B (h (Finset.mem_insert_self _ _))

/-- Inductive de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk doubling step on `C`. -/
noncomputable def bruijnChainStep {n : ℕ} (C : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin (n + 1)))) := by
  classical
  exact if hne : C.Nonempty then
    let top := (C.exists_max_image Finset.card hne).choose
    let cPlus := insert (liftInsertLast top) (C.image liftCastSucc)
    let cMinus := (C.erase top).image liftInsertLast
    if cMinus.Nonempty then {cPlus, cMinus} else {cPlus}
  else ∅

@[simp, grind =]
theorem bruijnChainStep_empty (n : ℕ) : bruijnChainStep (n := n) ∅ = ∅ := by
  simp [bruijnChainStep]

/-- Explicit inductive symmetric-chain decomposition of `Finset (Fin n)`. -/
noncomputable def boolSymmetricChains :
    (n : ℕ) → Finset (Finset (Finset (Fin n)))
  | 0 => {{∅}}
  | n + 1 => (boolSymmetricChains n).biUnion (bruijnChainStep (n := n))

@[simp, grind =]
theorem boolSymmetricChains_zero : boolSymmetricChains 0 = {{∅}} := by rfl

@[simp, grind =]
theorem boolSymmetricChains_succ (n : ℕ) :
    boolSymmetricChains (n + 1) = (boolSymmetricChains n).biUnion (bruijnChainStep (n := n)) := by
  rfl

private lemma bruijn_top_spec {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : _root_.Order.IsSymmetricChain Finset.card n C) :
    let top := (C.exists_max_image Finset.card hC.nonempty).choose
    top ∈ C ∧ (∀ A ∈ C, A ⊆ top) ∧ top.card = n - _root_.Order.chainMinRank Finset.card C := by
  classical
  have hne := hC.nonempty; set top := (C.exists_max_image Finset.card hne).choose
  have htm : top ∈ C := (C.exists_max_image Finset.card hne).choose_spec.1
  have htc : ∀ A ∈ C, A.card ≤ top.card := (C.exists_max_image Finset.card hne).choose_spec.2
  refine ⟨htm, fun A hA ↦ (hC.isChain.total hA htm).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (htc A hA)).symm.subset,
    le_antisymm (Finset.mem_Icc.mp (hC.image_rank_eq ▸ Finset.mem_image_of_mem Finset.card htm)).2
      ?_⟩
  obtain ⟨B, hBC, hBc⟩ := Finset.mem_image.mp (hC.image_rank_eq.symm ▸
    Finset.mem_Icc.mpr ⟨by have := hC.two_mul_chainMinRank_le; omega, le_rfl⟩)
  exact hBc ▸ htc B hBC

private lemma mem_bruijnChainStep_cases {n : ℕ} {C : Finset (Finset (Fin n))}
    (hne : C.Nonempty) {D : Finset (Finset (Fin (n + 1)))} (hD : D ∈ bruijnChainStep C) :
    let top := (C.exists_max_image Finset.card hne).choose
    D = insert (liftInsertLast top) (C.image liftCastSucc) ∨
      (D = (C.erase top).image liftInsertLast ∧
        ((C.erase top).image liftInsertLast).Nonempty) := by
  classical
  simp only [bruijnChainStep, dite_eq_left hne] at hD; split_ifs at hD with hcM
  · exact (Finset.mem_insert.mp hD).imp id fun h ↦ ⟨Finset.mem_singleton.mp h, hcM⟩
  · exact Or.inl (Finset.mem_singleton.mp hD)

private lemma isSymmetricChain_bruijn_plus {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : _root_.Order.IsSymmetricChain Finset.card n C) :
    let top := (C.exists_max_image Finset.card hC.nonempty).choose
    _root_.Order.IsSymmetricChain Finset.card (n + 1)
      (insert (liftInsertLast top) (C.image liftCastSucc)) := by
  classical
  set top := (C.exists_max_image Finset.card hC.nonempty).choose
  obtain ⟨_, htm, htc⟩ := bruijn_top_spec hC; have h2lo := hC.two_mul_chainMinRank_le
  have himg : (insert (liftInsertLast top) (C.image liftCastSucc)).image Finset.card = Finset.Icc
      (_root_.Order.chainMinRank Finset.card C)
      (n + 1 - _root_.Order.chainMinRank Finset.card C) := by
    ext k; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_Icc]; constructor
    · rintro ⟨X, rfl | ⟨A, hA, rfl⟩, rfl⟩
      · rw [card_liftInsertLast, htc]; omega
      · rw [card_liftCastSucc]
        exact ⟨(hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem Finset.card hA)).1,
          by have := (hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem Finset.card hA)).2; omega⟩
    · rintro ⟨hk1, hk2⟩; rcases eq_or_lt_of_le hk2 with rfl | hlt
      · exact ⟨liftInsertLast top, Or.inl rfl, by rw [card_liftInsertLast, htc]; omega⟩
      · obtain ⟨A, hA, hAc⟩ := Finset.mem_image.mp (hC.mem_image_rank_iff.mpr ⟨hk1, by omega⟩)
        exact ⟨liftCastSucc A, Or.inr ⟨A, hA, rfl⟩, (card_liftCastSucc A).trans hAc⟩
  refine ⟨⟨liftInsertLast top, Finset.mem_insert_self _ _⟩, ⟨fun X hX Y hY hXY ↦ ?_,
    fun X hX Y hY hXY ↦ ?_, _root_.Order.chainMinRank Finset.card C, _, himg⟩,
    _root_.Order.chainMinRank Finset.card C, by omega, himg⟩
  · rcases Finset.mem_insert.mp hX with rfl | hX' <;>
      rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact absurd rfl hXY
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY'
      exact Or.inr (liftCastSucc_subset_liftInsertLast (htm A hA))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX'
      exact Or.inl (liftCastSucc_subset_liftInsertLast (htm A hA))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY'
      exact (hC.isChain hA hB fun h ↦ hXY (congrArg liftCastSucc h)).imp
        liftCastSucc_mono liftCastSucc_mono
  · rcases Finset.mem_insert.mp hX with rfl | hX' <;>
      rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact absurd rfl hXY.ne
    · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hY'
      exact absurd hXY.le (not_liftInsertLast_subset_liftCastSucc top A)
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX'; rw [card_liftCastSucc, card_liftInsertLast]
      exact Nat.lt_succ_of_le (Finset.card_le_card (htm A hA))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY'
      rw [card_liftCastSucc, card_liftCastSucc]
      refine hC.isSaturatedChain.lt_of_lt hA hB (lt_of_le_of_ne (fun x hx ↦ ?_)
        (fun h ↦ hXY.ne (congrArg liftCastSucc h)))
      obtain ⟨y, hy, hyx⟩ :=
        mem_liftCastSucc_iff.mp (hXY.le (mem_liftCastSucc_iff.mpr ⟨x, hx, rfl⟩))
      exact (Fin.castSucc_inj.mp hyx) ▸ hy

private lemma isSymmetricChain_bruijn_minus {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : _root_.Order.IsSymmetricChain Finset.card n C)
    (hcM : ((C.erase (C.exists_max_image Finset.card hC.nonempty).choose).image
      liftInsertLast).Nonempty) :
    let top := (C.exists_max_image Finset.card hC.nonempty).choose
    _root_.Order.IsSymmetricChain Finset.card (n + 1) ((C.erase top).image liftInsertLast) := by
  classical
  set top := (C.exists_max_image Finset.card hC.nonempty).choose
  set lo := _root_.Order.chainMinRank Finset.card C
  obtain ⟨htm_mem, htm, htc⟩ := bruijn_top_spec hC; have h2lo := hC.two_mul_chainMinRank_le
  have h2lo_lt : 2 * lo < n := by
    obtain ⟨_, hm⟩ := hcM; obtain ⟨A₀, hAe, _⟩ := Finset.mem_image.mp hm
    have hAC := Finset.mem_of_mem_erase hAe
    have hAlt := hC.isSaturatedChain.lt_of_lt hAC htm_mem
      (lt_of_le_of_ne (htm A₀ hAC) (Finset.ne_of_mem_erase hAe))
    have hle := (hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem Finset.card hAC)).1
    have hlt : lo < n - lo := by rw [← htc]; exact lt_of_le_of_lt hle hAlt
    omega
  have himg : ((C.erase top).image liftInsertLast).image Finset.card =
      Finset.Icc (lo + 1) ((n + 1) - (lo + 1)) := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]; constructor
    · rintro ⟨X, ⟨A, ⟨hAne, hAC⟩, rfl⟩, rfl⟩; rw [card_liftInsertLast]
      have hAr := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem Finset.card hAC)
      have hAlt : A.card < n - lo :=
        htc ▸ hC.isSaturatedChain.lt_of_lt hAC htm_mem (lt_of_le_of_ne (htm A hAC) hAne)
      exact ⟨Nat.succ_le_succ hAr.1, by omega⟩
    · rintro ⟨hk1, hk2⟩
      obtain ⟨A, hAC, hAc⟩ := Finset.mem_image.mp
        (hC.mem_image_rank_iff.mpr ⟨by change lo ≤ k - 1; omega, by change k - 1 ≤ n - lo; omega⟩)
      have hAne : A ≠ top := fun h ↦ by
        have hce := congrArg Finset.card h; rw [htc, hAc] at hce; omega
      exact ⟨liftInsertLast A, ⟨A, ⟨hAne, hAC⟩, rfl⟩, by rw [card_liftInsertLast, hAc]; omega⟩
  refine ⟨hcM, ⟨fun X hX Y hY hXY ↦ ?_, fun X hX Y hY hXY ↦ ?_, lo + 1, _, himg⟩,
    lo + 1, by omega, himg⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    exact (hC.isChain (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB)
      fun h ↦ hXY (congrArg liftInsertLast h)).imp liftInsertLast_mono liftInsertLast_mono
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [card_liftInsertLast, card_liftInsertLast]; refine Nat.succ_lt_succ
      (hC.isSaturatedChain.lt_of_lt (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB)
      (lt_of_le_of_ne (fun x hx ↦ ?_) (fun h ↦ hXY.ne (congrArg liftInsertLast h))))
    rcases mem_liftInsertLast_iff.mp (hXY.le (mem_liftInsertLast_iff.mpr (Or.inr ⟨x, hx, rfl⟩)))
      with hlast | ⟨y, hy, hyx⟩
    · exact absurd hlast (Fin.castSucc_lt_last x).ne
    · exact (Fin.castSucc_inj.mp hyx) ▸ hy

private lemma isSymmetricChain_bruijn_step {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : _root_.Order.IsSymmetricChain Finset.card n C)
    {D : Finset (Finset (Fin (n + 1)))} (hD : D ∈ bruijnChainStep C) :
    _root_.Order.IsSymmetricChain Finset.card (n + 1) D :=
  (mem_bruijnChainStep_cases hC.nonempty hD).elim (fun h ↦ h ▸ isSymmetricChain_bruijn_plus hC)
    (fun ⟨h, hcM⟩ ↦ h ▸ isSymmetricChain_bruijn_minus hC hcM)

/-- The union of the chains produced by `bruijnChainStep C` equals
`(C.image liftCastSucc) ∪ (C.image liftInsertLast)`. -/
theorem biUnion_bruijnChainStep {n : ℕ} (C : Finset (Finset (Fin n))) :
    (bruijnChainStep C).biUnion id = (C.image liftCastSucc) ∪ (C.image liftInsertLast) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne; · simp [bruijnChainStep]
  set top := (C.exists_max_image Finset.card hne).choose
  have htm : top ∈ C := (C.exists_max_image Finset.card hne).choose_spec.1
  let cP := insert (liftInsertLast top) (C.image liftCastSucc)
  let cM := (C.erase top).image liftInsertLast
  have hpu : cP ∪ cM = (C.image liftCastSucc) ∪ (C.image liftInsertLast) := by
    ext S; simp only [cP, cM, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨A, hA, rfl⟩) | ⟨A, ⟨_, hA⟩, rfl⟩)
      · exact Or.inr ⟨top, htm, rfl⟩
      · exact Or.inl ⟨A, hA, rfl⟩
      · exact Or.inr ⟨A, hA, rfl⟩
    · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      · exact Or.inl (Or.inr ⟨A, hA, rfl⟩)
      · by_cases hAt : A = top; · subst hAt; exact Or.inl (Or.inl rfl)
        exact Or.inr ⟨A, ⟨hAt, hA⟩, rfl⟩
  ext S; simp only [bruijnChainStep, dite_eq_left hne]; split_ifs with hcM
  · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
    rw [← hpu, Finset.mem_union]
    exact ⟨fun ⟨D, hD, hSD⟩ ↦ hD.elim (fun h ↦ Or.inl (by subst h; exact hSD))
        (fun h ↦ Or.inr (by subst h; exact hSD)),
      fun h ↦ h.elim (fun h ↦ ⟨cP, Or.inl rfl, h⟩) (fun h ↦ ⟨cM, Or.inr rfl, h⟩)⟩
  · have hcMe : cM = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcM
    have hpe : cP = (C.image liftCastSucc) ∪ (C.image liftInsertLast) := by
      rw [← hpu, hcMe, Finset.union_empty]
    simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq, exists_eq_left]
    exact Finset.ext_iff.mp hpe S

private lemma disjoint_bruijnChainStep_self {n : ℕ} (C : Finset (Finset (Fin n))) :
    ((bruijnChainStep C : Finset (Finset (Finset (Fin (n + 1))))) :
      Set (Finset (Finset (Fin (n + 1))))).PairwiseDisjoint id := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne; · simp [bruijnChainStep]
  set top := (C.exists_max_image Finset.card hne).choose
  let cP := insert (liftInsertLast top) (C.image liftCastSucc)
  let cM := (C.erase top).image liftInsertLast
  simp only [bruijnChainStep, dite_eq_left hne]; split_ifs with hcM
  · rw [Finset.coe_insert, Finset.coe_singleton]
    refine (Set.pairwiseDisjoint_singleton cM id).insert fun D hD _ ↦ ?_
    rw [Set.mem_singleton_iff] at hD; subst hD; rw [Finset.disjoint_left]
    intro S hS_plus hS_minus; obtain ⟨A, hAe, hAeq⟩ := Finset.mem_image.mp hS_minus
    rcases Finset.mem_insert.mp hS_plus with hSt | hSc
    · exact (Finset.ne_of_mem_erase hAe) (liftInsertLast_injective n (hAeq.trans hSt))
    · exact let ⟨B, _, hBeq⟩ := Finset.mem_image.mp hSc
        liftCastSucc_ne_liftInsertLast B A (hBeq.trans hAeq.symm)
  · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton cP id

/-- **Explicit inductive symmetric-chain decomposition of `Finset (Fin n)`**:
`boolSymmetricChains n` is a symmetric chain decomposition of `Finset (Fin n)` for `Finset.card`
and top rank `n`. -/
theorem sperner_symmetricChainDecomp_finset (n : ℕ) :
    _root_.Order.IsSymmetricChainDecomp Finset.card n (boolSymmetricChains n) := by
  classical
  induction n with
  | zero =>
    rw [boolSymmetricChains, _root_.Order.isSymmetricChainDecomp_iff]; refine ⟨?_, ?_, ?_⟩
    · intro C hC; rw [Finset.mem_singleton] at hC; subst hC
      have himg : ({∅} : Finset (Finset (Fin 0))).image Finset.card = Finset.Icc 0 0 := by
        ext k; simp
      refine ⟨Finset.singleton_nonempty ∅, ⟨fun A hA B hB _ ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hA hB; subst hA hB
        exact Or.inl Finset.Subset.rfl, fun A hA B hB hAB ↦ by
        rw [Finset.mem_singleton] at hA hB; subst hA hB; exact absurd rfl hAB.ne, 0, 0, himg⟩,
        0, by simp, himg⟩
    · simp only [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ id
    · ext S; simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq, exists_eq_left,
        Finset.mem_univ, iff_true]; exact Subsingleton.elim S ∅
  | succ n ih =>
    rw [boolSymmetricChains, _root_.Order.isSymmetricChainDecomp_iff]; refine ⟨?_, ?_, ?_⟩
    · intro D hD; obtain ⟨C, hC, hDC⟩ := Finset.mem_biUnion.mp hD
      exact isSymmetricChain_bruijn_step (ih.isSymmetricChain hC) hDC
    · intro D₁ hD₁ D₂ hD₂ hne
      obtain ⟨C₁, hC₁, hDC₁⟩ := Finset.mem_biUnion.mp hD₁
      obtain ⟨C₂, hC₂, hDC₂⟩ := Finset.mem_biUnion.mp hD₂
      by_cases hCeq : C₁ = C₂; · subst hCeq; exact disjoint_bruijnChainStep_self C₁ hDC₁ hDC₂ hne
      have hdisjC := ih.pairwiseDisjoint hC₁ hC₂ hCeq
      have h1 := (Finset.subset_biUnion_of_mem id hDC₁).trans (biUnion_bruijnChainStep C₁).subset
      have h2 := (Finset.subset_biUnion_of_mem id hDC₂).trans (biUnion_bruijnChainStep C₂).subset
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
      rcases Finset.mem_union.mp (h1 hS₁) with ha | ha <;>
        rcases Finset.mem_union.mp (h2 hS₂) with hb | hb
      · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨A₂, hA₂, hEq⟩ := Finset.mem_image.mp hb
        exact Finset.disjoint_left.mp hdisjC hA₁ (liftCastSucc_injective n hEq ▸ hA₂)
      · obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨A₂, _, hEq⟩ := Finset.mem_image.mp hb
        exact liftCastSucc_ne_liftInsertLast A₁ A₂ hEq.symm
      · obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨A₂, _, hEq⟩ := Finset.mem_image.mp hb
        exact liftCastSucc_ne_liftInsertLast A₂ A₁ hEq
      · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨A₂, hA₂, hEq⟩ := Finset.mem_image.mp hb
        exact Finset.disjoint_left.mp hdisjC hA₁ (liftInsertLast_injective n hEq ▸ hA₂)
    · ext S; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      let S₀ := Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ S)
      obtain ⟨C, hC, hS₀C⟩ := Finset.mem_biUnion.mp (ih.biUnion_eq_univ.symm ▸ Finset.mem_univ S₀)
      have hS_step : S ∈ (bruijnChainStep C).biUnion id := by
        rw [biUnion_bruijnChainStep C, Finset.mem_union]
        by_cases hlast : Fin.last n ∈ S
        · exact Or.inr (Finset.mem_image.mpr ⟨S₀, hS₀C, Finset.ext fun i ↦ Fin.lastCases
            (by simp [liftInsertLast_def, hlast])
            (fun j ↦ by simp [liftInsertLast_def, liftCastSucc_def, S₀]) i⟩)
        · exact Or.inl (Finset.mem_image.mpr ⟨S₀, hS₀C, Finset.ext fun i ↦ Fin.lastCases
            (by simp [liftCastSucc_def, hlast]) (fun j ↦ by simp [liftCastSucc_def, S₀]) i⟩)
      obtain ⟨D, hDC, hSD⟩ := Finset.mem_biUnion.mp hS_step; exact ⟨D, ⟨C, hC, hDC⟩, hSD⟩

/-- **Sperner's theorem from symmetric chains**: any antichain `𝒜` in `Finset (Fin n)` has
cardinality at most `n.choose (n / 2)`. -/
theorem sperner_of_symmetricChainDecomp {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) : 𝒜.card ≤ n.choose (n / 2) := by
  have hle := (sperner_symmetricChainDecomp_finset n).card_antichain_le h𝒜
  have hrank : (_root_.Order.rankLayer (Finset.card (α := Fin n)) (n / 2)).card =
      n.choose (n / 2) := by
    have heq : _root_.Order.rankLayer (Finset.card (α := Fin n)) (n / 2) =
        Finset.powersetCard (n / 2) Finset.univ := by ext A; simp [_root_.Order.mem_rankLayer_iff]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hle.trans_eq hrank

end LYMAndSperner

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/- Non-vacuity witness on `Fin 3`. -/
example : maxChainCard (Fin 3) = 3 ∧ minAntichainCover (Fin 3) = 3 ∧
    _root_.Order.antichainWidth (Fin 3) = 1 ∧ _root_.Order.minChainCover (Fin 3) = 1 := by
  have hchain : maxChainCard (Fin 3) = 3 := le_antisymm
    (let ⟨C, _, hCc⟩ := exists_isChain_card_eq_maxChainCard (Fin 3)
     hCc ▸ C.card_le_univ.trans_eq (Fintype.card_fin 3))
    (by have hU : IsChain (· ≤ ·) ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
          fun x _ y _ _ ↦ le_total x y; simpa using card_le_maxChainCard hU)
  exact ⟨hchain, (mirsky_height_eq_minAntichainCover (Fin 3)).symm.trans hchain,
    _root_.Order.antichainWidth_fin_three, _root_.Order.minChainCover_fin_three⟩

/- Sharpness witness on `Bool × Bool`. -/
example : maxChainCard (Bool × Bool) = 3 ∧
    minAntichainCover (Bool × Bool) = 3 ∧ _root_.Order.antichainWidth (Bool × Bool) = 2 ∧
    _root_.Order.minChainCover (Bool × Bool) = 2 := by
  have hcg : 3 ≤ maxChainCard (Bool × Bool) := by
    let C : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
    have hC : IsChain (· ≤ ·) (C : Set (Bool × Bool)) := fun x hx y hy _ ↦ by
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
    exact (by decide : C.card = 3) ▸ card_le_maxChainCard hC
  have hac : ∃ 𝒜 : Finset (Finset (Bool × Bool)), 𝒜.card ≤ 3 ∧
      IsAntichainCover (Bool × Bool) 𝒜 := by
    refine ⟨{{(false, false)}, {(false, true), (true, false)}, {(true, true)}}, by decide, ?_⟩
    rw [isAntichainCover_iff]
    refine ⟨fun A hA x hx y hy hne hle ↦ ?_, fun x ↦ by rcases x with ⟨_ | _, _ | _⟩ <;> simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl | rfl
    · exact hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact absurd hle.2 (by decide)
      · exact absurd hle.1 (by decide)
      · exact hne rfl
    · exact hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
  have hchain : maxChainCard (Bool × Bool) = 3 :=
    le_antisymm ((maxChainCard_le_minAntichainCover (Bool × Bool)).trans (Nat.sInf_le hac)) hcg
  exact ⟨hchain, (mirsky_height_eq_minAntichainCover (Bool × Bool)).symm.trans hchain,
    _root_.Order.antichainWidth_bool_prod, _root_.Order.minChainCover_bool_prod⟩

/- Sharpness witness on `Finset (Fin 3)`. -/
example :
    _root_.Order.IsSymmetricChainDecomp Finset.card 3 (boolSymmetricChains 3) ∧
    (boolSymmetricChains 3).card = 3 ∧
    (Finset.powersetCard 1 (Finset.univ : Finset (Fin 3))).card = 3 := by
  have hscd := sperner_symmetricChainDecomp_finset 3
  have hcard : (boolSymmetricChains 3).card = 3 := by
    have h2 : _root_.Order.rankLayer (Finset.card (α := Fin 3)) (3 / 2) =
        Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) := by
      ext A; simp [_root_.Order.mem_rankLayer_iff]
    rw [hscd.card_eq_card_rankLayer_half, h2, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]; decide
  exact ⟨hscd, hcard, by simp⟩

/- Bipartite matching vs. non-bipartite sharpness witness on `pathGraph 4` vs. `K₃`. -/
example :
    ((SimpleGraph.pathGraph 4).matchingNumber = 2 ∧
      (SimpleGraph.pathGraph 4).vertexCoverNum = 2) ∧
    ((⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 ∧
      ((⊤ : SimpleGraph (Fin 3)).matchingNumber : ℕ∞) <
        (⊤ : SimpleGraph (Fin 3)).vertexCoverNum) := by
  have hbip : (SimpleGraph.pathGraph 4).IsBipartiteWith {0, 2} {1, 3} := by
    refine ⟨by rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp_all,
      fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]
  have heq := konigBipartite_matchingNumber_eq_vertexCoverNum (SimpleGraph.pathGraph 4) hbip
  exact ⟨⟨SimpleGraph.matchingNumber_pathGraph_four, by
      rw [← heq, SimpleGraph.matchingNumber_pathGraph_four]; rfl⟩,
    ⟨SimpleGraph.matchingNumber_completeGraph_fin3,
      SimpleGraph.matchingNumber_lt_vertexCoverNum_completeGraph_fin3.1⟩⟩

end Witnesses

end PaperLib.Order.HigmanBourbakiDilworth
