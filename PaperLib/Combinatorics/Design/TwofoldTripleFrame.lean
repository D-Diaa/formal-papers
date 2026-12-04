module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple

/-!
# Holey Resolvable Twofold Triple Systems and Simple 3-Frame Filling

Foundational holey-design and simple $3$-frame machinery for simple resolvable twofold triple
systems $\mathrm{RTS}(v, 2)$, following the frame-filling framework of Rees--Stinson (1987),
Shen (1987), and Colbourn--Rosa (1999).

## Main declarations

- `PaperLib.BlockDesign.ExistsRTS2`, `PaperLib.BlockDesign.exists_rts2_of_card_eq_iff`:
  existence of a simple resolvable twofold triple system $\mathrm{TS}(v, 2)$ on `Fin v` and
  transfer to arbitrary finite types of cardinality `v`.
- `PaperLib.BlockDesign.IsPartitionOf`, `PaperLib.BlockDesign.isPartitionOf_univ_iff`:
  exact finite partitions of a specified subset `S : Finset α`.
- `PaperLib.BlockDesign.IsHRTS3`, `PaperLib.BlockDesign.ExistsHRTS3`,
  `PaperLib.BlockDesign.existsHRTS3_zero`: simple holey resolvable twofold triple systems
  $\mathrm{HRTS}(g; 3)$ on `Fin g ⊕ Fin 3` with a $3$-point hole.
- `PaperLib.BlockDesign.IsSimpleThreeFrame`, `PaperLib.BlockDesign.ExistsSimpleThreeFrame`,
  `PaperLib.BlockDesign.existsSimpleThreeFrame_of_fiberEquiv`: simple $3$-frames of index
  $\lambda = 2$ and arbitrary group type `g : ι → ℕ`.
- `PaperLib.BlockDesign.existsHRTS3_of_frame`, `PaperLib.BlockDesign.existsRTS2_of_frame`:
  fundamental frame-filling theorems producing $\mathrm{HRTS}(\sum g_i; 3)$ and
  $\mathrm{RTS}((\sum g_i) + 3, 2)$.

## References

- R. Rees and D. R. Stinson, "On resolvable group-divisible designs with block size $3$,"
  *Ars Combin.* **23** (1987), 107--120.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441--1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
-/

open Finset
open _root_.BlockDesign (IsParallelClass IsResolution IsResolvable IsTripleSystem)

public section

namespace PaperLib.BlockDesign

/-! ### Section 1: Partitions, `ExistsRTS2`, and Holey Systems `HRTS(g; 3)` -/

section PartitionsAndHRTS

/-- Existence of a simple resolvable twofold triple system $\mathrm{TS}(v, 2)$ on `Fin v`. -/
def ExistsRTS2 (v : ℕ) : Prop :=
  ∃ blocks : Finset (Finset (Fin v)), IsTripleSystem v 2 blocks ∧ IsResolvable blocks

/-- Unfolding characterization of `ExistsRTS2`. -/
theorem existsRTS2_iff (v : ℕ) :
    ExistsRTS2 v ↔
      ∃ blocks : Finset (Finset (Fin v)), IsTripleSystem v 2 blocks ∧ IsResolvable blocks :=
  Iff.rfl

/-- Existence of a simple resolvable $\mathrm{TS}(v, 2)$ on any finite type of cardinality `v`
is equivalent to `ExistsRTS2 v`. -/
theorem exists_rts2_of_card_eq_iff {X : Type*} [Fintype X] {v : ℕ} (hcard : Fintype.card X = v) :
    (∃ blocks : Finset (Finset X), IsTripleSystem v 2 blocks ∧ IsResolvable blocks) ↔
      ExistsRTS2 v := by
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq hcard
  constructor
  · rintro ⟨blocks, hTS, hRes⟩
    exact ⟨blocks.map e.finsetCongr.toEmbedding, hTS.map e, hRes.map e⟩
  · rintro ⟨blocks, hTS, hRes⟩
    exact ⟨blocks.map e.symm.finsetCongr.toEmbedding, hTS.map e.symm, hRes.map e.symm⟩

/-- A finite family `P` of subsets of `α` partitions a target subset `S : Finset α`. -/
def IsPartitionOf {α : Type*} (S : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty ∧ B ⊆ S) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧
    ∀ x ∈ S, ∃ B ∈ P, x ∈ B

/-- Unfolding characterization of `IsPartitionOf`. -/
theorem isPartitionOf_iff {α : Type*} {S : Finset α} {P : Finset (Finset α)} :
    IsPartitionOf S P ↔
      (∀ B ∈ P, B.Nonempty ∧ B ⊆ S) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧
        ∀ x ∈ S, ∃ B ∈ P, x ∈ B := Iff.rfl

/-- Partitioning `Finset.univ` is equivalent to `BlockDesign.IsParallelClass`. -/
@[simp]
theorem isPartitionOf_univ_iff {α : Type*} [Fintype α] {P : Finset (Finset α)} :
    IsPartitionOf Finset.univ P ↔ IsParallelClass P := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun B hB ↦ (h1 B hB).1, h2, fun x ↦ h3 x (mem_univ x)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun B hB ↦ ⟨h1 B hB, subset_univ B⟩, h2, fun x _ ↦ h3 x⟩

/-- Membership characterization for mapping a block family along an embedding. -/
theorem mem_mapBlocks {α β : Type*} (f : α ↪ β) {P : Finset (Finset α)} {B : Finset β} :
    B ∈ P.map (Finset.mapEmbedding f).toEmbedding ↔ ∃ A ∈ P, A.map f = B := by
  simp [Finset.mapEmbedding_apply]

/-- Mapping a partition along an embedding preserves `IsPartitionOf`. -/
theorem isPartitionOf_map {α β : Type*} (f : α ↪ β) {S : Finset α} {P : Finset (Finset α)}
    (h : IsPartitionOf S P) :
    IsPartitionOf (S.map f) (P.map (Finset.mapEmbedding f).toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases (mem_mapBlocks f).mp hB with ⟨A, hA, rfl⟩
    exact ⟨(h.1 A hA).1.map, map_subset_map.mpr (h.1 A hA).2⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases (mem_mapBlocks f).mp (mem_coe.mp hB₁) with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks f).mp (mem_coe.mp hB₂) with ⟨A₂, hA₂, rfl⟩
    have hA : A₁ ≠ A₂ := fun heq ↦ hne (heq ▸ rfl)
    have hd := h.2.1 hA₁ hA₂ hA
    rw [Function.onFun, id_eq, disjoint_iff_ne] at hd ⊢
    rintro _ hy₁ _ hy₂
    rcases mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_map.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    exact f.injective.ne (hd x₁ hx₁ x₂ hx₂)
  · intro y hy
    rcases mem_map.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := h.2.2 x hx
    exact ⟨A.map f, (mem_mapBlocks f).mpr ⟨A, hA, rfl⟩, mem_map_of_mem f hxA⟩

/-- Disjoint union of two partitions is a partition of the union. -/
theorem isPartitionOf_union {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    {P₁ P₂ : Finset (Finset α)} (hdisj : Disjoint S₁ S₂)
    (h₁ : IsPartitionOf S₁ P₁) (h₂ : IsPartitionOf S₂ P₂) :
    IsPartitionOf (S₁ ∪ S₂) (P₁ ∪ P₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases mem_union.mp hB with hB | hB
    · exact ⟨(h₁.1 B hB).1, (h₁.1 B hB).2.trans subset_union_left⟩
    · exact ⟨(h₂.1 B hB).1, (h₂.1 B hB).2.trans subset_union_right⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [mem_coe, mem_union] at hB₁ hB₂
    rcases hB₁ with hB₁ | hB₁ <;> rcases hB₂ with hB₂ | hB₂
    · exact h₁.2.1 hB₁ hB₂ hne
    · exact hdisj.mono (h₁.1 B₁ hB₁).2 (h₂.1 B₂ hB₂).2
    · exact (hdisj.mono (h₁.1 B₂ hB₂).2 (h₂.1 B₁ hB₁).2).symm
    · exact h₂.2.1 hB₁ hB₂ hne
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨B, hB, hxB⟩ := h₁.2.2 x hx
      exact ⟨B, mem_union_left P₂ hB, hxB⟩
    · obtain ⟨B, hB, hxB⟩ := h₂.2.2 x hx
      exact ⟨B, mem_union_right P₁ hB, hxB⟩

/-- Disjoint indexed union of partitions is a partition of the indexed union. -/
theorem isPartitionOf_biUnion {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Finset α) (P : ι → Finset (Finset α))
    (hdisj : (s : Set ι).PairwiseDisjoint f)
    (hP : ∀ i ∈ s, IsPartitionOf (f i) (P i)) :
    IsPartitionOf (s.biUnion f) (s.biUnion P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases mem_biUnion.mp hB with ⟨i, hi, hBi⟩
    exact ⟨((hP i hi).1 B hBi).1, ((hP i hi).1 B hBi).2.trans (subset_biUnion_of_mem f hi)⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_biUnion.mp (mem_coe.mp hB₁) with ⟨i₁, hi₁, hBi₁⟩
    rcases mem_biUnion.mp (mem_coe.mp hB₂) with ⟨i₂, hi₂, hBi₂⟩
    by_cases hij : i₁ = i₂
    · subst hij
      exact (hP i₁ hi₁).2.1 hBi₁ hBi₂ hne
    · exact (hdisj hi₁ hi₂ hij).mono ((hP i₁ hi₁).1 B₁ hBi₁).2 ((hP i₂ hi₂).1 B₂ hBi₂).2
  · intro x hx
    rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    obtain ⟨B, hB, hxB⟩ := (hP i hi).2.2 x hxi
    exact ⟨B, mem_biUnion.mpr ⟨i, hi, hB⟩, hxB⟩

private lemma card_filter_biUnion_of_pairwiseDisjoint {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    #((s.biUnion f).filter p) = ∑ i ∈ s, #((f i).filter p) := by
  rw [filter_biUnion, card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (filter_subset _ _) (filter_subset _ _)

/-- Filtering a mapped block family along an embedding preserves cardinality. -/
theorem card_filter_mapBlocks {α β : Type*}
    (emb : α ↪ β) (P : Finset (Finset α)) (p : Finset β → Prop) [DecidablePred p] :
    #((P.map (Finset.mapEmbedding emb).toEmbedding).filter p) =
      #(P.filter fun A ↦ p (A.map emb)) := by
  classical
  rw [filter_map, card_map]
  rfl

private lemma card_filter_mapBlocks_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (emb : α ↪ β) (P : Finset (Finset α)) (a b : α) :
    #((P.map (Finset.mapEmbedding emb).toEmbedding).filter fun B ↦ emb a ∈ B ∧ emb b ∈ B) =
      #(P.filter fun A ↦ a ∈ A ∧ b ∈ A) := by
  rw [card_filter_mapBlocks]
  congr 1
  ext A
  simp

private lemma card_filter_mapBlocks_pair_zero_left {α β : Type*} [DecidableEq β]
    (emb : α ↪ β) (P : Finset (Finset α)) {x y : β} (hx : ∀ a, emb a ≠ x) :
    #((P.map (Finset.mapEmbedding emb).toEmbedding).filter fun B ↦ x ∈ B ∧ y ∈ B) = 0 := by
  rw [card_filter_mapBlocks, card_eq_zero]
  refine eq_empty_of_forall_notMem fun A hA ↦ ?_
  obtain ⟨_, hxA, _⟩ := mem_filter.mp hA
  rcases mem_map.mp hxA with ⟨a, _, ha⟩
  exact hx a ha

private lemma card_filter_mapBlocks_pair_zero_right {α β : Type*} [DecidableEq β]
    (emb : α ↪ β) (P : Finset (Finset α)) {x y : β} (hy : ∀ a, emb a ≠ y) :
    #((P.map (Finset.mapEmbedding emb).toEmbedding).filter fun B ↦ x ∈ B ∧ y ∈ B) = 0 := by
  rw [card_filter_mapBlocks, card_eq_zero]
  refine eq_empty_of_forall_notMem fun A hA ↦ ?_
  obtain ⟨_, _, hyA⟩ := mem_filter.mp hA
  rcases mem_map.mp hyA with ⟨a, _, ha⟩
  exact hy a ha

/-- A simple holey resolvable twofold triple system $\mathrm{HRTS}(g; 3)$ on `Fin g ⊕ Fin 3`
with $3$-point hole `Sum.inr '' univ`, consisting of `g` full parallel classes partitioning
`Fin g ⊕ Fin 3` and `2` pure parallel classes partitioning `Fin g`, all pairwise block-disjoint,
covering every pair not contained in the hole twice and every hole-hole pair zero times. -/
def IsHRTS3 (g : ℕ) (fullClass : Fin g → Finset (Finset (Fin g ⊕ Fin 3)))
    (pureClass : Fin 2 → Finset (Finset (Fin g))) : Prop :=
  let classAt : Fin g ⊕ Fin 2 → Finset (Finset (Fin g ⊕ Fin 3)) :=
    Sum.elim fullClass fun j ↦
      (pureClass j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
  let blocks : Finset (Finset (Fin g ⊕ Fin 3)) := Finset.univ.biUnion classAt
  (∀ a : Fin g, IsParallelClass (fullClass a) ∧ ∀ B ∈ fullClass a, #B = 3) ∧
  (∀ j : Fin 2, IsParallelClass (pureClass j) ∧ ∀ B ∈ pureClass j, #B = 3) ∧
  (∀ k₁ k₂ : Fin g ⊕ Fin 2, k₁ ≠ k₂ → Disjoint (classAt k₁) (classAt k₂)) ∧
  (∀ x y : Fin g ⊕ Fin 3, x ≠ y →
    #{B ∈ blocks | x ∈ B ∧ y ∈ B} =
      match x, y with
      | Sum.inr _, Sum.inr _ => 0
      | _, _ => 2)

/-- Unfolding characterization of `IsHRTS3`. -/
theorem isHRTS3_iff (g : ℕ) (fullClass : Fin g → Finset (Finset (Fin g ⊕ Fin 3)))
    (pureClass : Fin 2 → Finset (Finset (Fin g))) :
    IsHRTS3 g fullClass pureClass ↔
      let classAt : Fin g ⊕ Fin 2 → Finset (Finset (Fin g ⊕ Fin 3)) :=
        Sum.elim fullClass fun j ↦
          (pureClass j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
      let blocks : Finset (Finset (Fin g ⊕ Fin 3)) := Finset.univ.biUnion classAt
      (∀ a : Fin g, IsParallelClass (fullClass a) ∧ ∀ B ∈ fullClass a, #B = 3) ∧
      (∀ j : Fin 2, IsParallelClass (pureClass j) ∧ ∀ B ∈ pureClass j, #B = 3) ∧
      (∀ k₁ k₂ : Fin g ⊕ Fin 2, k₁ ≠ k₂ → Disjoint (classAt k₁) (classAt k₂)) ∧
      (∀ x y : Fin g ⊕ Fin 3, x ≠ y →
        #{B ∈ blocks | x ∈ B ∧ y ∈ B} =
          match x, y with
          | Sum.inr _, Sum.inr _ => 0
          | _, _ => 2) := Iff.rfl

/-- Existence of a simple holey resolvable twofold triple system $\mathrm{HRTS}(g; 3)$. -/
def ExistsHRTS3 (g : ℕ) : Prop :=
  ∃ fullClass pureClass, IsHRTS3 g fullClass pureClass

/-- Unfolding characterization of `ExistsHRTS3`. -/
theorem existsHRTS3_iff (g : ℕ) :
    ExistsHRTS3 g ↔ ∃ fullClass pureClass, IsHRTS3 g fullClass pureClass := Iff.rfl

/-- Base case $g = 0$: $\mathrm{HRTS}(0; 3)$ holds vacuously with empty classes. -/
@[simp]
theorem existsHRTS3_zero : ExistsHRTS3 0 := by
  refine ⟨Fin.elim0, fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
  · intro a; exact Fin.elim0 a
  · intro j
    exact ⟨_root_.BlockDesign.isParallelClass_empty_of_isEmpty, fun _ hB ↦ (notMem_empty _ hB).elim⟩
  · intro k₁ k₂ _
    rcases k₁ with a | j₁
    · exact Fin.elim0 a
    · simp only [Sum.elim_inr, map_empty, disjoint_empty_left]
  · intro x y _
    rcases x with a | h₁
    · exact Fin.elim0 a
    · rcases y with b | h₂
      · exact Fin.elim0 b
      · have hbi : (Finset.univ : Finset (Fin 0 ⊕ Fin 2)).biUnion
            (Sum.elim (Fin.elim0 : Fin 0 → Finset (Finset (Fin 0 ⊕ Fin 3))) fun _ ↦
              (∅ : Finset (Finset (Fin 0))).map
                (Finset.mapEmbedding (Function.Embedding.inl : Fin 0 ↪ Fin 0 ⊕ Fin 3)).toEmbedding)
            = ∅ := by
          ext B
          simp only [mem_biUnion, mem_univ, true_and, notMem_empty, iff_false, not_exists]
          rintro (a | j)
          · exact Fin.elim0 a
          · simp
        rw [hbi]
        simp

private lemma hrts3_block_has_inl {g : ℕ}
    {fullClass : Fin g → Finset (Finset (Fin g ⊕ Fin 3))}
    {pureClass : Fin 2 → Finset (Finset (Fin g))}
    (h : IsHRTS3 g fullClass pureClass)
    {B : Finset (Fin g ⊕ Fin 3)}
    (hB : B ∈ (Finset.univ : Finset (Fin g ⊕ Fin 2)).biUnion
      (Sum.elim fullClass fun j ↦
        (pureClass j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)) :
    ∃ a : Fin g, Sum.inl a ∈ B := by
  have hcard : #B = 3 := by
    rcases mem_biUnion.mp hB with ⟨a | j, _, hBk⟩
    · exact (h.1 a).2 B hBk
    · rcases (mem_mapBlocks Function.Embedding.inl).mp hBk with ⟨A, hA, rfl⟩
      rw [card_map]
      exact (h.2.1 j).2 A hA
  by_contra hno
  push Not at hno
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #B)
  rcases x with a | h₁
  · exact hno a hx
  · rcases y with b | h₂
    · exact hno b hy
    · have h0 := h.2.2.2 (Sum.inr h₁) (Sum.inr h₂) hxy
      dsimp only at h0
      have hpos : 0 < #(((Finset.univ : Finset (Fin g ⊕ Fin 2)).biUnion
          (Sum.elim fullClass fun j ↦
            (pureClass j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)).filter
            (fun C ↦ Sum.inr h₁ ∈ C ∧ Sum.inr h₂ ∈ C)) :=
        card_pos.mpr ⟨B, mem_filter.mpr ⟨hB, hx, hy⟩⟩
      omega

end PartitionsAndHRTS

/-! ### Section 2: Simple 3-Frames and Frame Filling -/

section SimpleThreeFrames

/-- A simple $3$-frame of index $\lambda = 2$ and group type `g : ι → ℕ` on `Σ i : ι, Fin (g i)`:
each point `⟨i, a⟩` indexes a holey parallel class of $3$-blocks partitioning all points outside
group `i`, all holey classes are pairwise block-disjoint, every intra-group pair lies in `0`
blocks, and every cross-group pair lies in `2` blocks. -/
def IsSimpleThreeFrame {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ)
    (holeyClass : (i : ι) → Fin (g i) → Finset (Finset (Σ j : ι, Fin (g j)))) : Prop :=
  let blocks : Finset (Finset (Σ j : ι, Fin (g j))) :=
    Finset.univ.biUnion fun p : Σ i : ι, Fin (g i) ↦ holeyClass p.1 p.2
  (∀ (i : ι) (a : Fin (g i)),
    IsPartitionOf (Finset.univ.filter fun p : Σ j : ι, Fin (g j) ↦ p.1 ≠ i) (holeyClass i a) ∧
    ∀ B ∈ holeyClass i a, #B = 3) ∧
  (∀ p₁ p₂ : Σ i : ι, Fin (g i), p₁ ≠ p₂ →
    Disjoint (holeyClass p₁.1 p₁.2) (holeyClass p₂.1 p₂.2)) ∧
  (∀ p q : Σ j : ι, Fin (g j), p ≠ q →
    #{B ∈ blocks | p ∈ B ∧ q ∈ B} = if p.1 = q.1 then 0 else 2)

/-- Unfolding characterization of `IsSimpleThreeFrame`. -/
theorem isSimpleThreeFrame_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ)
    (holeyClass : (i : ι) → Fin (g i) → Finset (Finset (Σ j : ι, Fin (g j)))) :
    IsSimpleThreeFrame g holeyClass ↔
      let blocks : Finset (Finset (Σ j : ι, Fin (g j))) :=
        Finset.univ.biUnion fun p : Σ i : ι, Fin (g i) ↦ holeyClass p.1 p.2
      (∀ (i : ι) (a : Fin (g i)),
        IsPartitionOf (Finset.univ.filter fun p : Σ j : ι, Fin (g j) ↦ p.1 ≠ i)
          (holeyClass i a) ∧
        ∀ B ∈ holeyClass i a, #B = 3) ∧
      (∀ p₁ p₂ : Σ i : ι, Fin (g i), p₁ ≠ p₂ →
        Disjoint (holeyClass p₁.1 p₁.2) (holeyClass p₂.1 p₂.2)) ∧
      (∀ p q : Σ j : ι, Fin (g j), p ≠ q →
        #{B ∈ blocks | p ∈ B ∧ q ∈ B} = if p.1 = q.1 then 0 else 2) := Iff.rfl

/-- Existence of a simple $3$-frame of index $\lambda = 2$ and group type `g : ι → ℕ`. -/
def ExistsSimpleThreeFrame {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) : Prop :=
  ∃ holeyClass, IsSimpleThreeFrame g holeyClass

/-- Unfolding characterization of `ExistsSimpleThreeFrame`. -/
theorem existsSimpleThreeFrame_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) :
    ExistsSimpleThreeFrame g ↔ ∃ holeyClass, IsSimpleThreeFrame g holeyClass := Iff.rfl

private lemma frame_block_two_groups {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℕ}
    {hc : (i : ι) → Fin (g i) → Finset (Finset (Σ j : ι, Fin (g j)))}
    (hF : IsSimpleThreeFrame g hc) {B : Finset (Σ j : ι, Fin (g j))}
    (hB : B ∈ (Finset.univ : Finset (Σ i : ι, Fin (g i))).biUnion fun p ↦ hc p.1 p.2) :
    ∃ p q : Σ j : ι, Fin (g j), p ∈ B ∧ q ∈ B ∧ p.1 ≠ q.1 := by
  have hcard : #B = 3 := by
    rcases mem_biUnion.mp hB with ⟨r, _, hBr⟩
    exact (hF.1 r.1 r.2).2 B hBr
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < #B)
  refine ⟨p, q, hp, hq, fun heq ↦ ?_⟩
  have h0 := hF.2.2 p q hpq
  simp only [heq, ↓reduceIte] at h0
  have hpos : 0 < #(((Finset.univ : Finset (Σ i : ι, Fin (g i))).biUnion
      fun r ↦ hc r.1 r.2).filter fun C ↦ p ∈ C ∧ q ∈ C) :=
    card_pos.mpr ⟨B, mem_filter.mpr ⟨hB, hp, hq⟩⟩
  omega

/-- Transport a simple $3$-frame on a general fiber family `(i : ι) → α i` to
`ExistsSimpleThreeFrame g` via fiberwise equivalences `e i : α i ≃ Fin (g i)`. -/
theorem existsSimpleThreeFrame_of_fiberEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {g : ι → ℕ} (e : ∀ i, α i ≃ Fin (g i))
    (hc : (i : ι) → α i → Finset (Finset (Σ j : ι, α j)))
    (hpart : ∀ (i : ι) (a : α i),
      IsPartitionOf (Finset.univ.filter fun p : Σ j : ι, α j ↦ p.1 ≠ i) (hc i a) ∧
      ∀ B ∈ hc i a, #B = 3)
    (hdisj : ∀ p₁ p₂ : Σ i : ι, α i, p₁ ≠ p₂ → Disjoint (hc p₁.1 p₁.2) (hc p₂.1 p₂.2))
    (hpair : ∀ p q : Σ j : ι, α j, p ≠ q →
      #{B ∈ (Finset.univ : Finset (Σ i : ι, α i)).biUnion (fun r ↦ hc r.1 r.2) |
          p ∈ B ∧ q ∈ B} = if p.1 = q.1 then 0 else 2) :
    ExistsSimpleThreeFrame g := by
  let E : (Σ j : ι, α j) ≃ (Σ j : ι, Fin (g j)) := Equiv.sigmaCongrRight e
  have hEfst : ∀ p : Σ j : ι, Fin (g j), (E.symm p).1 = p.1 := fun _ ↦ rfl
  let hc' : (i : ι) → Fin (g i) → Finset (Finset (Σ j : ι, Fin (g j))) :=
    fun i a ↦ (hc i ((e i).symm a)).map (Finset.mapEmbedding E.toEmbedding).toEmbedding
  refine ⟨hc', ?_, ?_, ?_⟩
  · intro i a
    have hmap := isPartitionOf_map E.toEmbedding (hpart i ((e i).symm a)).1
    have hS : (Finset.univ.filter fun p : Σ j : ι, α j ↦ p.1 ≠ i).map E.toEmbedding =
        Finset.univ.filter fun p : Σ j : ι, Fin (g j) ↦ p.1 ≠ i := by
      ext p
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact hq
      · intro hp
        exact ⟨E.symm p, (hEfst p).symm ▸ hp, E.apply_symm_apply p⟩
    rw [hS] at hmap
    refine ⟨hmap, fun B hB ↦ ?_⟩
    rcases (mem_mapBlocks E.toEmbedding).mp hB with ⟨A, hA, rfl⟩
    rw [card_map]
    exact (hpart i ((e i).symm a)).2 A hA
  · intro p₁ p₂ hne
    have hne' : E.symm p₁ ≠ E.symm p₂ := E.symm.injective.ne hne
    have hd := hdisj (E.symm p₁) (E.symm p₂) hne'
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks E.toEmbedding).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks E.toEmbedding).mp hB₂ with ⟨A₂, hA₂, hEq⟩
    have hAeq : A₁ = A₂ := (Finset.mapEmbedding E.toEmbedding).injective hEq.symm
    exact disjoint_left.mp hd hA₁ (hAeq ▸ hA₂)
  · intro p q hpq
    let blocks := (Finset.univ : Finset (Σ i : ι, α i)).biUnion fun r ↦ hc r.1 r.2
    let blocks' := (Finset.univ : Finset (Σ i : ι, Fin (g i))).biUnion fun r ↦ hc' r.1 r.2
    have hbeq : blocks' = blocks.map (Finset.mapEmbedding E.toEmbedding).toEmbedding := by
      ext B
      simp only [blocks', blocks, hc', mem_biUnion, mem_univ, true_and, mem_mapBlocks]
      constructor
      · rintro ⟨r, A, hA, rfl⟩
        exact ⟨A, ⟨E.symm r, hA⟩, rfl⟩
      · rintro ⟨A, ⟨⟨i, a⟩, hA⟩, rfl⟩
        exact ⟨⟨i, e i a⟩, A, by simpa using hA, rfl⟩
    change #{B ∈ blocks' | p ∈ B ∧ q ∈ B} = _
    rw [hbeq]
    have hpE : p = E.toEmbedding (E.symm p) := (E.apply_symm_apply p).symm
    have hqE : q = E.toEmbedding (E.symm q) := (E.apply_symm_apply q).symm
    have hcnt : #((blocks.map (Finset.mapEmbedding E.toEmbedding).toEmbedding).filter
        fun B ↦ p ∈ B ∧ q ∈ B) = #(blocks.filter fun A ↦ E.symm p ∈ A ∧ E.symm q ∈ A) := by
      conv_lhs => rw [hpE, hqE]
      exact card_filter_mapBlocks_pair_eq E.toEmbedding blocks (E.symm p) (E.symm q)
    rw [hcnt, hpair (E.symm p) (E.symm q) (E.symm.injective.ne hpq), hEfst p, hEfst q]

/-- **Frame Filling (`HRTS` Closure)**: a simple $3$-frame of type `g : ι → ℕ` together with an
$\mathrm{HRTS}(g_i; 3)$ for every `i : ι` yields an $\mathrm{HRTS}(\sum_i g_i; 3)$. -/
theorem existsHRTS3_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ)
    (hF : ExistsSimpleThreeFrame g) (hH : ∀ i : ι, ExistsHRTS3 (g i)) :
    ExistsHRTS3 (∑ i : ι, g i) := by
  obtain ⟨hc, hF⟩ := hF
  choose fullH pureH hH using hH
  let P := Σ i : ι, Fin (g i)
  let eP : P ≃ Fin (∑ i : ι, g i) :=
    Fintype.equivFinOfCardEq (by simp [P, Fintype.card_sigma])
  let embFrame : P ↪ Fin (∑ i : ι, g i) ⊕ Fin 3 :=
    ⟨fun p ↦ Sum.inl (eP p), fun _ _ h ↦ eP.injective (Sum.inl.inj h)⟩
  let embHole : (i : ι) → (Fin (g i) ⊕ Fin 3) ↪ Fin (∑ i : ι, g i) ⊕ Fin 3 := fun i ↦
    ⟨Sum.elim (fun a ↦ Sum.inl (eP ⟨i, a⟩)) Sum.inr, by
      rintro (a₁ | h₁) (a₂ | h₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj (eP.injective (Sum.inl.inj heq))).2)
      · exact nomatch heq
      · exact nomatch heq
      · exact congrArg Sum.inr (Sum.inr.inj heq)⟩
  let embPure : (i : ι) → Fin (g i) ↪ Fin (∑ i : ι, g i) := fun i ↦
    ⟨fun a ↦ eP ⟨i, a⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (eP.injective h)).2⟩
  let fullOut : Fin (∑ i : ι, g i) → Finset (Finset (Fin (∑ i : ι, g i) ⊕ Fin 3)) := fun x ↦
    let p := eP.symm x
    (hc p.1 p.2).map (Finset.mapEmbedding embFrame).toEmbedding ∪
      (fullH p.1 p.2).map (Finset.mapEmbedding (embHole p.1)).toEmbedding
  let pureOut : Fin 2 → Finset (Finset (Fin (∑ i : ι, g i))) := fun j ↦
    Finset.univ.biUnion fun i : ι ↦
      (pureH i j).map (Finset.mapEmbedding (embPure i)).toEmbedding
  let classAt : Fin (∑ i : ι, g i) ⊕ Fin 2 → Finset (Finset (Fin (∑ i : ι, g i) ⊕ Fin 3)) :=
    Sum.elim fullOut fun j ↦
      (pureOut j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
  let frameBlocks : Finset (Finset (Fin (∑ i : ι, g i) ⊕ Fin 3)) :=
    ((Finset.univ : Finset P).biUnion fun p ↦ hc p.1 p.2).map
      (Finset.mapEmbedding embFrame).toEmbedding
  let hClassAt : (i : ι) → Fin (g i) ⊕ Fin 2 → Finset (Finset (Fin (g i) ⊕ Fin 3)) := fun i ↦
    Sum.elim (fullH i) fun j ↦
      (pureH i j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
  let hBlocks : (i : ι) → Finset (Finset (Fin (∑ i : ι, g i) ⊕ Fin 3)) := fun i ↦
    ((Finset.univ : Finset (Fin (g i) ⊕ Fin 2)).biUnion (hClassAt i)).map
      (Finset.mapEmbedding (embHole i)).toEmbedding
  have hFrameDisjH : ∀ i : ι, Disjoint frameBlocks (hBlocks i) := by
    intro i
    rw [disjoint_left]
    intro B hBf hBh
    rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
    rcases (mem_mapBlocks (embHole i)).mp hBh with ⟨C, _, hEq⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := frame_block_two_groups hF hA
    rcases mem_map.mp (hEq ▸ mem_map_of_mem embFrame hp) with ⟨up, _, hup⟩
    rcases mem_map.mp (hEq ▸ mem_map_of_mem embFrame hq) with ⟨uq, _, huq⟩
    rcases up with ap | _ <;> rcases uq with aq | _
    · have h1 : (⟨i, ap⟩ : P) = p := eP.injective (Sum.inl.inj hup)
      have h2 : (⟨i, aq⟩ : P) = q := eP.injective (Sum.inl.inj huq)
      exact hpq (by rw [← h1, ← h2])
    · exact nomatch huq
    · exact nomatch hup
    · exact nomatch hup
  have hHDisjH : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → Disjoint (hBlocks i₁) (hBlocks i₂) := by
    intro i₁ i₂ hi
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks (embHole i₁)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks (embHole i₂)).mp hB₂ with ⟨A₂, _, hEq⟩
    obtain ⟨a₁, ha₁⟩ := hrts3_block_has_inl (hH i₁) hA₁
    rcases mem_map.mp (hEq ▸ mem_map_of_mem (embHole i₁) ha₁) with ⟨u₂, _, hu₂⟩
    rcases u₂ with a₂ | _
    · exact hi (congrArg Sigma.fst (eP.injective (Sum.inl.inj hu₂))).symm
    · exact nomatch hu₂
  have hPureMap : ∀ (j : Fin 2),
      (pureOut j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding =
        (Finset.univ : Finset ι).biUnion fun i : ι ↦
          (hClassAt i (Sum.inr j)).map (Finset.mapEmbedding (embHole i)).toEmbedding := by
    intro j
    ext B
    simp only [pureOut, hClassAt, Sum.elim_inr, mem_mapBlocks, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨A, ⟨i, C, hC, rfl⟩, rfl⟩
      refine ⟨i, C.map Function.Embedding.inl, ⟨C, hC, rfl⟩, ?_⟩
      ext y; simp only [mem_map]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
    · rintro ⟨i, _, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C.map (embPure i), ⟨i, C, hC, rfl⟩, ?_⟩
      ext y; simp only [mem_map]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
  have hSubF : ∀ p : P,
      (hc p.1 p.2).map (Finset.mapEmbedding embFrame).toEmbedding ⊆ frameBlocks := fun p ↦
    map_subset_map.mpr (subset_biUnion_of_mem (fun q : P ↦ hc q.1 q.2) (mem_univ p))
  have hSubH : ∀ (i : ι) (c : Fin (g i) ⊕ Fin 2),
      (hClassAt i c).map (Finset.mapEmbedding (embHole i)).toEmbedding ⊆ hBlocks i := fun i c ↦
    map_subset_map.mpr (subset_biUnion_of_mem (hClassAt i) (mem_univ c))
  have hDisjHi : ∀ (i : ι) (c₁ c₂ : Fin (g i) ⊕ Fin 2), c₁ ≠ c₂ →
      Disjoint ((hClassAt i c₁).map (Finset.mapEmbedding (embHole i)).toEmbedding)
        ((hClassAt i c₂).map (Finset.mapEmbedding (embHole i)).toEmbedding) := by
    intro i c₁ c₂ hcne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks (embHole i)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks (embHole i)).mp hB₂ with ⟨A₂, hA₂, hEq⟩
    have hAeq : A₁ = A₂ := (Finset.mapEmbedding (embHole i)).injective hEq.symm
    exact disjoint_left.mp ((hH i).2.2.1 c₁ c₂ hcne) hA₁ (hAeq ▸ hA₂)
  refine ⟨fullOut, pureOut, ?_, ?_, ?_, ?_⟩
  · intro x
    let p := eP.symm x
    have h1 := isPartitionOf_map embFrame (hF.1 p.1 p.2).1
    have h2 := isPartitionOf_map (embHole p.1) (isPartitionOf_univ_iff.mpr ((hH p.1).1 p.2).1)
    have hdisjS : Disjoint
        ((Finset.univ.filter fun q : P ↦ q.1 ≠ p.1).map embFrame)
        ((Finset.univ : Finset (Fin (g p.1) ⊕ Fin 3)).map (embHole p.1)) := by
      rw [disjoint_left]
      intro y hy₁ hy₂
      rcases mem_map.mp hy₁ with ⟨q, hq, rfl⟩
      rcases mem_map.mp hy₂ with ⟨u, _, hu⟩
      rcases u with a | _
      · exact (mem_filter.mp hq).2 (congrArg Sigma.fst (eP.injective (Sum.inl.inj hu))).symm
      · exact nomatch hu
    have hunion : ((Finset.univ.filter fun q : P ↦ q.1 ≠ p.1).map embFrame) ∪
        ((Finset.univ : Finset (Fin (g p.1) ⊕ Fin 3)).map (embHole p.1)) = Finset.univ := by
      ext y
      simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, iff_true]
      rcases y with z | h₃
      · by_cases hfst : (eP.symm z).1 = p.1
        · right
          refine ⟨Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) hfst) (eP.symm z).2), ?_⟩
          have hsig : (⟨p.1, cast (congrArg (fun k ↦ Fin (g k)) hfst) (eP.symm z).2⟩ : P) =
              eP.symm z :=
            Sigma.ext hfst.symm (by simp)
          change Sum.inl (eP ⟨p.1, cast (congrArg (fun k ↦ Fin (g k)) hfst) (eP.symm z).2⟩) =
            Sum.inl z
          rw [hsig, eP.apply_symm_apply]
        · left
          refine ⟨eP.symm z, hfst, ?_⟩
          change Sum.inl (eP (eP.symm z)) = Sum.inl z
          rw [eP.apply_symm_apply]
      · right; exact ⟨Sum.inr h₃, rfl⟩
    refine ⟨isPartitionOf_univ_iff.mp (hunion ▸ isPartitionOf_union hdisjS h1 h2), fun B hB ↦ ?_⟩
    rcases mem_union.mp hB with hB | hB
    · rcases (mem_mapBlocks embFrame).mp hB with ⟨A, hA, rfl⟩
      rw [card_map]; exact (hF.1 p.1 p.2).2 A hA
    · rcases (mem_mapBlocks (embHole p.1)).mp hB with ⟨A, hA, rfl⟩
      rw [card_map]; exact ((hH p.1).1 p.2).2 A hA
  · intro j
    have hparts : ∀ i ∈ (Finset.univ : Finset ι),
        IsPartitionOf ((Finset.univ : Finset (Fin (g i))).map (embPure i))
          ((pureH i j).map (Finset.mapEmbedding (embPure i)).toEmbedding) := fun i _ ↦
      isPartitionOf_map (embPure i) (isPartitionOf_univ_iff.mpr ((hH i).2.1 j).1)
    have hdisjI : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        fun i ↦ (Finset.univ : Finset (Fin (g i))).map (embPure i) := by
      intro i₁ _ i₂ _ hi
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      rcases mem_map.mp hz₁ with ⟨a₁, _, rfl⟩
      rcases mem_map.mp hz₂ with ⟨a₂, _, hEq⟩
      exact hi (congrArg Sigma.fst (eP.injective hEq)).symm
    have hunion : (Finset.univ : Finset ι).biUnion
        (fun i ↦ (Finset.univ : Finset (Fin (g i))).map (embPure i)) = Finset.univ := by
      ext z
      simp only [mem_biUnion, mem_univ, mem_map, true_and, iff_true]
      exact ⟨(eP.symm z).1, (eP.symm z).2, eP.apply_symm_apply z⟩
    refine ⟨isPartitionOf_univ_iff.mp (hunion ▸ isPartitionOf_biUnion _ _ _ hdisjI hparts),
      fun B hB ↦ ?_⟩
    rcases mem_biUnion.mp hB with ⟨i, _, hBi⟩
    rcases (mem_mapBlocks (embPure i)).mp hBi with ⟨A, hA, rfl⟩
    rw [card_map]; exact ((hH i).2.1 j).2 A hA
  · intro k₁ k₂ hne
    rcases k₁ with x₁ | j₁ <;> rcases k₂ with x₂ | j₂
    · have hne' : eP.symm x₁ ≠ eP.symm x₂ :=
        eP.symm.injective.ne fun h ↦ hne (congrArg Sum.inl h)
      change Disjoint (fullOut x₁) (fullOut x₂)
      simp only [fullOut]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, (hFrameDisjH (eP.symm x₂).1).mono (hSubF _) (hSubH _ (Sum.inl _))⟩,
        ⟨(hFrameDisjH (eP.symm x₁).1).symm.mono (hSubH _ (Sum.inl _)) (hSubF _), ?_⟩⟩
      · rw [disjoint_left]
        intro B hB₁ hB₂
        rcases (mem_mapBlocks embFrame).mp hB₁ with ⟨A₁, hA₁, rfl⟩
        rcases (mem_mapBlocks embFrame).mp hB₂ with ⟨A₂, hA₂, hEq⟩
        have hAeq : A₁ = A₂ := (Finset.mapEmbedding embFrame).injective hEq.symm
        exact disjoint_left.mp (hF.2.1 (eP.symm x₁) (eP.symm x₂) hne') hA₁ (hAeq ▸ hA₂)
      · by_cases hi : (eP.symm x₁).1 = (eP.symm x₂).1
        · rcases hp₁ : eP.symm x₁ with ⟨i₁, a₁⟩
          rcases hp₂ : eP.symm x₂ with ⟨i₂, a₂⟩
          simp only [hp₁, hp₂] at hi hne' ⊢; subst hi
          exact hDisjHi i₁ (Sum.inl a₁) (Sum.inl a₂) fun h ↦
            hne' (congrArg (Sigma.mk i₁) (Sum.inl.inj h))
        · exact (hHDisjH _ _ hi).mono (hSubH _ (Sum.inl _)) (hSubH _ (Sum.inl _))
    · change Disjoint (fullOut x₁)
        ((pureOut j₂).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
      rw [hPureMap j₂]
      simp only [fullOut]
      rw [disjoint_biUnion_right]
      intro i _
      rw [disjoint_union_left]
      refine ⟨(hFrameDisjH i).mono (hSubF _) (hSubH i (Sum.inr j₂)), ?_⟩
      by_cases hi : (eP.symm x₁).1 = i
      · rcases hp₁ : eP.symm x₁ with ⟨i₁, a₁⟩
        simp only [hp₁] at hi ⊢; subst hi
        exact hDisjHi i₁ (Sum.inl a₁) (Sum.inr j₂) Sum.inl_ne_inr
      · exact (hHDisjH _ _ hi).mono (hSubH _ (Sum.inl _)) (hSubH i (Sum.inr j₂))
    · change Disjoint ((pureOut j₁).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
        (fullOut x₂)
      rw [hPureMap j₁]
      simp only [fullOut]
      rw [disjoint_biUnion_left]
      intro i _
      rw [disjoint_union_right]
      refine ⟨(hFrameDisjH i).symm.mono (hSubH i (Sum.inr j₁)) (hSubF _), ?_⟩
      by_cases hi : i = (eP.symm x₂).1
      · rcases hp₂ : eP.symm x₂ with ⟨i₂, a₂⟩
        simp only [hp₂] at hi ⊢; subst hi
        exact hDisjHi i (Sum.inr j₁) (Sum.inl a₂) Sum.inr_ne_inl
      · exact (hHDisjH _ _ hi).mono (hSubH i (Sum.inr j₁)) (hSubH _ (Sum.inl _))
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
      change Disjoint ((pureOut j₁).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
        ((pureOut j₂).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)
      rw [hPureMap j₁, hPureMap j₂, disjoint_biUnion_left]
      intro i₁ _
      rw [disjoint_biUnion_right]
      intro i₂ _
      by_cases hi : i₁ = i₂
      · subst hi
        exact hDisjHi i₁ (Sum.inr j₁) (Sum.inr j₂) fun h ↦ hj (Sum.inr.inj h)
      · exact (hHDisjH i₁ i₂ hi).mono (hSubH i₁ (Sum.inr j₁)) (hSubH i₂ (Sum.inr j₂))
  · have hAllBlocks : (Finset.univ : Finset (Fin (∑ i : ι, g i) ⊕ Fin 2)).biUnion classAt =
        frameBlocks ∪ (Finset.univ : Finset ι).biUnion hBlocks := by
      ext B
      simp only [mem_biUnion, mem_univ, true_and, mem_union, frameBlocks, hBlocks]
      constructor
      · rintro ⟨x | j, hBx⟩
        · rcases mem_union.mp hBx with hBf | hBh
          · rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
            exact Or.inl ((mem_mapBlocks _).mpr
              ⟨A, mem_biUnion.mpr ⟨eP.symm x, mem_univ _, hA⟩, rfl⟩)
          · rcases (mem_mapBlocks (embHole (eP.symm x).1)).mp hBh with ⟨A, hA, rfl⟩
            exact Or.inr ⟨(eP.symm x).1, (mem_mapBlocks _).mpr
              ⟨A, mem_biUnion.mpr ⟨Sum.inl (eP.symm x).2, mem_univ _, hA⟩, rfl⟩⟩
        · change B ∈ (pureOut j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding at hBx
          rw [hPureMap j] at hBx
          rcases mem_biUnion.mp hBx with ⟨i, _, hBi⟩
          rcases (mem_mapBlocks (embHole i)).mp hBi with ⟨A, hA, rfl⟩
          exact Or.inr ⟨i, (mem_mapBlocks _).mpr
            ⟨A, mem_biUnion.mpr ⟨Sum.inr j, mem_univ _, hA⟩, rfl⟩⟩
      · rintro (hBf | ⟨i, hBi⟩)
        · rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
          rcases mem_biUnion.mp hA with ⟨p, _, hAp⟩
          refine ⟨Sum.inl (eP p), mem_union_left _ ?_⟩
          rw [eP.symm_apply_apply]
          exact (mem_mapBlocks embFrame).mpr ⟨A, hAp, rfl⟩
        · rcases (mem_mapBlocks (embHole i)).mp hBi with ⟨A, hA, rfl⟩
          rcases mem_biUnion.mp hA with ⟨a | j, _, hAa⟩
          · refine ⟨Sum.inl (eP ⟨i, a⟩), mem_union_right _ ?_⟩
            rw [eP.symm_apply_apply]
            exact (mem_mapBlocks (embHole i)).mpr ⟨A, hAa, rfl⟩
          · refine ⟨Sum.inr j, ?_⟩
            change A.map (embHole i) ∈
              (pureOut j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
            rw [hPureMap j]
            exact mem_biUnion.mpr ⟨i, mem_univ _, (mem_mapBlocks (embHole i)).mpr ⟨A, hAa, rfl⟩⟩
    have hNoEmbHole : ∀ (i : ι) (z : Fin (∑ i : ι, g i)), (eP.symm z).1 ≠ i →
        ∀ u, embHole i u ≠ Sum.inl z := by
      intro i z hne u hu
      rcases u with a | _
      · exact hne (congrArg Sigma.fst (by
          simpa [embHole] using congrArg eP.symm (Sum.inl.inj hu))).symm
      · exact nomatch hu
    have hEmbHoleInl : ∀ (i : ι) (z : Fin (∑ i : ι, g i)) (hi : (eP.symm z).1 = i),
        embHole i (Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) hi) (eP.symm z).2)) = Sum.inl z := by
      intro i z hi
      have hsig : (⟨i, cast (congrArg (fun k ↦ Fin (g k)) hi) (eP.symm z).2⟩ : P) = eP.symm z :=
        Sigma.ext hi.symm (by simp)
      change Sum.inl (eP ⟨i, cast (congrArg (fun k ↦ Fin (g k)) hi) (eP.symm z).2⟩) = Sum.inl z
      rw [hsig, eP.apply_symm_apply]
    intro x y hxy
    change #{B ∈ (Finset.univ : Finset (Fin (∑ i : ι, g i) ⊕ Fin 2)).biUnion classAt |
      x ∈ B ∧ y ∈ B} = _
    have hFrameDisjAll : Disjoint frameBlocks ((Finset.univ : Finset ι).biUnion hBlocks) := by
      rw [disjoint_biUnion_right]; exact fun i _ ↦ hFrameDisjH i
    rw [hAllBlocks, filter_union, card_union_of_disjoint
      (hFrameDisjAll.mono (filter_subset _ _) (filter_subset _ _)),
      card_filter_biUnion_of_pairwiseDisjoint Finset.univ hBlocks
        (fun B ↦ x ∈ B ∧ y ∈ B) (fun i₁ _ i₂ _ hi ↦ hHDisjH i₁ i₂ hi)]
    rcases x with z₁ | h₁ <;> rcases y with z₂ | h₂
    · let p₁ := eP.symm z₁
      let p₂ := eP.symm z₂
      have hpne : p₁ ≠ p₂ := eP.symm.injective.ne fun h ↦ hxy (congrArg Sum.inl h)
      have hz₁ : Sum.inl z₁ = embFrame p₁ := by
        change Sum.inl z₁ = Sum.inl (eP (eP.symm z₁)); rw [eP.apply_symm_apply]
      have hz₂ : Sum.inl z₂ = embFrame p₂ := by
        change Sum.inl z₂ = Sum.inl (eP (eP.symm z₂)); rw [eP.apply_symm_apply]
      have hFcnt : #{B ∈ frameBlocks | Sum.inl z₁ ∈ B ∧ Sum.inl z₂ ∈ B} =
          if p₁.1 = p₂.1 then 0 else 2 := by
        rw [hz₁, hz₂, card_filter_mapBlocks_pair_eq]
        exact hF.2.2 p₁ p₂ hpne
      have hHcnt : ∀ i : ι, #{B ∈ hBlocks i | Sum.inl z₁ ∈ B ∧ Sum.inl z₂ ∈ B} =
          if p₁.1 = i ∧ p₂.1 = i then 2 else 0 := by
        intro i
        by_cases h1 : p₁.1 = i
        · by_cases h2 : p₂.1 = i
          · simp only [h1, h2, and_self, ↓reduceIte]
            rw [← hEmbHoleInl i z₁ h1, ← hEmbHoleInl i z₂ h2, card_filter_mapBlocks_pair_eq]
            have hane :
                (Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) h1) p₁.2) : Fin (g i) ⊕ Fin 3) ≠
                Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) h2) p₂.2) := fun h ↦
              hxy (by rw [← hEmbHoleInl i z₁ h1, ← hEmbHoleInl i z₂ h2, h])
            exact (hH i).2.2.2 _ _ hane
          · simp only [h2, and_false, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_right (embHole i) _ (hNoEmbHole i z₂ h2)
        · simp only [h1, false_and, ↓reduceIte]
          exact card_filter_mapBlocks_pair_zero_left (embHole i) _ (hNoEmbHole i z₁ h1)
      rw [hFcnt, sum_congr rfl fun i _ ↦ hHcnt i]
      by_cases h12 : p₁.1 = p₂.1
      · simp [h12]
      · simp [h12, show ∀ i : ι, ¬ (p₁.1 = i ∧ p₂.1 = i) from
          fun i ⟨h₁, h₂⟩ ↦ h12 (h₁.trans h₂.symm)]
    · have hF0 : #{B ∈ frameBlocks | Sum.inl z₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 0 :=
        card_filter_mapBlocks_pair_zero_right embFrame _ fun _ h ↦ nomatch h
      have hHcnt : ∀ i : ι, #{B ∈ hBlocks i | Sum.inl z₁ ∈ B ∧ Sum.inr h₂ ∈ B} =
          if (eP.symm z₁).1 = i then 2 else 0 := by
        intro i
        by_cases h1 : (eP.symm z₁).1 = i
        · simp only [h1, ↓reduceIte]
          rw [← hEmbHoleInl i z₁ h1,
            show (Sum.inr h₂ : Fin (∑ i : ι, g i) ⊕ Fin 3) = embHole i (Sum.inr h₂) from rfl,
            card_filter_mapBlocks_pair_eq]
          exact (hH i).2.2.2 _ _ Sum.inl_ne_inr
        · simp only [h1, ↓reduceIte]
          exact card_filter_mapBlocks_pair_zero_left (embHole i) _ (hNoEmbHole i z₁ h1)
      rw [hF0, zero_add, sum_congr rfl fun i _ ↦ hHcnt i]
      simp
    · have hF0 : #{B ∈ frameBlocks | Sum.inr h₁ ∈ B ∧ Sum.inl z₂ ∈ B} = 0 :=
        card_filter_mapBlocks_pair_zero_left embFrame _ fun _ h ↦ nomatch h
      have hHcnt : ∀ i : ι, #{B ∈ hBlocks i | Sum.inr h₁ ∈ B ∧ Sum.inl z₂ ∈ B} =
          if (eP.symm z₂).1 = i then 2 else 0 := by
        intro i
        by_cases h2 : (eP.symm z₂).1 = i
        · simp only [h2, ↓reduceIte]
          rw [← hEmbHoleInl i z₂ h2,
            show (Sum.inr h₁ : Fin (∑ i : ι, g i) ⊕ Fin 3) = embHole i (Sum.inr h₁) from rfl,
            card_filter_mapBlocks_pair_eq]
          exact (hH i).2.2.2 _ _ Sum.inr_ne_inl
        · simp only [h2, ↓reduceIte]
          exact card_filter_mapBlocks_pair_zero_right (embHole i) _ (hNoEmbHole i z₂ h2)
      rw [hF0, zero_add, sum_congr rfl fun i _ ↦ hHcnt i]
      simp
    · have hF0 : #{B ∈ frameBlocks | Sum.inr h₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 0 :=
        card_filter_mapBlocks_pair_zero_left embFrame _ fun _ h ↦ nomatch h
      rw [hF0, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show (Sum.inr h₁ : Fin (∑ i : ι, g i) ⊕ Fin 3) = embHole i (Sum.inr h₁) from rfl,
        show (Sum.inr h₂ : Fin (∑ i : ι, g i) ⊕ Fin 3) = embHole i (Sum.inr h₂) from rfl,
        card_filter_mapBlocks_pair_eq]
      exact (hH i).2.2.2 (Sum.inr h₁) (Sum.inr h₂) fun h ↦ hxy (congrArg Sum.inr (Sum.inr.inj h))

/-- **Frame Filling (`RTS` Production)**: a simple $3$-frame of type `g : ι → ℕ`, a distinguished
index `i₀ : ι` with an $\mathrm{RTS}(g_{i_0} + 3, 2)$, and an $\mathrm{HRTS}(g_i; 3)$ for every
`i ≠ i₀` yield a simple resolvable twofold triple system $\mathrm{RTS}((\sum_i g_i) + 3, 2)$. -/
theorem existsRTS2_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) (i₀ : ι)
    (hF : ExistsSimpleThreeFrame g)
    (hR : ExistsRTS2 (g i₀ + 3))
    (hH : ∀ i : ι, i ≠ i₀ → ExistsHRTS3 (g i)) :
    ExistsRTS2 ((∑ i : ι, g i) + 3) := by
  obtain ⟨hc, hF⟩ := hF
  have hR' : ∃ blocks : Finset (Finset (Fin (g i₀) ⊕ Fin 3)),
      IsTripleSystem (g i₀ + 3) 2 blocks ∧ IsResolvable blocks :=
    (exists_rts2_of_card_eq_iff (by simp)).mpr hR
  obtain ⟨rBlocks, hrTS, hrClasses, hrRes⟩ := hR'
  have hrCard : #hrClasses = g i₀ + 2 := by
    have hcEq := hrTS.card_classes_eq hrRes (by omega)
    omega
  let eC : Fin (g i₀) ⊕ Fin 2 ≃ hrClasses :=
    (Fintype.equivFinOfCardEq (n := g i₀ + 2) (by simp)).trans
      (Fintype.equivFinOfCardEq (n := g i₀ + 2) (by simp [hrCard])).symm
  let rClass : Fin (g i₀) ⊕ Fin 2 → Finset (Finset (Fin (g i₀) ⊕ Fin 3)) := fun k ↦ (eC k).1
  have hrPar : ∀ k, IsParallelClass (rClass k) ∧ ∀ B ∈ rClass k, #B = 3 := fun k ↦
    ⟨hrRes.2.1 (eC k).1 (eC k).2, fun B hB ↦
      hrTS.2.1 B ((_root_.BlockDesign.isResolution_iff_forall.mp hrRes).2.2.2.1 _ (eC k).2 hB)⟩
  have hrDisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (rClass k₁) (rClass k₂) := fun k₁ k₂ hne ↦
    hrRes.2.2.1 (eC k₁).2 (eC k₂).2 fun h ↦ hne (eC.injective (Subtype.ext h))
  have hrBi : (Finset.univ : Finset (Fin (g i₀) ⊕ Fin 2)).biUnion rClass = rBlocks := by
    rw [← (_root_.BlockDesign.isResolution_iff.mp hrRes).2.2.2]
    ext B
    simp only [mem_biUnion, mem_univ, true_and, id_eq, rClass]
    exact ⟨fun ⟨k, hB⟩ ↦ ⟨(eC k).1, (eC k).2, hB⟩,
      fun ⟨C, hC, hB⟩ ↦ ⟨eC.symm ⟨C, hC⟩, by simpa using hB⟩⟩
  have hrPair : ∀ x y : Fin (g i₀) ⊕ Fin 3, x ≠ y → #{B ∈ rBlocks | x ∈ B ∧ y ∈ B} = 2 := by
    intro x y hxy
    have h2 := (_root_.BlockDesign.isTripleSystem_iff.mp hrTS).2.2 {x, y} (card_pair hxy)
    convert h2 using 2
    ext B; simp [insert_subset_iff]
  have hH' : ∀ i : ι, ∃ fullH pureH, i ≠ i₀ → IsHRTS3 (g i) fullH pureH := by
    intro i
    by_cases hi : i = i₀
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun h ↦ absurd hi h⟩
    · obtain ⟨f, p, h⟩ := hH i hi
      exact ⟨f, p, fun _ ↦ h⟩
  choose fullH pureH hH using hH'
  let P := Σ i : ι, Fin (g i)
  let W := P ⊕ Fin 3
  let embFrame : P ↪ W := Function.Embedding.inl
  let embHole : (i : ι) → (Fin (g i) ⊕ Fin 3) ↪ W := fun i ↦
    ⟨Sum.elim (fun a ↦ Sum.inl ⟨i, a⟩) Sum.inr, by
      rintro (a₁ | h₁) (a₂ | h₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2)
      · exact nomatch heq
      · exact nomatch heq
      · exact congrArg Sum.inr (Sum.inr.inj heq)⟩
  let embPure : (i : ι) → Fin (g i) ↪ W := fun i ↦
    ⟨fun a ↦ Sum.inl ⟨i, a⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩
  let classOut : P ⊕ Fin 2 → Finset (Finset W) :=
    Sum.elim
      (fun p ↦ (hc p.1 p.2).map (Finset.mapEmbedding embFrame).toEmbedding ∪
        if h : p.1 = i₀ then
          (rClass (Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) h) p.2))).map
            (Finset.mapEmbedding (embHole i₀)).toEmbedding
        else
          (fullH p.1 p.2).map (Finset.mapEmbedding (embHole p.1)).toEmbedding)
      (fun j ↦ (rClass (Sum.inr j)).map (Finset.mapEmbedding (embHole i₀)).toEmbedding ∪
        (Finset.univ.erase i₀).biUnion fun i ↦
          (pureH i j).map (Finset.mapEmbedding (embPure i)).toEmbedding)
  let frameBlocks : Finset (Finset W) :=
    ((Finset.univ : Finset P).biUnion fun p ↦ hc p.1 p.2).map
      (Finset.mapEmbedding embFrame).toEmbedding
  let rBlocksW : Finset (Finset W) :=
    rBlocks.map (Finset.mapEmbedding (embHole i₀)).toEmbedding
  let hClassAt : (i : ι) → Fin (g i) ⊕ Fin 2 → Finset (Finset (Fin (g i) ⊕ Fin 3)) := fun i ↦
    Sum.elim (fullH i) fun j ↦
      (pureH i j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
  let hBlocks : (i : ι) → Finset (Finset W) := fun i ↦
    ((Finset.univ : Finset (Fin (g i) ⊕ Fin 2)).biUnion (hClassAt i)).map
      (Finset.mapEmbedding (embHole i)).toEmbedding
  have hFrameDisjEmb : ∀ (i : ι) (S : Finset (Finset (Fin (g i) ⊕ Fin 3))),
      Disjoint frameBlocks (S.map (Finset.mapEmbedding (embHole i)).toEmbedding) := by
    intro i S
    rw [disjoint_left]
    intro B hBf hBh
    rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
    rcases (mem_mapBlocks (embHole i)).mp hBh with ⟨C, _, hEq⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := frame_block_two_groups hF hA
    rcases mem_map.mp (hEq ▸ mem_map_of_mem embFrame hp) with ⟨up, _, hup⟩
    rcases mem_map.mp (hEq ▸ mem_map_of_mem embFrame hq) with ⟨uq, _, huq⟩
    rcases up with ap | _ <;> rcases uq with aq | _
    · have h1 : (⟨i, ap⟩ : P) = p := Sum.inl.inj hup
      have h2 : (⟨i, aq⟩ : P) = q := Sum.inl.inj huq
      exact hpq (by rw [← h1, ← h2])
    · exact nomatch huq
    · exact nomatch hup
    · exact nomatch hup
  have hRDisjH : ∀ i : ι, i ≠ i₀ → Disjoint rBlocksW (hBlocks i) := by
    intro i hi
    rw [disjoint_left]
    intro B hBr hBh
    rcases (mem_mapBlocks (embHole i₀)).mp hBr with ⟨A₀, _, rfl⟩
    rcases (mem_mapBlocks (embHole i)).mp hBh with ⟨A, hA, hEq⟩
    obtain ⟨a, ha⟩ := hrts3_block_has_inl (hH i hi) hA
    rcases mem_map.mp (hEq.symm ▸ mem_map_of_mem (embHole i) ha) with ⟨u₀, _, hu₀⟩
    rcases u₀ with a₀ | _
    · exact hi (congrArg Sigma.fst (Sum.inl.inj hu₀)).symm
    · exact nomatch hu₀
  have hHDisjH : ∀ i₁ i₂ : ι, i₁ ≠ i₀ → i₂ ≠ i₀ → i₁ ≠ i₂ →
      Disjoint (hBlocks i₁) (hBlocks i₂) := by
    intro i₁ i₂ hi₁ _ hi
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks (embHole i₁)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks (embHole i₂)).mp hB₂ with ⟨A₂, _, hEq⟩
    obtain ⟨a₁, ha₁⟩ := hrts3_block_has_inl (hH i₁ hi₁) hA₁
    rcases mem_map.mp (hEq ▸ mem_map_of_mem (embHole i₁) ha₁) with ⟨u₂, _, hu₂⟩
    rcases u₂ with a₂ | _
    · exact hi (congrArg Sigma.fst (Sum.inl.inj hu₂)).symm
    · exact nomatch hu₂
  have hPureMapW : ∀ (i : ι) (j : Fin 2),
      (pureH i j).map (Finset.mapEmbedding (embPure i)).toEmbedding =
        (hClassAt i (Sum.inr j)).map (Finset.mapEmbedding (embHole i)).toEmbedding := by
    intro i j
    ext B
    simp only [hClassAt, Sum.elim_inr, mem_mapBlocks]
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨C.map Function.Embedding.inl, ⟨C, hC, rfl⟩, ?_⟩
      ext y; simp only [mem_map]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C, hC, ?_⟩
      ext y; simp only [mem_map]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hParOut : ∀ k : P ⊕ Fin 2, IsParallelClass (classOut k) ∧ ∀ B ∈ classOut k, #B = 3 := by
    rintro (p | j)
    · have h1 := isPartitionOf_map embFrame (hF.1 p.1 p.2).1
      have hdisjS : Disjoint
          ((Finset.univ.filter fun q : P ↦ q.1 ≠ p.1).map embFrame)
          ((Finset.univ : Finset (Fin (g p.1) ⊕ Fin 3)).map (embHole p.1)) := by
        rw [disjoint_left]
        intro y hy₁ hy₂
        rcases mem_map.mp hy₁ with ⟨q, hq, rfl⟩
        rcases mem_map.mp hy₂ with ⟨u, _, hu⟩
        rcases u with a | _
        · exact (mem_filter.mp hq).2 (congrArg Sigma.fst (Sum.inl.inj hu)).symm
        · exact nomatch hu
      have hunion : ((Finset.univ.filter fun q : P ↦ q.1 ≠ p.1).map embFrame) ∪
          ((Finset.univ : Finset (Fin (g p.1) ⊕ Fin 3)).map (embHole p.1)) = Finset.univ := by
        ext y
        simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, iff_true]
        rcases y with q | h₃
        · by_cases hq : q.1 = p.1
          · right
            refine ⟨Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) hq) q.2), ?_⟩
            have hsig : (⟨p.1, cast (congrArg (fun k ↦ Fin (g k)) hq) q.2⟩ : P) = q :=
              Sigma.ext hq.symm (by simp)
            change Sum.inl (⟨p.1, cast (congrArg (fun k ↦ Fin (g k)) hq) q.2⟩ : P) = Sum.inl q
            rw [hsig]
          · left; exact ⟨q, hq, rfl⟩
        · right; exact ⟨Sum.inr h₃, rfl⟩
      by_cases hp : p.1 = i₀
      · rcases p with ⟨i, a⟩
        simp only at hp; subst hp
        have h2 := isPartitionOf_map (embHole i)
          (isPartitionOf_univ_iff.mpr (hrPar (Sum.inl a)).1)
        have hEq : classOut (Sum.inl ⟨i, a⟩) =
            (hc i a).map (Finset.mapEmbedding embFrame).toEmbedding ∪
              (rClass (Sum.inl a)).map (Finset.mapEmbedding (embHole i)).toEmbedding := by
          simp [classOut]
        rw [hEq]
        refine ⟨isPartitionOf_univ_iff.mp (hunion ▸ isPartitionOf_union hdisjS h1 h2),
          fun B hB ↦ ?_⟩
        rcases mem_union.mp hB with hB | hB
        · rcases (mem_mapBlocks embFrame).mp hB with ⟨A, hA, rfl⟩
          rw [card_map]; exact (hF.1 i a).2 A hA
        · rcases (mem_mapBlocks (embHole i)).mp hB with ⟨A, hA, rfl⟩
          rw [card_map]; exact (hrPar (Sum.inl a)).2 A hA
      · have h2 := isPartitionOf_map (embHole p.1)
          (isPartitionOf_univ_iff.mpr ((hH p.1 hp).1 p.2).1)
        have hEq : classOut (Sum.inl p) =
            (hc p.1 p.2).map (Finset.mapEmbedding embFrame).toEmbedding ∪
              (fullH p.1 p.2).map (Finset.mapEmbedding (embHole p.1)).toEmbedding := by
          simp [classOut, hp]
        rw [hEq]
        refine ⟨isPartitionOf_univ_iff.mp (hunion ▸ isPartitionOf_union hdisjS h1 h2),
          fun B hB ↦ ?_⟩
        rcases mem_union.mp hB with hB | hB
        · rcases (mem_mapBlocks embFrame).mp hB with ⟨A, hA, rfl⟩
          rw [card_map]; exact (hF.1 p.1 p.2).2 A hA
        · rcases (mem_mapBlocks (embHole p.1)).mp hB with ⟨A, hA, rfl⟩
          rw [card_map]; exact ((hH p.1 hp).1 p.2).2 A hA
    · have h1 := isPartitionOf_map (embHole i₀)
        (isPartitionOf_univ_iff.mpr (hrPar (Sum.inr j)).1)
      have hparts : ∀ i ∈ Finset.univ.erase i₀,
          IsPartitionOf ((Finset.univ : Finset (Fin (g i))).map (embPure i))
            ((pureH i j).map (Finset.mapEmbedding (embPure i)).toEmbedding) := fun i hi ↦
        isPartitionOf_map (embPure i)
          (isPartitionOf_univ_iff.mpr ((hH i (ne_of_mem_erase hi)).2.1 j).1)
      have hdisjI : ((Finset.univ.erase i₀ : Finset ι) : Set ι).PairwiseDisjoint
          fun i ↦ (Finset.univ : Finset (Fin (g i))).map (embPure i) := by
        intro i₁ _ i₂ _ hi
        rw [Function.onFun, disjoint_left]
        intro y hy₁ hy₂
        rcases mem_map.mp hy₁ with ⟨a₁, _, rfl⟩
        rcases mem_map.mp hy₂ with ⟨a₂, _, hEq⟩
        exact hi (congrArg Sigma.fst (Sum.inl.inj hEq)).symm
      have h2 := isPartitionOf_biUnion _ _ _ hdisjI hparts
      have hdisjS : Disjoint
          ((Finset.univ : Finset (Fin (g i₀) ⊕ Fin 3)).map (embHole i₀))
          ((Finset.univ.erase i₀).biUnion
            fun i ↦ (Finset.univ : Finset (Fin (g i))).map (embPure i)) := by
        rw [disjoint_left]
        intro y hy₁ hy₂
        rcases mem_map.mp hy₁ with ⟨u, _, rfl⟩
        rcases mem_biUnion.mp hy₂ with ⟨i, hi, hyi⟩
        rcases mem_map.mp hyi with ⟨a, _, heq⟩
        rcases u with a₀ | _
        · exact ne_of_mem_erase hi (congrArg Sigma.fst (Sum.inl.inj heq))
        · exact nomatch heq
      have hunion : ((Finset.univ : Finset (Fin (g i₀) ⊕ Fin 3)).map (embHole i₀)) ∪
          ((Finset.univ.erase i₀).biUnion
            fun i ↦ (Finset.univ : Finset (Fin (g i))).map (embPure i)) = Finset.univ := by
        ext y
        simp only [mem_union, mem_map, mem_biUnion, mem_erase, mem_univ, true_and, iff_true]
        rcases y with q | h₃
        · by_cases hq : q.1 = i₀
          · left
            refine ⟨Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) hq) q.2), ?_⟩
            have hsig : (⟨i₀, cast (congrArg (fun k ↦ Fin (g k)) hq) q.2⟩ : P) = q :=
              Sigma.ext hq.symm (by simp)
            change Sum.inl (⟨i₀, cast (congrArg (fun k ↦ Fin (g k)) hq) q.2⟩ : P) = Sum.inl q
            rw [hsig]
          · right; exact ⟨q.1, ⟨hq, trivial⟩, q.2, rfl⟩
        · left; exact ⟨Sum.inr h₃, rfl⟩
      refine ⟨isPartitionOf_univ_iff.mp (hunion ▸ isPartitionOf_union hdisjS h1 h2),
        fun B hB ↦ ?_⟩
      rcases mem_union.mp hB with hB | hB
      · rcases (mem_mapBlocks (embHole i₀)).mp hB with ⟨A, hA, rfl⟩
        rw [card_map]; exact (hrPar (Sum.inr j)).2 A hA
      · rcases mem_biUnion.mp hB with ⟨i, hi, hBi⟩
        rcases (mem_mapBlocks (embPure i)).mp hBi with ⟨A, hA, rfl⟩
        rw [card_map]; exact ((hH i (ne_of_mem_erase hi)).2.1 j).2 A hA
  have hSubR : ∀ c : Fin (g i₀) ⊕ Fin 2,
      (rClass c).map (Finset.mapEmbedding (embHole i₀)).toEmbedding ⊆ rBlocksW := fun c ↦
    map_subset_map.mpr (hrBi ▸ subset_biUnion_of_mem rClass (mem_univ c))
  have hSubH : ∀ (i : ι) (c : Fin (g i) ⊕ Fin 2),
      (hClassAt i c).map (Finset.mapEmbedding (embHole i)).toEmbedding ⊆ hBlocks i := fun i c ↦
    map_subset_map.mpr (subset_biUnion_of_mem (hClassAt i) (mem_univ c))
  have hSubF : ∀ p : P,
      (hc p.1 p.2).map (Finset.mapEmbedding embFrame).toEmbedding ⊆ frameBlocks := fun p ↦
    map_subset_map.mpr (subset_biUnion_of_mem (fun q : P ↦ hc q.1 q.2) (mem_univ p))
  have hDisjR : ∀ c₁ c₂ : Fin (g i₀) ⊕ Fin 2, c₁ ≠ c₂ →
      Disjoint ((rClass c₁).map (Finset.mapEmbedding (embHole i₀)).toEmbedding)
        ((rClass c₂).map (Finset.mapEmbedding (embHole i₀)).toEmbedding) := by
    intro c₁ c₂ hcne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks (embHole i₀)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks (embHole i₀)).mp hB₂ with ⟨A₂, hA₂, hEq⟩
    have hAeq : A₁ = A₂ := (Finset.mapEmbedding (embHole i₀)).injective hEq.symm
    exact disjoint_left.mp (hrDisj c₁ c₂ hcne) hA₁ (hAeq ▸ hA₂)
  have hDisjHi : ∀ (i : ι), i ≠ i₀ → ∀ c₁ c₂ : Fin (g i) ⊕ Fin 2, c₁ ≠ c₂ →
      Disjoint ((hClassAt i c₁).map (Finset.mapEmbedding (embHole i)).toEmbedding)
        ((hClassAt i c₂).map (Finset.mapEmbedding (embHole i)).toEmbedding) := by
    intro i hi c₁ c₂ hcne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases (mem_mapBlocks (embHole i)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_mapBlocks (embHole i)).mp hB₂ with ⟨A₂, hA₂, hEq⟩
    have hAeq : A₁ = A₂ := (Finset.mapEmbedding (embHole i)).injective hEq.symm
    exact disjoint_left.mp ((hH i hi).2.2.1 c₁ c₂ hcne) hA₁ (hAeq ▸ hA₂)
  have hClassDisj : ∀ k₁ k₂ : P ⊕ Fin 2, k₁ ≠ k₂ → Disjoint (classOut k₁) (classOut k₂) := by
    intro k₁ k₂ hne
    rcases k₁ with p₁ | j₁ <;> rcases k₂ with p₂ | j₂
    · have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg Sum.inl h)
      simp only [classOut, Sum.elim_inl]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_left]
        intro B hB₁ hB₂
        rcases (mem_mapBlocks embFrame).mp hB₁ with ⟨A₁, hA₁, rfl⟩
        rcases (mem_mapBlocks embFrame).mp hB₂ with ⟨A₂, hA₂, hEq⟩
        have hAeq : A₁ = A₂ := (Finset.mapEmbedding embFrame).injective hEq.symm
        exact disjoint_left.mp (hF.2.1 p₁ p₂ hpne) hA₁ (hAeq ▸ hA₂)
      · by_cases h2 : p₂.1 = i₀ <;> simp only [h2, ↓reduceDIte]
        · exact (hFrameDisjEmb i₀ _).mono (hSubF p₁) subset_rfl
        · exact (hFrameDisjEmb p₂.1 _).mono (hSubF p₁) subset_rfl
      · by_cases h1 : p₁.1 = i₀ <;> simp only [h1, ↓reduceDIte]
        · exact (hFrameDisjEmb i₀ _).symm.mono subset_rfl (hSubF p₂)
        · exact (hFrameDisjEmb p₁.1 _).symm.mono subset_rfl (hSubF p₂)
      · by_cases h1 : p₁.1 = i₀ <;> by_cases h2 : p₂.1 = i₀ <;> simp only [h1, h2, ↓reduceDIte]
        · rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
          simp only at h1 h2 hpne ⊢; subst h1; subst h2
          exact hDisjR (Sum.inl a₁) (Sum.inl a₂) fun h ↦ hpne (by cases h; rfl)
        · exact (hRDisjH p₂.1 h2).mono (hSubR _) (hSubH p₂.1 (Sum.inl p₂.2))
        · exact (hRDisjH p₁.1 h1).symm.mono (hSubH p₁.1 (Sum.inl p₁.2)) (hSubR _)
        · by_cases hi : p₁.1 = p₂.1
          · rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
            simp only at h1 h2 hi hpne ⊢; subst hi
            exact hDisjHi i₁ h1 (Sum.inl a₁) (Sum.inl a₂) fun h ↦
              hpne (congrArg (Sigma.mk i₁) (Sum.inl.inj h))
          · exact (hHDisjH p₁.1 p₂.1 h1 h2 hi).mono
              (hSubH p₁.1 (Sum.inl p₁.2)) (hSubH p₂.1 (Sum.inl p₂.2))
    · simp only [classOut, Sum.elim_inl, Sum.elim_inr]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨(hFrameDisjEmb i₀ _).mono (hSubF p₁) subset_rfl, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_biUnion_right]
        intro i _
        rw [hPureMapW i j₂]
        exact (hFrameDisjEmb i _).mono (hSubF p₁) subset_rfl
      · by_cases h1 : p₁.1 = i₀ <;> simp only [h1, ↓reduceDIte]
        · exact hDisjR (Sum.inl _) (Sum.inr j₂) Sum.inl_ne_inr
        · exact (hRDisjH p₁.1 h1).symm.mono (hSubH p₁.1 (Sum.inl p₁.2)) (hSubR _)
      · rw [disjoint_biUnion_right]
        intro i hi
        rw [hPureMapW i j₂]
        have hi0 : i ≠ i₀ := ne_of_mem_erase hi
        by_cases h1 : p₁.1 = i₀ <;> simp only [h1, ↓reduceDIte]
        · exact (hRDisjH i hi0).mono (hSubR _) (hSubH i (Sum.inr j₂))
        · by_cases heq : p₁.1 = i
          · rcases p₁ with ⟨i₁, a₁⟩
            simp only at h1 heq ⊢; subst heq
            exact hDisjHi i₁ h1 (Sum.inl a₁) (Sum.inr j₂) Sum.inl_ne_inr
          · exact (hHDisjH p₁.1 i h1 hi0 heq).mono
              (hSubH p₁.1 (Sum.inl p₁.2)) (hSubH i (Sum.inr j₂))
    · simp only [classOut, Sum.elim_inl, Sum.elim_inr]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨(hFrameDisjEmb i₀ _).symm.mono subset_rfl (hSubF p₂), ?_⟩, ⟨?_, ?_⟩⟩
      · by_cases h2 : p₂.1 = i₀ <;> simp only [h2, ↓reduceDIte]
        · exact hDisjR (Sum.inr j₁) (Sum.inl _) Sum.inr_ne_inl
        · exact (hRDisjH p₂.1 h2).mono (hSubR _) (hSubH p₂.1 (Sum.inl p₂.2))
      · rw [disjoint_biUnion_left]
        intro i _
        rw [hPureMapW i j₁]
        exact (hFrameDisjEmb i _).symm.mono subset_rfl (hSubF p₂)
      · rw [disjoint_biUnion_left]
        intro i hi
        rw [hPureMapW i j₁]
        have hi0 : i ≠ i₀ := ne_of_mem_erase hi
        by_cases h2 : p₂.1 = i₀ <;> simp only [h2, ↓reduceDIte]
        · exact (hRDisjH i hi0).symm.mono (hSubH i (Sum.inr j₁)) (hSubR _)
        · by_cases heq : i = p₂.1
          · rcases p₂ with ⟨i₂, a₂⟩
            simp only at h2 heq ⊢; subst heq
            exact hDisjHi i h2 (Sum.inr j₁) (Sum.inl a₂) Sum.inr_ne_inl
          · exact (hHDisjH i p₂.1 hi0 h2 heq).mono
              (hSubH i (Sum.inr j₁)) (hSubH p₂.1 (Sum.inl p₂.2))
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
      simp only [classOut, Sum.elim_inr]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨hDisjR (Sum.inr j₁) (Sum.inr j₂) (fun h ↦ hj (Sum.inr.inj h)), ?_⟩, ⟨?_, ?_⟩⟩
      · rw [disjoint_biUnion_right]
        intro i hi
        rw [hPureMapW i j₂]
        exact (hRDisjH i (ne_of_mem_erase hi)).mono (hSubR _) (hSubH i (Sum.inr j₂))
      · rw [disjoint_biUnion_left]
        intro i hi
        rw [hPureMapW i j₁]
        exact (hRDisjH i (ne_of_mem_erase hi)).symm.mono (hSubH i (Sum.inr j₁)) (hSubR _)
      · rw [disjoint_biUnion_left]
        intro i₁ hi₁
        rw [disjoint_biUnion_right]
        intro i₂ hi₂
        rw [hPureMapW i₁ j₁, hPureMapW i₂ j₂]
        by_cases heq : i₁ = i₂
        · subst heq
          exact hDisjHi i₁ (ne_of_mem_erase hi₁) (Sum.inr j₁) (Sum.inr j₂) fun h ↦
            hj (Sum.inr.inj h)
        · exact (hHDisjH i₁ i₂ (ne_of_mem_erase hi₁) (ne_of_mem_erase hi₂) heq).mono
            (hSubH i₁ (Sum.inr j₁)) (hSubH i₂ (Sum.inr j₂))
  let blocksW : Finset (Finset W) := (Finset.univ : Finset (P ⊕ Fin 2)).biUnion classOut
  have hAllBlocks : blocksW =
      frameBlocks ∪ (rBlocksW ∪ (Finset.univ.erase i₀).biUnion hBlocks) := by
    ext B
    simp only [blocksW, mem_biUnion, mem_univ, true_and, mem_union, frameBlocks, rBlocksW, hBlocks]
    constructor
    · rintro ⟨p | j, hB⟩
      · rcases mem_union.mp hB with hBf | hB'
        · rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
          exact Or.inl ((mem_mapBlocks _).mpr ⟨A, mem_biUnion.mpr ⟨p, mem_univ _, hA⟩, rfl⟩)
        · split_ifs at hB' with hp
          · rcases (mem_mapBlocks (embHole i₀)).mp hB' with ⟨A, hA, rfl⟩
            exact Or.inr (Or.inl ((mem_mapBlocks _).mpr
              ⟨A, hrBi ▸ mem_biUnion.mpr ⟨Sum.inl _, mem_univ _, hA⟩, rfl⟩))
          · rcases (mem_mapBlocks (embHole p.1)).mp hB' with ⟨A, hA, rfl⟩
            exact Or.inr (Or.inr ⟨p.1, mem_erase.mpr ⟨hp, mem_univ _⟩, (mem_mapBlocks _).mpr
              ⟨A, mem_biUnion.mpr ⟨Sum.inl p.2, mem_univ _, hA⟩, rfl⟩⟩)
      · rcases mem_union.mp hB with hBr | hBh
        · rcases (mem_mapBlocks (embHole i₀)).mp hBr with ⟨A, hA, rfl⟩
          exact Or.inr (Or.inl ((mem_mapBlocks _).mpr
            ⟨A, hrBi ▸ mem_biUnion.mpr ⟨Sum.inr j, mem_univ _, hA⟩, rfl⟩))
        · rcases mem_biUnion.mp hBh with ⟨i, hi, hBi⟩
          rw [hPureMapW i j] at hBi
          rcases (mem_mapBlocks (embHole i)).mp hBi with ⟨A, hA, rfl⟩
          exact Or.inr (Or.inr ⟨i, hi, (mem_mapBlocks _).mpr
            ⟨A, mem_biUnion.mpr ⟨Sum.inr j, mem_univ _, hA⟩, rfl⟩⟩)
    · rintro (hBf | hR' | ⟨i, hi, hBi⟩)
      · rcases (mem_mapBlocks embFrame).mp hBf with ⟨A, hA, rfl⟩
        rcases mem_biUnion.mp hA with ⟨p, _, hAp⟩
        exact ⟨Sum.inl p, mem_union_left _ ((mem_mapBlocks _).mpr ⟨A, hAp, rfl⟩)⟩
      · rcases (mem_mapBlocks (embHole i₀)).mp hR' with ⟨A, hA, rfl⟩
        rw [← hrBi] at hA
        rcases mem_biUnion.mp hA with ⟨a | j, _, hAa⟩
        · exact ⟨Sum.inl ⟨i₀, a⟩, mem_union_right _ (by
            simp only [↓reduceDIte, cast_eq]; exact (mem_mapBlocks _).mpr ⟨A, hAa, rfl⟩)⟩
        · exact ⟨Sum.inr j, mem_union_left _ ((mem_mapBlocks _).mpr ⟨A, hAa, rfl⟩)⟩
      · rcases (mem_mapBlocks (embHole i)).mp hBi with ⟨A, hA, rfl⟩
        rcases mem_biUnion.mp hA with ⟨a | j, _, hAa⟩
        · exact ⟨Sum.inl ⟨i, a⟩, mem_union_right _ (by
            simp only [ne_of_mem_erase hi, ↓reduceDIte]
            exact (mem_mapBlocks _).mpr ⟨A, hAa, rfl⟩)⟩
        · refine ⟨Sum.inr j, mem_union_right _ (mem_biUnion.mpr ⟨i, hi, ?_⟩)⟩
          rw [hPureMapW i j]
          exact (mem_mapBlocks _).mpr ⟨A, hAa, rfl⟩
  have hNoEmbHole : ∀ (i : ι) (p : P), p.1 ≠ i → ∀ u, embHole i u ≠ Sum.inl p := by
    intro i p hne u hu
    rcases u with a | _
    · exact hne (congrArg Sigma.fst (Sum.inl.inj hu)).symm
    · exact nomatch hu
  have hEmbHoleInl : ∀ (i : ι) (p : P) (hi : p.1 = i),
      embHole i (Sum.inl (cast (congrArg (fun k ↦ Fin (g k)) hi) p.2)) = Sum.inl p := by
    intro i p hi
    have hsig : (⟨i, cast (congrArg (fun k ↦ Fin (g k)) hi) p.2⟩ : P) = p :=
      Sigma.ext hi.symm (by simp)
    change Sum.inl (⟨i, cast (congrArg (fun k ↦ Fin (g k)) hi) p.2⟩ : P) = Sum.inl p
    rw [hsig]
  refine (exists_rts2_of_card_eq_iff (X := W) (by simp [W, P, Fintype.card_sigma])).mp
    ⟨blocksW, ?_, ?_⟩
  · rw [_root_.BlockDesign.isTripleSystem_iff]
    refine ⟨by simp [W, P, Fintype.card_sigma], fun B hB ↦ ?_, fun S hS ↦ ?_⟩
    · rcases mem_biUnion.mp hB with ⟨k, _, hBk⟩
      exact (hParOut k).2 B hBk
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
      have hfilt : blocksW.filter ({x, y} ⊆ ·) = blocksW.filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
        ext B; simp [insert_subset_iff]
      have hFrameDisjRest :
          Disjoint frameBlocks (rBlocksW ∪ (Finset.univ.erase i₀).biUnion hBlocks) := by
        rw [disjoint_union_right, disjoint_biUnion_right]
        exact ⟨hFrameDisjEmb i₀ _, fun i _ ↦ hFrameDisjEmb i _⟩
      have hRDisjRest : Disjoint rBlocksW ((Finset.univ.erase i₀).biUnion hBlocks) := by
        rw [disjoint_biUnion_right]
        exact fun i hi ↦ hRDisjH i (ne_of_mem_erase hi)
      rw [hfilt, hAllBlocks, filter_union, card_union_of_disjoint
        (hFrameDisjRest.mono (filter_subset _ _) (filter_subset _ _)),
        filter_union, card_union_of_disjoint
        (hRDisjRest.mono (filter_subset _ _) (filter_subset _ _)),
        card_filter_biUnion_of_pairwiseDisjoint (Finset.univ.erase i₀) hBlocks
          (fun B ↦ x ∈ B ∧ y ∈ B)
          (fun i₁ hi₁ i₂ hi₂ hi ↦ hHDisjH i₁ i₂ (ne_of_mem_erase hi₁) (ne_of_mem_erase hi₂) hi)]
      rcases x with p₁ | h₁ <;> rcases y with p₂ | h₂
      · have hpne : p₁ ≠ p₂ := fun h ↦ hxy (congrArg Sum.inl h)
        have hFcnt : #{B ∈ frameBlocks | Sum.inl p₁ ∈ B ∧ Sum.inl p₂ ∈ B} =
            if p₁.1 = p₂.1 then 0 else 2 := by
          change #{B ∈ frameBlocks | embFrame p₁ ∈ B ∧ embFrame p₂ ∈ B} = _
          rw [card_filter_mapBlocks_pair_eq]
          exact hF.2.2 p₁ p₂ hpne
        have hRcnt : #{B ∈ rBlocksW | Sum.inl p₁ ∈ B ∧ Sum.inl p₂ ∈ B} =
            if p₁.1 = i₀ ∧ p₂.1 = i₀ then 2 else 0 := by
          by_cases h1 : p₁.1 = i₀
          · by_cases h2 : p₂.1 = i₀
            · simp only [h1, h2, and_self, ↓reduceIte]
              rw [← hEmbHoleInl i₀ p₁ h1, ← hEmbHoleInl i₀ p₂ h2, card_filter_mapBlocks_pair_eq]
              exact hrPair _ _ fun h ↦
                hxy (by rw [← hEmbHoleInl i₀ p₁ h1, ← hEmbHoleInl i₀ p₂ h2, h])
            · simp only [h2, and_false, ↓reduceIte]
              exact card_filter_mapBlocks_pair_zero_right (embHole i₀) _ (hNoEmbHole i₀ p₂ h2)
          · simp only [h1, false_and, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_left (embHole i₀) _ (hNoEmbHole i₀ p₁ h1)
        have hHcnt : ∀ i ∈ Finset.univ.erase i₀,
            #{B ∈ hBlocks i | Sum.inl p₁ ∈ B ∧ Sum.inl p₂ ∈ B} =
            if p₁.1 = i ∧ p₂.1 = i then 2 else 0 := by
          intro i hi
          by_cases h1 : p₁.1 = i
          · by_cases h2 : p₂.1 = i
            · simp only [h1, h2, and_self, ↓reduceIte]
              rw [← hEmbHoleInl i p₁ h1, ← hEmbHoleInl i p₂ h2, card_filter_mapBlocks_pair_eq]
              exact (hH i (ne_of_mem_erase hi)).2.2.2 _ _ fun h ↦
                hxy (by rw [← hEmbHoleInl i p₁ h1, ← hEmbHoleInl i p₂ h2, h])
            · simp only [h2, and_false, ↓reduceIte]
              exact card_filter_mapBlocks_pair_zero_right (embHole i) _ (hNoEmbHole i p₂ h2)
          · simp only [h1, false_and, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_left (embHole i) _ (hNoEmbHole i p₁ h1)
        rw [hFcnt, hRcnt, sum_congr rfl hHcnt]
        by_cases h12 : p₁.1 = p₂.1
        · by_cases hi0 : p₂.1 = i₀
          · simp [h12, hi0]
          · simp [h12, hi0, mem_erase]
        · simp [h12, show ∀ i : ι, ¬ (p₁.1 = i ∧ p₂.1 = i) from
            fun i ⟨h₁, h₂⟩ ↦ h12 (h₁.trans h₂.symm)]
      · have hF0 : #{B ∈ frameBlocks | Sum.inl p₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 0 :=
          card_filter_mapBlocks_pair_zero_right embFrame _ fun _ h ↦ nomatch h
        have hRcnt : #{B ∈ rBlocksW | Sum.inl p₁ ∈ B ∧ Sum.inr h₂ ∈ B} =
            if p₁.1 = i₀ then 2 else 0 := by
          by_cases h1 : p₁.1 = i₀
          · simp only [h1, ↓reduceIte]
            rw [← hEmbHoleInl i₀ p₁ h1,
              show (Sum.inr h₂ : W) = embHole i₀ (Sum.inr h₂) from rfl,
              card_filter_mapBlocks_pair_eq]
            exact hrPair _ _ Sum.inl_ne_inr
          · simp only [h1, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_left (embHole i₀) _ (hNoEmbHole i₀ p₁ h1)
        have hHcnt : ∀ i ∈ Finset.univ.erase i₀,
            #{B ∈ hBlocks i | Sum.inl p₁ ∈ B ∧ Sum.inr h₂ ∈ B} =
            if p₁.1 = i then 2 else 0 := by
          intro i hi
          by_cases h1 : p₁.1 = i
          · simp only [h1, ↓reduceIte]
            rw [← hEmbHoleInl i p₁ h1,
              show (Sum.inr h₂ : W) = embHole i (Sum.inr h₂) from rfl,
              card_filter_mapBlocks_pair_eq]
            exact (hH i (ne_of_mem_erase hi)).2.2.2 _ _ Sum.inl_ne_inr
          · simp only [h1, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_left (embHole i) _ (hNoEmbHole i p₁ h1)
        rw [hF0, zero_add, hRcnt, sum_congr rfl hHcnt]
        by_cases hi0 : p₁.1 = i₀ <;> simp [hi0, mem_erase]
      · have hF0 : #{B ∈ frameBlocks | Sum.inr h₁ ∈ B ∧ Sum.inl p₂ ∈ B} = 0 :=
          card_filter_mapBlocks_pair_zero_left embFrame _ fun _ h ↦ nomatch h
        have hRcnt : #{B ∈ rBlocksW | Sum.inr h₁ ∈ B ∧ Sum.inl p₂ ∈ B} =
            if p₂.1 = i₀ then 2 else 0 := by
          by_cases h2 : p₂.1 = i₀
          · simp only [h2, ↓reduceIte]
            rw [← hEmbHoleInl i₀ p₂ h2,
              show (Sum.inr h₁ : W) = embHole i₀ (Sum.inr h₁) from rfl,
              card_filter_mapBlocks_pair_eq]
            exact hrPair _ _ Sum.inr_ne_inl
          · simp only [h2, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_right (embHole i₀) _ (hNoEmbHole i₀ p₂ h2)
        have hHcnt : ∀ i ∈ Finset.univ.erase i₀,
            #{B ∈ hBlocks i | Sum.inr h₁ ∈ B ∧ Sum.inl p₂ ∈ B} =
            if p₂.1 = i then 2 else 0 := by
          intro i hi
          by_cases h2 : p₂.1 = i
          · simp only [h2, ↓reduceIte]
            rw [← hEmbHoleInl i p₂ h2,
              show (Sum.inr h₁ : W) = embHole i (Sum.inr h₁) from rfl,
              card_filter_mapBlocks_pair_eq]
            exact (hH i (ne_of_mem_erase hi)).2.2.2 _ _ Sum.inr_ne_inl
          · simp only [h2, ↓reduceIte]
            exact card_filter_mapBlocks_pair_zero_right (embHole i) _ (hNoEmbHole i p₂ h2)
        rw [hF0, zero_add, hRcnt, sum_congr rfl hHcnt]
        by_cases hi0 : p₂.1 = i₀ <;> simp [hi0, mem_erase]
      · have hF0 : #{B ∈ frameBlocks | Sum.inr h₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 0 :=
          card_filter_mapBlocks_pair_zero_left embFrame _ fun _ h ↦ nomatch h
        have hR2 : #{B ∈ rBlocksW | Sum.inr h₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 2 := by
          rw [show (Sum.inr h₁ : W) = embHole i₀ (Sum.inr h₁) from rfl,
            show (Sum.inr h₂ : W) = embHole i₀ (Sum.inr h₂) from rfl,
            card_filter_mapBlocks_pair_eq]
          exact hrPair (Sum.inr h₁) (Sum.inr h₂) fun h ↦ hxy (congrArg Sum.inr (Sum.inr.inj h))
        have hH0 : ∑ i ∈ Finset.univ.erase i₀,
            #{B ∈ hBlocks i | Sum.inr h₁ ∈ B ∧ Sum.inr h₂ ∈ B} = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [show (Sum.inr h₁ : W) = embHole i (Sum.inr h₁) from rfl,
            show (Sum.inr h₂ : W) = embHole i (Sum.inr h₂) from rfl,
            card_filter_mapBlocks_pair_eq]
          exact (hH i (ne_of_mem_erase hi)).2.2.2 (Sum.inr h₁) (Sum.inr h₂) fun h ↦
            hxy (congrArg Sum.inr (Sum.inr.inj h))
        rw [hF0, hR2, hH0]
  · refine ⟨(Finset.univ : Finset (P ⊕ Fin 2)).image classOut, ?_⟩
    rw [_root_.BlockDesign.isResolution_iff]
    refine ⟨⟨classOut (Sum.inr 0), mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_, ?_⟩
    · intro C hC
      rcases mem_image.mp hC with ⟨k, _, rfl⟩
      exact (hParOut k).1
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases mem_image.mp (mem_coe.mp hC₁) with ⟨k₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hC₂) with ⟨k₂, _, rfl⟩
      exact hClassDisj k₁ k₂ fun h ↦ hne (congrArg classOut h)
    · ext B
      simp only [blocksW, mem_biUnion, mem_image, mem_univ, true_and, id_eq]
      exact ⟨fun ⟨_, ⟨k, rfl⟩, hB⟩ ↦ ⟨k, hB⟩, fun ⟨k, hB⟩ ↦ ⟨classOut k, ⟨k, rfl⟩, hB⟩⟩

end SimpleThreeFrames

end PaperLib.BlockDesign
