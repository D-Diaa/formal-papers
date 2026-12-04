module

public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth
public import PaperLib.Combinatorics.StructuralDecomposition.TrigraphTwinWidth
public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.StructuralDecomposition.ConvexTwinWidth

/-!
# Twin-Width Bounds from Clique-Width and Bipartite Complementation

This module proves under standard Lean axioms that bounded clique-width implies bounded twin-width
(`SimpleGraph.HasCliqueWidth G k → SimpleGraph.HasTwinWidthLe G (2 * k)`), via monochromatic weak
partition contraction sequences along a clique-width expression, and that bipartite complementation
of a colored bipartite graph increases twin-width by at most `2`.

## Main results

* `PaperLib.SimpleGraph.hasTwinWidthLe_of_hasCliqueWidth`: every simple graph of clique-width at
  most `k` has twin-width at most `2 * k`.
* `PaperLib.SimpleGraph.hasTwinWidthLe_bipCompl`: if a colored bipartite graph `G` has twin-width
  at most `d`, then its bipartite complement `G.bipCompl` has twin-width at most `d + 2`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 4.2, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

open Set

/-! ### 1. Concatenating Weak Partition Sequences -/

private def appendWeakSeq {α : Type*} {m₁ m₂ : ℕ}
    (P₁ : Fin (m₁ + 1) → α) (P₂ : Fin (m₂ + 1) → α) : Fin (m₁ + m₂ + 1) → α :=
  fun i ↦ if h : i.1 ≤ m₁ then P₁ ⟨i.1, by omega⟩ else P₂ ⟨i.1 - m₁, by omega⟩

private lemma appendWeakSeq_zero {α : Type*} {m₁ m₂ : ℕ}
    (P₁ : Fin (m₁ + 1) → α) (P₂ : Fin (m₂ + 1) → α) :
    appendWeakSeq P₁ P₂ 0 = P₁ 0 := by
  simp [appendWeakSeq]

private lemma appendWeakSeq_last {α : Type*} {m₁ m₂ : ℕ}
    {P₁ : Fin (m₁ + 1) → α} {P₂ : Fin (m₂ + 1) → α}
    (hjoin : P₁ (Fin.last m₁) = P₂ 0) :
    appendWeakSeq P₁ P₂ (Fin.last (m₁ + m₂)) = P₂ (Fin.last m₂) := by
  dsimp only [appendWeakSeq, Fin.val_last]
  split_ifs with h
  · have hm₂ : m₂ = 0 := by omega
    subst hm₂
    simpa [Fin.last] using hjoin
  · congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    omega

private lemma appendWeakSeq_step {V : Type*} {m₁ m₂ : ℕ}
    {P₁ : Fin (m₁ + 1) → Set (Set V)} {P₂ : Fin (m₂ + 1) → Set (Set V)}
    (hjoin : P₁ (Fin.last m₁) = P₂ 0)
    (h1 : ∀ i : Fin m₁, P₁ i.succ = P₁ i.castSucc ∨
      _root_.Trigraph.IsMergeStep (P₁ i.castSucc) (P₁ i.succ))
    (h2 : ∀ i : Fin m₂, P₂ i.succ = P₂ i.castSucc ∨
      _root_.Trigraph.IsMergeStep (P₂ i.castSucc) (P₂ i.succ)) :
    ∀ i : Fin (m₁ + m₂),
      appendWeakSeq P₁ P₂ i.succ = appendWeakSeq P₁ P₂ i.castSucc ∨
        _root_.Trigraph.IsMergeStep (appendWeakSeq P₁ P₂ i.castSucc)
          (appendWeakSeq P₁ P₂ i.succ) := by
  intro i
  dsimp only [appendWeakSeq, Fin.val_succ, Fin.val_castSucc]
  by_cases hi1 : i.1 + 1 ≤ m₁
  · have hi0 : i.1 ≤ m₁ := by omega
    simp only [hi1, hi0, ↓reduceDIte]
    exact h1 ⟨i.1, by omega⟩
  · by_cases hi0 : i.1 ≤ m₁
    · have hieq : i.1 = m₁ := by omega
      simp only [hi1, hi0, ↓reduceDIte]
      have hL : (⟨i.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext hieq
      have hR : (⟨i.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨0, by omega⟩ : Fin m₂).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hL, hjoin, hR]
      exact h2 ⟨0, by omega⟩
    · simp only [hi1, hi0, ↓reduceDIte]
      have hL : (⟨i.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨i.1 - m₁, by omega⟩ : Fin m₂).castSucc :=
        Fin.ext rfl
      have hR : (⟨i.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨i.1 - m₁, by omega⟩ : Fin m₂).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hL, hR]
      exact h2 ⟨i.1 - m₁, by omega⟩

private lemma appendWeakSeq_prop {α : Type*} {m₁ m₂ : ℕ} {P : α → Prop}
    {P₁ : Fin (m₁ + 1) → α} {P₂ : Fin (m₂ + 1) → α}
    (h1 : ∀ i, P (P₁ i)) (h2 : ∀ i, P (P₂ i)) :
    ∀ i, P (appendWeakSeq P₁ P₂ i) := by
  intro i
  dsimp only [appendWeakSeq]
  split_ifs
  · exact h1 _
  · exact h2 _

/-! ### 2. Monochromatic Weak Partition Contraction Sequences for Clique-Width Expressions -/

private def cwLabelPart {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) (l : Fin k) : Set e.Vertex :=
  {v : e.Vertex | e.label v = l}

private def cwLabelPartition {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) : Set (Set e.Vertex) :=
  {S : Set e.Vertex | S.Nonempty ∧ ∃ l : Fin k, S = cwLabelPart e l}

private lemma isPartition_cwLabelPartition {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) :
    Setoid.IsPartition (cwLabelPartition e) := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro _ ⟨_, l₁, rfl⟩ _ ⟨_, l₂, rfl⟩ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact hne (congrArg (cwLabelPart e) (hv1.symm.trans hv2))
  · intro v
    exact ⟨cwLabelPart e (e.label v), ⟨⟨v, rfl⟩, e.label v, rfl⟩, rfl⟩
  · rintro ⟨hne, _⟩
    exact hne.ne_empty rfl

private lemma ncard_cwLabelPartition_le {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) :
    (cwLabelPartition e).ncard ≤ k := by
  have hsub : cwLabelPartition e ⊆ Set.range (cwLabelPart e) := by
    rintro S ⟨_, l, rfl⟩
    exact ⟨l, rfl⟩
  calc (cwLabelPartition e).ncard
      ≤ (Set.range (cwLabelPart e)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ = ((cwLabelPart e) '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le Set.finite_univ
    _ = k := by simp

private lemma isRedDegBounded_of_ncard_le {V : Type*} {G : SimpleGraph V} {parts : Set (Set V)}
    {d : ℕ} (hfin : parts.Finite) (hcard : parts.ncard ≤ d + 1) :
    (G.quotientTrigraph parts).IsRedDegBounded d := by
  have : Finite parts := hfin.to_subtype
  refine _root_.Trigraph.isRedDegBounded_of_card_le_add_one (G.quotientTrigraph parts) ?_
  simpa [Nat.card_coe_set_eq] using hcard

private lemma isRedDegBounded_mono_red {V : Type*} {G₁ G₂ : SimpleGraph V} {parts : Set (Set V)}
    {d : ℕ} (hred : ∀ A B : parts, (G₂.quotientTrigraph parts).Red A B →
      (G₁.quotientTrigraph parts).Red A B)
    (h1 : (G₁.quotientTrigraph parts).IsRedDegBounded d) :
    (G₂.quotientTrigraph parts).IsRedDegBounded d := by
  rw [_root_.Trigraph.isRedDegBounded_iff] at h1 ⊢
  intro A
  obtain ⟨hfin, hcard⟩ := h1 A
  have hsub : (G₂.quotientTrigraph parts).redNeighborSet A ⊆
      (G₁.quotientTrigraph parts).redNeighborSet A := fun B hB ↦ hred A B hB
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

private def sumLiftLeft {V W : Type*} (parts₁ : Set (Set V)) (parts₂ : Set (Set W)) :
    Set (Set (V ⊕ W)) :=
  (fun A : Set V ↦ (Sum.inl '' A : Set (V ⊕ W))) '' parts₁ ∪
    (fun B : Set W ↦ (Sum.inr '' B : Set (V ⊕ W))) '' parts₂

private lemma isMergeStep_sumLiftLeft_left {V W : Type*}
    {P₁ P₁' : Set (Set V)} (P₂ : Set (Set W))
    (hP₁ : Setoid.IsPartition P₁) (_hP₂ : Setoid.IsPartition P₂)
    (hm : _root_.Trigraph.IsMergeStep P₁ P₁') :
    _root_.Trigraph.IsMergeStep (sumLiftLeft P₁ P₂) (sumLiftLeft P₁' P₂) := by
  obtain ⟨A, hA, B, hB, hAB, rfl⟩ := _root_.Trigraph.isMergeStep_iff.mp hm
  have hinjL : Function.Injective (fun S : Set V ↦ (Sum.inl '' S : Set (V ⊕ W))) :=
    fun _ _ h ↦ Set.image_injective.mpr Sum.inl_injective h
  have hdisjLR : ∀ (S : Set V) (T : Set W), S ∈ P₁ → T ∈ P₂ →
      (Sum.inl '' S : Set (V ⊕ W)) ≠ Sum.inr '' T := by
    intro S T hS _ heq
    obtain ⟨v, hv⟩ := _root_.Trigraph.nonempty_of_mem_partition hP₁ hS
    have hmem : (Sum.inl v : V ⊕ W) ∈ Sum.inr '' T := heq ▸ ⟨v, hv, rfl⟩
    rcases hmem with ⟨_, _, h⟩; cases h
  rw [_root_.Trigraph.isMergeStep_iff]
  refine ⟨Sum.inl '' A, Or.inl ⟨A, hA, rfl⟩, Sum.inl '' B, Or.inl ⟨B, hB, rfl⟩, hinjL.ne hAB, ?_⟩
  ext S
  simp only [sumLiftLeft, _root_.Trigraph.mem_mergeParts_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨C, rfl | ⟨hC, hCA, hCB⟩, rfl⟩ | ⟨D, hD, rfl⟩)
    · exact Or.inl (Set.image_union Sum.inl A B)
    · exact Or.inr ⟨Or.inl ⟨C, hC, rfl⟩, hinjL.ne hCA, hinjL.ne hCB⟩
    · exact Or.inr ⟨Or.inr ⟨D, hD, rfl⟩, (hdisjLR A D hA hD).symm, (hdisjLR B D hB hD).symm⟩
  · rintro (rfl | ⟨⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩, hneA, hneB⟩)
    · exact Or.inl ⟨A ∪ B, Or.inl rfl, Set.image_union Sum.inl A B⟩
    · exact Or.inl ⟨C, Or.inr ⟨hC, fun h ↦ hneA (congrArg _ h), fun h ↦ hneB (congrArg _ h)⟩, rfl⟩
    · exact Or.inr ⟨D, hD, rfl⟩

private lemma isMergeStep_sumLiftLeft_right {V W : Type*}
    (P₁ : Set (Set V)) {P₂ P₂' : Set (Set W)}
    (hP₁ : Setoid.IsPartition P₁) (_hP₂ : Setoid.IsPartition P₂)
    (hm : _root_.Trigraph.IsMergeStep P₂ P₂') :
    _root_.Trigraph.IsMergeStep (sumLiftLeft P₁ P₂) (sumLiftLeft P₁ P₂') := by
  obtain ⟨A, hA, B, hB, hAB, rfl⟩ := _root_.Trigraph.isMergeStep_iff.mp hm
  have hinjR : Function.Injective (fun S : Set W ↦ (Sum.inr '' S : Set (V ⊕ W))) :=
    fun _ _ h ↦ Set.image_injective.mpr Sum.inr_injective h
  have hdisjLR : ∀ (S : Set V) (T : Set W), S ∈ P₁ → T ∈ P₂ →
      (Sum.inl '' S : Set (V ⊕ W)) ≠ Sum.inr '' T := by
    intro S T hS _ heq
    obtain ⟨v, hv⟩ := _root_.Trigraph.nonempty_of_mem_partition hP₁ hS
    have hmem : (Sum.inl v : V ⊕ W) ∈ Sum.inr '' T := heq ▸ ⟨v, hv, rfl⟩
    rcases hmem with ⟨_, _, h⟩; cases h
  rw [_root_.Trigraph.isMergeStep_iff]
  refine ⟨Sum.inr '' A, Or.inr ⟨A, hA, rfl⟩, Sum.inr '' B, Or.inr ⟨B, hB, rfl⟩, hinjR.ne hAB, ?_⟩
  ext S
  simp only [sumLiftLeft, _root_.Trigraph.mem_mergeParts_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨C, hC, rfl⟩ | ⟨D, rfl | ⟨hD, hDA, hDB⟩, rfl⟩)
    · exact Or.inr ⟨Or.inl ⟨C, hC, rfl⟩, hdisjLR C A hC hA, hdisjLR C B hC hB⟩
    · exact Or.inl (Set.image_union Sum.inr A B)
    · exact Or.inr ⟨Or.inr ⟨D, hD, rfl⟩, hinjR.ne hDA, hinjR.ne hDB⟩
  · rintro (rfl | ⟨⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩, hneA, hneB⟩)
    · exact Or.inr ⟨A ∪ B, Or.inl rfl, Set.image_union Sum.inr A B⟩
    · exact Or.inl ⟨C, hC, rfl⟩
    · exact Or.inr ⟨D, Or.inr ⟨hD, fun h ↦ hneA (congrArg _ h), fun h ↦ hneB (congrArg _ h)⟩, rfl⟩

private lemma isRedDegBounded_sum_sumLiftLeft {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {P₁ : Set (Set V)} {P₂ : Set (Set W)} {d : ℕ}
    (h1 : (G₁.quotientTrigraph P₁).IsRedDegBounded d)
    (h2 : (G₂.quotientTrigraph P₂).IsRedDegBounded d) :
    ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).IsRedDegBounded d := by
  rw [_root_.Trigraph.isRedDegBounded_iff] at h1 h2 ⊢
  rintro ⟨S, ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩⟩
  · obtain ⟨hfin, hcard⟩ := h1 ⟨A, hA⟩
    let φ : P₁ → sumLiftLeft P₁ P₂ := fun X ↦ ⟨Sum.inl '' X.1, Or.inl ⟨X.1, X.2, rfl⟩⟩
    have hsub : ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).redNeighborSet
        ⟨Sum.inl '' A, Or.inl ⟨A, hA, rfl⟩⟩ ⊆
        φ '' (G₁.quotientTrigraph P₁).redNeighborSet ⟨A, hA⟩ := by
      rintro ⟨T, ⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩⟩ hred
      · change ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).Red _ _ at hred
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hred
        obtain ⟨hne, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, hadj⟩,
          ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hnadj⟩⟩ := hred
        refine ⟨⟨C, hC⟩, ?_, rfl⟩
        change (G₁.quotientTrigraph P₁).Red _ _
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff]
        exact ⟨fun h ↦ hne (Subtype.ext (congrArg (fun S ↦ Sum.inl '' S) (congrArg Subtype.val h))),
          ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnadj⟩⟩
      · change ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).Red _ _ at hred
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hred
        obtain ⟨_, ⟨_, ⟨x₁, _, rfl⟩, _, ⟨y₁, _, rfl⟩, hadj⟩, _⟩ := hred
        simp at hadj
    exact ⟨(hfin.image φ).subset hsub,
      (Set.ncard_le_ncard hsub (hfin.image φ)).trans (Set.ncard_image_le hfin |>.trans hcard)⟩
  · obtain ⟨hfin, hcard⟩ := h2 ⟨B, hB⟩
    let φ : P₂ → sumLiftLeft P₁ P₂ := fun Y ↦ ⟨Sum.inr '' Y.1, Or.inr ⟨Y.1, Y.2, rfl⟩⟩
    have hsub : ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).redNeighborSet
        ⟨Sum.inr '' B, Or.inr ⟨B, hB, rfl⟩⟩ ⊆
        φ '' (G₂.quotientTrigraph P₂).redNeighborSet ⟨B, hB⟩ := by
      rintro ⟨T, ⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩⟩ hred
      · change ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).Red _ _ at hred
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hred
        obtain ⟨_, ⟨_, ⟨x₁, _, rfl⟩, _, ⟨y₁, _, rfl⟩, hadj⟩, _⟩ := hred
        simp at hadj
      · change ((G₁ ⊕g G₂).quotientTrigraph (sumLiftLeft P₁ P₂)).Red _ _ at hred
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hred
        obtain ⟨hne, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, hadj⟩,
          ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hnadj⟩⟩ := hred
        refine ⟨⟨D, hD⟩, ?_, rfl⟩
        change (G₂.quotientTrigraph P₂).Red _ _
        rw [_root_.SimpleGraph.quotientTrigraph_red_iff]
        exact ⟨fun h ↦ hne (Subtype.ext (congrArg (fun S ↦ Sum.inr '' S) (congrArg Subtype.val h))),
          ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnadj⟩⟩
    exact ⟨(hfin.image φ).subset hsub,
      (Set.ncard_le_ncard hsub (hfin.image φ)).trans (Set.ncard_image_le hfin |>.trans hcard)⟩

private lemma exists_cw_monochromatic_weakSeq {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) :
    ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set e.Vertex)),
      P 0 = _root_.Trigraph.discretePartition e.Vertex ∧
      P (Fin.last m) = cwLabelPartition e ∧
      (∀ i : Fin m, P i.succ = P i.castSucc ∨
        _root_.Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
      (∀ i : Fin (m + 1), (e.graph.quotientTrigraph (P i)).IsRedDegBounded (2 * k)) ∧
      (∀ i : Fin (m + 1), ∀ A ∈ P i, ∃ l : Fin k, ∀ v ∈ A, e.label v = l) := by
  induction e with
  | empty =>
    refine ⟨0, fun _ ↦ _root_.Trigraph.discretePartition _, rfl, ?_, fun i ↦ i.elim0,
      fun _ ↦ _root_.Trigraph.isRedDegBounded_of_subsingleton _ _, fun _ A hA ↦ ?_⟩
    · ext S; simp only [_root_.Trigraph.mem_discretePartition_iff, cwLabelPartition,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, _⟩ ↦ x.elim, fun ⟨⟨x, _⟩, _⟩ ↦ x.elim⟩
    · obtain ⟨x, _⟩ := _root_.Trigraph.mem_discretePartition_iff.mp hA
      exact x.elim
  | vertex l =>
    have hsub1 : Subsingleton (_root_.Trigraph.discretePartition Unit) :=
      ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ by
        obtain ⟨x, rfl⟩ := _root_.Trigraph.mem_discretePartition_iff.mp hA
        obtain ⟨y, rfl⟩ := _root_.Trigraph.mem_discretePartition_iff.mp hB
        exact Subtype.ext (by simp [Subsingleton.elim x y])⟩
    refine ⟨0, fun _ ↦ _root_.Trigraph.discretePartition Unit, rfl, ?_, fun i ↦ i.elim0,
      fun _ ↦ _root_.Trigraph.isRedDegBounded_of_subsingleton _ _, fun _ A hA ↦ ?_⟩
    · ext S
      simp only [_root_.Trigraph.mem_discretePartition_iff, cwLabelPartition, cwLabelPart,
        Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_vertex]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨x, rfl⟩, l, by ext y; simp⟩
      · rintro ⟨⟨x, _⟩, l', rfl⟩
        have hll : l = l' := by simpa using ‹x ∈ {v : Unit | l = l'}›
        subst hll
        exact ⟨(), by ext y; simp⟩
    · obtain ⟨x, rfl⟩ := _root_.Trigraph.mem_discretePartition_iff.mp hA
      exact ⟨l, fun _ _ ↦ rfl⟩
  | union e₁ e₂ ih₁ ih₂ =>
    obtain ⟨m₁, P₁, hP₁0, hP₁last, hP₁step, hP₁red, hP₁mono⟩ := ih₁
    obtain ⟨m₂, P₂, hP₂0, hP₂last, hP₂step, hP₂red, hP₂mono⟩ := ih₂
    have hP₁part : ∀ i, Setoid.IsPartition (P₁ i) := fun i ↦ by
      induction i using Fin.induction with
      | zero => rw [hP₁0]; exact _root_.Trigraph.isPartition_discretePartition _
      | succ i ih =>
        rcases hP₁step i with h | h
        · rw [h]; exact ih
        · exact h.isPartition ih
    have hP₂part : ∀ i, Setoid.IsPartition (P₂ i) := fun i ↦ by
      induction i using Fin.induction with
      | zero => rw [hP₂0]; exact _root_.Trigraph.isPartition_discretePartition _
      | succ i ih =>
        rcases hP₂step i with h | h
        · rw [h]; exact ih
        · exact h.isPartition ih
    -- Stage 1: contract `e₁` while `e₂` stays discrete
    let S₁ : Fin (m₁ + 1) → Set (Set (e₁.Vertex ⊕ e₂.Vertex)) :=
      fun i ↦ sumLiftLeft (P₁ i) (_root_.Trigraph.discretePartition e₂.Vertex)
    -- Stage 2: contract `e₂` while `e₁` stays at `cwLabelPartition e₁`
    let S₂ : Fin (m₂ + 1) → Set (Set (e₁.Vertex ⊕ e₂.Vertex)) :=
      fun j ↦ sumLiftLeft (cwLabelPartition e₁) (P₂ j)
    -- Stage 3: merge matching label classes for `l.1 = 0, ..., k - 1`
    let mergedL (l : Fin k) : Set (e₁.Vertex ⊕ e₂.Vertex) :=
      Sum.inl '' cwLabelPart e₁ l ∪ Sum.inr '' cwLabelPart e₂ l
    let S₃ : Fin (k + 1) → Set (Set (e₁.Vertex ⊕ e₂.Vertex)) := fun t ↦
      {S | S.Nonempty ∧
        ((∃ l : Fin k, l.1 < t.1 ∧ S = mergedL l) ∨
         (∃ l : Fin k, t.1 ≤ l.1 ∧ S = Sum.inl '' cwLabelPart e₁ l) ∨
         (∃ l : Fin k, t.1 ≤ l.1 ∧ S = Sum.inr '' cwLabelPart e₂ l))}
    have hS₁0 : S₁ 0 = _root_.Trigraph.discretePartition (e₁.Vertex ⊕ e₂.Vertex) := by
      ext S
      simp only [S₁, hP₁0, sumLiftLeft, Set.mem_union, Set.mem_image,
        _root_.Trigraph.mem_discretePartition_iff]
      constructor
      · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl x, by simp⟩
        · exact ⟨Sum.inr y, by simp⟩
      · rintro ⟨x | y, rfl⟩
        · exact Or.inl ⟨{x}, ⟨x, rfl⟩, by simp⟩
        · exact Or.inr ⟨{y}, ⟨y, rfl⟩, by simp⟩
    have hS₁₂ : S₁ (Fin.last m₁) = S₂ 0 := by simp [S₁, S₂, hP₁last, hP₂0]
    have hS₂₃ : S₂ (Fin.last m₂) = S₃ 0 := by
      ext S
      simp only [S₂, S₃, hP₂last, sumLiftLeft, cwLabelPartition, Set.mem_union, Set.mem_image,
        Set.mem_ofPred_eq, Fin.val_zero, Nat.not_lt_zero, false_and, exists_false, false_or,
        Nat.zero_le, true_and]
      constructor
      · rintro (⟨A, ⟨hAne, l, rfl⟩, rfl⟩ | ⟨B, ⟨hBne, l, rfl⟩, rfl⟩)
        · exact ⟨hAne.image _, Or.inl ⟨l, rfl⟩⟩
        · exact ⟨hBne.image _, Or.inr ⟨l, rfl⟩⟩
      · rintro ⟨hSne, ⟨l, rfl⟩ | ⟨l, rfl⟩⟩
        · exact Or.inl ⟨cwLabelPart e₁ l, ⟨Set.image_nonempty.mp hSne, l, rfl⟩, rfl⟩
        · exact Or.inr ⟨cwLabelPart e₂ l, ⟨Set.image_nonempty.mp hSne, l, rfl⟩, rfl⟩
    have hS₃last : S₃ (Fin.last k) = cwLabelPartition (.union e₁ e₂) := by
      ext S
      simp only [S₃, cwLabelPartition, cwLabelPart, mergedL, Set.mem_ofPred_eq, Fin.val_last]
      constructor
      · rintro ⟨hSne, ⟨l, _, rfl⟩ | ⟨l, hge, _⟩ | ⟨l, hge, _⟩⟩
        · refine ⟨hSne, l, ?_⟩
          ext (x | y) <;> simp [_root_.SimpleGraph.CwExpr.label_union_inl,
            _root_.SimpleGraph.CwExpr.label_union_inr]
        · exact False.elim (by have := l.2; omega)
        · exact False.elim (by have := l.2; omega)
      · rintro ⟨hSne, l, rfl⟩
        refine ⟨hSne, Or.inl ⟨l, l.2, ?_⟩⟩
        ext (x | y) <;> simp [_root_.SimpleGraph.CwExpr.label_union_inl,
          _root_.SimpleGraph.CwExpr.label_union_inr]
    have hS₁step : ∀ i : Fin m₁, S₁ i.succ = S₁ i.castSucc ∨
        _root_.Trigraph.IsMergeStep (S₁ i.castSucc) (S₁ i.succ) := fun i ↦ by
      rcases hP₁step i with h | h
      · exact Or.inl (by simp [S₁, h])
      · exact Or.inr (isMergeStep_sumLiftLeft_left _ (hP₁part i.castSucc)
          (_root_.Trigraph.isPartition_discretePartition _) h)
    have hS₂step : ∀ j : Fin m₂, S₂ j.succ = S₂ j.castSucc ∨
        _root_.Trigraph.IsMergeStep (S₂ j.castSucc) (S₂ j.succ) := fun j ↦ by
      rcases hP₂step j with h | h
      · exact Or.inl (by simp [S₂, h])
      · exact Or.inr (isMergeStep_sumLiftLeft_right _ (isPartition_cwLabelPartition e₁)
          (hP₂part j.castSucc) h)
    have hS₃step : ∀ t : Fin k, S₃ t.succ = S₃ t.castSucc ∨
        _root_.Trigraph.IsMergeStep (S₃ t.castSucc) (S₃ t.succ) := fun t ↦ by
      by_cases h1ne : (cwLabelPart e₁ t).Nonempty <;> by_cases h2ne : (cwLabelPart e₂ t).Nonempty
      · right
        rw [_root_.Trigraph.isMergeStep_iff]
        have hneLR : (Sum.inl '' cwLabelPart e₁ t : Set (e₁.Vertex ⊕ e₂.Vertex)) ≠
            Sum.inr '' cwLabelPart e₂ t := by
          intro h; obtain ⟨x, hx⟩ := h1ne
          have hmem : (Sum.inl x : e₁.Vertex ⊕ e₂.Vertex) ∈ Sum.inr '' cwLabelPart e₂ t :=
            h ▸ ⟨x, hx, rfl⟩
          rcases hmem with ⟨_, _, he⟩; cases he
        refine ⟨Sum.inl '' cwLabelPart e₁ t, ⟨h1ne.image _, Or.inr (Or.inl ⟨t, le_rfl, rfl⟩)⟩,
          Sum.inr '' cwLabelPart e₂ t, ⟨h2ne.image _, Or.inr (Or.inr ⟨t, le_rfl, rfl⟩)⟩, hneLR, ?_⟩
        ext S
        simp only [S₃, _root_.Trigraph.mem_mergeParts_iff, Set.mem_ofPred_eq, Fin.val_succ,
          Fin.val_castSucc]
        constructor
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · by_cases hlt' : l.1 < t.1
            · refine Or.inr ⟨⟨hSne, Or.inl ⟨l, hlt', rfl⟩⟩, ?_, ?_⟩
              · intro heq; obtain ⟨x, hx⟩ := h1ne
                have hmem : (Sum.inl x : e₁.Vertex ⊕ e₂.Vertex) ∈ mergedL l :=
                  heq.symm ▸ ⟨x, hx, rfl⟩
                rcases hmem with ⟨x', hx', hx_eq⟩ | ⟨_, _, he⟩
                · have hx't : l = t := (hx'.symm.trans (Sum.inl.inj hx_eq ▸ hx))
                  omega
                · cases he
              · intro heq; obtain ⟨y, hy⟩ := h2ne
                have hmem : (Sum.inr y : e₁.Vertex ⊕ e₂.Vertex) ∈ mergedL l :=
                  heq.symm ▸ ⟨y, hy, rfl⟩
                rcases hmem with ⟨_, _, he⟩ | ⟨y', hy', hy_eq⟩
                · cases he
                · have hy't : l = t := (hy'.symm.trans (Sum.inr.inj hy_eq ▸ hy))
                  omega
            · have hlt_eq : l = t := Fin.ext (by omega)
              subst hlt_eq
              exact Or.inl rfl
          · have hlt_ne : l ≠ t := fun h ↦ by subst h; omega
            refine Or.inr ⟨⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩, ?_, ?_⟩
            · intro heq; obtain ⟨x, hx⟩ := h1ne
              have hmem : (Sum.inl x : e₁.Vertex ⊕ e₂.Vertex) ∈ Sum.inl '' cwLabelPart e₁ l :=
                heq.symm ▸ ⟨x, hx, rfl⟩
              rcases hmem with ⟨x', hx', hx_eq⟩
              exact hlt_ne (hx'.symm.trans (Sum.inl.inj hx_eq ▸ hx))
            · intro heq; obtain ⟨y, hy⟩ := h2ne
              have hmem : (Sum.inr y : e₁.Vertex ⊕ e₂.Vertex) ∈ Sum.inl '' cwLabelPart e₁ l :=
                heq.symm ▸ ⟨y, hy, rfl⟩
              rcases hmem with ⟨_, _, he⟩; cases he
          · have hlt_ne : l ≠ t := fun h ↦ by subst h; omega
            refine Or.inr ⟨⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩, ?_, ?_⟩
            · intro heq; obtain ⟨x, hx⟩ := h1ne
              have hmem : (Sum.inl x : e₁.Vertex ⊕ e₂.Vertex) ∈ Sum.inr '' cwLabelPart e₂ l :=
                heq.symm ▸ ⟨x, hx, rfl⟩
              rcases hmem with ⟨_, _, he⟩; cases he
            · intro heq; obtain ⟨y, hy⟩ := h2ne
              have hmem : (Sum.inr y : e₁.Vertex ⊕ e₂.Vertex) ∈ Sum.inr '' cwLabelPart e₂ l :=
                heq.symm ▸ ⟨y, hy, rfl⟩
              rcases hmem with ⟨y', hy', hy_eq⟩
              exact hlt_ne (hy'.symm.trans (Sum.inr.inj hy_eq ▸ hy))
        · rintro (rfl | ⟨⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩, hne1, hne2⟩)
          · exact ⟨(h1ne.image _).mono Set.subset_union_left, Or.inl ⟨t, Nat.lt_succ_self _, rfl⟩⟩
          · exact ⟨hSne, Or.inl ⟨l, by omega, rfl⟩⟩
          · have hne : l ≠ t := fun h ↦ hne1 (by rw [h])
            exact ⟨hSne, Or.inr (Or.inl ⟨l, by have := Fin.ext_iff.not.mp hne; omega, rfl⟩)⟩
          · have hne : l ≠ t := fun h ↦ hne2 (by rw [h])
            exact ⟨hSne, Or.inr (Or.inr ⟨l, by have := Fin.ext_iff.not.mp hne; omega, rfl⟩)⟩
      · left; ext S
        have h2emp : cwLabelPart e₂ t = ∅ := Set.not_nonempty_iff_eq_empty.mp h2ne
        have hml : mergedL t = Sum.inl '' cwLabelPart e₁ t := by simp [mergedL, h2emp]
        simp only [S₃, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · by_cases hlt' : l.1 < t.1
            · exact ⟨hSne, Or.inl ⟨l, hlt', rfl⟩⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; exact ⟨hSne, Or.inr (Or.inl ⟨l, le_rfl, hml⟩)⟩
          · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
          · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · exact ⟨hSne, Or.inl ⟨l, by omega, rfl⟩⟩
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; exact ⟨hSne, Or.inl ⟨l, Nat.lt_succ_self _, hml.symm⟩⟩
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; simp [h2emp] at hSne
      · left; ext S
        have h1emp : cwLabelPart e₁ t = ∅ := Set.not_nonempty_iff_eq_empty.mp h1ne
        have hml : mergedL t = Sum.inr '' cwLabelPart e₂ t := by simp [mergedL, h1emp]
        simp only [S₃, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · by_cases hlt' : l.1 < t.1
            · exact ⟨hSne, Or.inl ⟨l, hlt', rfl⟩⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; exact ⟨hSne, Or.inr (Or.inr ⟨l, le_rfl, hml⟩)⟩
          · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
          · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · exact ⟨hSne, Or.inl ⟨l, by omega, rfl⟩⟩
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; simp [h1emp] at hSne
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; exact ⟨hSne, Or.inl ⟨l, Nat.lt_succ_self _, hml.symm⟩⟩
      · left; ext S
        have h1emp : cwLabelPart e₁ t = ∅ := Set.not_nonempty_iff_eq_empty.mp h1ne
        have h2emp : cwLabelPart e₂ t = ∅ := Set.not_nonempty_iff_eq_empty.mp h2ne
        have hml : mergedL t = ∅ := by simp [mergedL, h1emp, h2emp]
        simp only [S₃, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · by_cases hlt' : l.1 < t.1
            · exact ⟨hSne, Or.inl ⟨l, hlt', rfl⟩⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; simp [hml] at hSne
          · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
          · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
        · rintro ⟨hSne, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, hge, rfl⟩⟩
          · exact ⟨hSne, Or.inl ⟨l, by omega, rfl⟩⟩
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inl ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; simp [h1emp] at hSne
          · by_cases hlt : t.1 < l.1
            · exact ⟨hSne, Or.inr (Or.inr ⟨l, by omega, rfl⟩)⟩
            · have heq : l = t := Fin.ext (by omega)
              subst heq; simp [h2emp] at hSne
    have hS₁red : ∀ i : Fin (m₁ + 1),
        ((_root_.SimpleGraph.CwExpr.union e₁ e₂).graph.quotientTrigraph (S₁ i)).IsRedDegBounded
          (2 * k) := fun i ↦ by
      rw [_root_.SimpleGraph.CwExpr.graph_union]
      refine isRedDegBounded_sum_sumLiftLeft (hP₁red i) ?_
      exact (_root_.Trigraph.quotientDiscreteIso e₂.graph.toTrigraph).isRedDegBounded_iff.mpr
        (_root_.Trigraph.isRedDegBounded_toTrigraph e₂.graph (2 * k))
    have hS₂red : ∀ j : Fin (m₂ + 1),
        ((_root_.SimpleGraph.CwExpr.union e₁ e₂).graph.quotientTrigraph (S₂ j)).IsRedDegBounded
          (2 * k) := fun j ↦ by
      rw [_root_.SimpleGraph.CwExpr.graph_union]
      exact isRedDegBounded_sum_sumLiftLeft (hP₁last ▸ hP₁red (Fin.last m₁)) (hP₂red j)
    have hS₃red : ∀ t : Fin (k + 1),
        ((_root_.SimpleGraph.CwExpr.union e₁ e₂).graph.quotientTrigraph (S₃ t)).IsRedDegBounded
          (2 * k) := fun t ↦ by
      let f : Fin k ⊕ Fin k → Set (e₁.Vertex ⊕ e₂.Vertex) :=
        Sum.elim (fun l ↦ if l.1 < t.1 then mergedL l else Sum.inl '' cwLabelPart e₁ l)
          (fun l ↦ Sum.inr '' cwLabelPart e₂ l)
      have hsub : S₃ t ⊆ Set.range f := by
        rintro S ⟨_, ⟨l, hlt, rfl⟩ | ⟨l, hge, rfl⟩ | ⟨l, _, rfl⟩⟩
        · exact ⟨Sum.inl l, by simp [f, hlt]⟩
        · exact ⟨Sum.inl l, by simp [f, Nat.not_lt.mpr hge]⟩
        · exact ⟨Sum.inr l, rfl⟩
      have hfin : (S₃ t).Finite := (Set.finite_range f).subset hsub
      have hcard : (S₃ t).ncard ≤ 2 * k + 1 := by
        calc (S₃ t).ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
          _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
          _ ≤ (Set.univ : Set (Fin k ⊕ Fin k)).ncard := Set.ncard_image_le Set.finite_univ
          _ = k + k := by simp
          _ ≤ 2 * k + 1 := by omega
      exact isRedDegBounded_of_ncard_le hfin hcard
    have hS₁mono : ∀ i A, A ∈ S₁ i → ∃ l : Fin k, ∀ v ∈ A, (e₁.union e₂).label v = l := by
      rintro i S (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · obtain ⟨l, hl⟩ := hP₁mono i A hA
        exact ⟨l, fun v hv ↦ by
          obtain ⟨x, hx, rfl⟩ := hv
          rw [_root_.SimpleGraph.CwExpr.label_union_inl]; exact hl x hx⟩
      · obtain ⟨y, rfl⟩ := _root_.Trigraph.mem_discretePartition_iff.mp hB
        exact ⟨e₂.label y, fun v hv ↦ by
          obtain ⟨y', hy', rfl⟩ := hv
          cases hy'; rw [_root_.SimpleGraph.CwExpr.label_union_inr]⟩
    have hS₂mono : ∀ j A, A ∈ S₂ j → ∃ l : Fin k, ∀ v ∈ A, (e₁.union e₂).label v = l := by
      rintro j S (⟨A, ⟨_, l, rfl⟩, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact ⟨l, fun v hv ↦ by
          obtain ⟨x, hx, rfl⟩ := hv
          rw [_root_.SimpleGraph.CwExpr.label_union_inl]; exact hx⟩
      · obtain ⟨l, hl⟩ := hP₂mono j B hB
        exact ⟨l, fun v hv ↦ by
          obtain ⟨y, hy, rfl⟩ := hv
          rw [_root_.SimpleGraph.CwExpr.label_union_inr]; exact hl y hy⟩
    have hS₃mono : ∀ t A, A ∈ S₃ t → ∃ l : Fin k, ∀ v ∈ A, (e₁.union e₂).label v = l := by
      rintro t S ⟨_, ⟨l, _, rfl⟩ | ⟨l, _, rfl⟩ | ⟨l, _, rfl⟩⟩
      · refine ⟨l, fun v hv ↦ ?_⟩
        rcases hv with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · rw [_root_.SimpleGraph.CwExpr.label_union_inl]; exact hx
        · rw [_root_.SimpleGraph.CwExpr.label_union_inr]; exact hy
      · exact ⟨l, fun v hv ↦ by
          obtain ⟨x, hx, rfl⟩ := hv
          rw [_root_.SimpleGraph.CwExpr.label_union_inl]; exact hx⟩
      · exact ⟨l, fun v hv ↦ by
          obtain ⟨y, hy, rfl⟩ := hv
          rw [_root_.SimpleGraph.CwExpr.label_union_inr]; exact hy⟩
    let S₁₂ := appendWeakSeq S₁ S₂
    let S₁₂₃ := appendWeakSeq S₁₂ S₃
    refine ⟨m₁ + m₂ + k, S₁₂₃, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [S₁₂₃, S₁₂]; rw [appendWeakSeq_zero, appendWeakSeq_zero, hS₁0]
    · exact (appendWeakSeq_last ((appendWeakSeq_last hS₁₂).trans hS₂₃)).trans hS₃last
    · exact appendWeakSeq_step ((appendWeakSeq_last hS₁₂).trans hS₂₃)
        (appendWeakSeq_step hS₁₂ hS₁step hS₂step) hS₃step
    · exact appendWeakSeq_prop
        (P := fun Q ↦ ((e₁.union e₂).graph.quotientTrigraph Q).IsRedDegBounded (2 * k))
        (appendWeakSeq_prop
          (P := fun Q ↦ ((e₁.union e₂).graph.quotientTrigraph Q).IsRedDegBounded (2 * k))
          hS₁red hS₂red)
        hS₃red
    · exact appendWeakSeq_prop
        (P := fun Q ↦ ∀ A ∈ Q, ∃ l : Fin k, ∀ v ∈ A, (e₁.union e₂).label v = l)
        (appendWeakSeq_prop
          (P := fun Q ↦ ∀ A ∈ Q, ∃ l : Fin k, ∀ v ∈ A, (e₁.union e₂).label v = l)
          hS₁mono hS₂mono)
        hS₃mono
  | join src dst hne e ih =>
    obtain ⟨m, P, hP0, hPlast, hPstep, hPred, hPmono⟩ := ih
    refine ⟨m, P, hP0, hPlast, hPstep, fun i ↦ ?_, hPmono⟩
    refine isRedDegBounded_mono_red (fun A B hred ↦ ?_) (hPred i)
    rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hred ⊢
    obtain ⟨hAB, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnadj⟩⟩ := hred
    obtain ⟨lA, hlA⟩ := hPmono i A.1 A.2
    obtain ⟨lB, hlB⟩ := hPmono i B.1 B.2
    rw [_root_.SimpleGraph.CwExpr.graph_join_adj] at hadj hnadj
    have hnotSD : ¬((lA = src ∧ lB = dst) ∨ (lA = dst ∧ lB = src)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj (Or.inr (Or.inl ⟨hlA x₂ hx₂, hlB y₂ hy₂⟩))
      · exact hnadj (Or.inr (Or.inr ⟨hlA x₂ hx₂, hlB y₂ hy₂⟩))
    have hadj_e : e.graph.Adj x₁ y₁ := by
      rcases hadj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact False.elim (hnotSD (Or.inl ⟨(hlA x₁ hx₁).symm.trans h1, (hlB y₁ hy₁).symm.trans h2⟩))
      · exact False.elim (hnotSD (Or.inr ⟨(hlA x₁ hx₁).symm.trans h1, (hlB y₁ hy₁).symm.trans h2⟩))
    exact ⟨hAB, ⟨x₁, hx₁, y₁, hy₁, hadj_e⟩, ⟨x₂, hx₂, y₂, hy₂, fun h ↦ hnadj (Or.inl h)⟩⟩
  | relabel src dst hne e ih =>
    obtain ⟨m, P, hP0, hPlast, hPstep, hPred, hPmono⟩ := ih
    have hmono' : ∀ i A, A ∈ P i → ∃ l : Fin k, ∀ v ∈ A,
        (_root_.SimpleGraph.CwExpr.relabel src dst hne e).label v = l := fun i A hA ↦ by
      obtain ⟨l, hl⟩ := hPmono i A hA
      exact ⟨if l = src then dst else l, fun v hv ↦ by
        rw [_root_.SimpleGraph.CwExpr.label_relabel, hl v hv]⟩
    by_cases hboth : (cwLabelPart e src).Nonempty ∧ (cwLabelPart e dst).Nonempty
    · let S_end : Set (Set e.Vertex) :=
        _root_.Trigraph.mergeParts (cwLabelPartition e) (cwLabelPart e src) (cwLabelPart e dst)
      have hne_sd : cwLabelPart e src ≠ cwLabelPart e dst := by
        intro heq; obtain ⟨v, hv⟩ := hboth.1
        have hv' : v ∈ cwLabelPart e dst := heq ▸ hv
        exact hne (hv.symm.trans hv')
      have hmerge : _root_.Trigraph.IsMergeStep (cwLabelPartition e) S_end :=
        _root_.Trigraph.isMergeStep_iff.mpr
          ⟨cwLabelPart e src, ⟨hboth.1, src, rfl⟩, cwLabelPart e dst, ⟨hboth.2, dst, rfl⟩,
            hne_sd, rfl⟩
      have hSend_eq : S_end = cwLabelPartition (.relabel src dst hne e) := by
        ext S
        simp only [S_end, _root_.Trigraph.mem_mergeParts_iff, cwLabelPartition, cwLabelPart,
          Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | ⟨⟨hSne, l, rfl⟩, hns, hnd⟩)
          · refine ⟨hboth.1.mono Set.subset_union_left, dst, ?_⟩
            ext v
            simp only [Set.mem_union, Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
            split_ifs with hv
            · exact iff_of_true (Or.inl hv) rfl
            · exact ⟨fun h ↦ h.resolve_left hv, Or.inr⟩
          · have hls : l ≠ src := fun h ↦ hns (by rw [h])
            have hld : l ≠ dst := fun h ↦ hnd (by rw [h])
            refine ⟨hSne, l, ?_⟩
            ext v
            simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
            split_ifs with hv
            · exact iff_of_false (by rw [hv]; exact hls.symm) hld.symm
            · rfl
        · rintro ⟨hSne, l, rfl⟩
          by_cases hls : l = src
          · subst hls; obtain ⟨v, hv⟩ := hSne
            simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel] at hv
            split_ifs at hv with hvs
            · exact False.elim (hne hv.symm)
            · exact False.elim (hvs hv)
          · by_cases hld : l = dst
            · subst hld; left
              ext v
              simp only [Set.mem_union, Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
              split_ifs with hv
              · exact iff_of_true rfl (Or.inl hv)
              · exact ⟨Or.inr, fun h ↦ h.resolve_left hv⟩
            · right
              have heq_set : {v : e.Vertex |
                  (_root_.SimpleGraph.CwExpr.relabel src dst hne e).label v = l} =
                  {v : e.Vertex | e.label v = l} := by
                ext v; simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
                split_ifs with hv
                · exact iff_of_false (Ne.symm hld) (by rw [hv]; exact Ne.symm hls)
                · rfl
              rw [heq_set] at hSne ⊢
              refine ⟨⟨hSne, l, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
              · obtain ⟨v, hv⟩ := hSne
                have hv' : v ∈ {v : e.Vertex | e.label v = src} := h ▸ hv
                exact hls (hv.symm.trans hv')
              · obtain ⟨v, hv⟩ := hSne
                have hv' : v ∈ {v : e.Vertex | e.label v = dst} := h ▸ hv
                exact hld (hv.symm.trans hv')
      let Q : Fin (1 + 1) → Set (Set e.Vertex) := ![cwLabelPartition e, S_end]
      refine ⟨m + 1, appendWeakSeq P Q, ?_, ?_, ?_, ?_, ?_⟩
      · rw [appendWeakSeq_zero, hP0]
      · exact (appendWeakSeq_last hPlast).trans hSend_eq
      · exact appendWeakSeq_step hPlast hPstep (fun i ↦ by fin_cases i; exact Or.inr hmerge)
      · rw [_root_.SimpleGraph.CwExpr.graph_relabel]
        refine appendWeakSeq_prop
          (P := fun S ↦ (e.graph.quotientTrigraph S).IsRedDegBounded (2 * k)) hPred (fun j ↦ ?_)
        fin_cases j
        · change (e.graph.quotientTrigraph (cwLabelPartition e)).IsRedDegBounded (2 * k)
          exact hPlast ▸ hPred (Fin.last m)
        · change (e.graph.quotientTrigraph S_end).IsRedDegBounded (2 * k)
          rw [hSend_eq]
          have hfin : (cwLabelPartition (.relabel src dst hne e)).Finite :=
            (Set.finite_range (cwLabelPart _)).subset fun _ ⟨_, l, hl⟩ ↦ ⟨l, hl.symm⟩
          exact isRedDegBounded_of_ncard_le hfin
            ((ncard_cwLabelPartition_le _).trans (by omega))
      · refine appendWeakSeq_prop
          (P := fun S ↦ ∀ A ∈ S, ∃ l : Fin k, ∀ v ∈ A,
            (_root_.SimpleGraph.CwExpr.relabel src dst hne e).label v = l)
          hmono' (fun j A hA ↦ ?_)
        fin_cases j
        · change A ∈ cwLabelPartition e at hA
          exact hmono' (Fin.last m) A (hPlast.symm ▸ hA)
        · change A ∈ S_end at hA
          rw [hSend_eq] at hA
          obtain ⟨_, l, rfl⟩ := hA
          exact ⟨l, fun _ hv ↦ hv⟩
    · -- At least one of `src` or `dst` is empty: `cwLabelPartition` is unchanged
      have hsame : cwLabelPartition e = cwLabelPartition (.relabel src dst hne e) := by
        ext S
        simp only [cwLabelPartition, cwLabelPart, Set.mem_ofPred_eq]
        by_cases hsrc : (cwLabelPart e src).Nonempty
        · have hdst : cwLabelPart e dst = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp (fun h ↦ hboth ⟨hsrc, h⟩)
          constructor
          · rintro ⟨hSne, l, rfl⟩
            refine ⟨hSne, if l = src then dst else l, ?_⟩
            ext v
            simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
            by_cases hls : l = src
            · subst hls; simp only [↓reduceIte]
              split_ifs with hv
              · exact iff_of_true hv rfl
              · refine iff_of_false hv fun hvd ↦ ?_
                have : v ∈ cwLabelPart e dst := hvd
                rw [hdst] at this; exact this
            · simp only [hls, ↓reduceIte]
              split_ifs with hv
              · have hld : l ≠ dst := fun h ↦ by
                  obtain ⟨w, hw⟩ := hSne
                  have : w ∈ cwLabelPart e dst := h ▸ hw
                  rw [hdst] at this; exact this
                exact iff_of_false (by rw [hv]; exact Ne.symm hls) (Ne.symm hld)
              · rfl
          · rintro ⟨hSne, l, rfl⟩
            by_cases hls : l = src
            · subst hls; obtain ⟨v, hv⟩ := hSne
              simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel] at hv
              split_ifs at hv with hvs
              · exact False.elim (hne hv.symm)
              · exact False.elim (hvs hv)
            · by_cases hld : l = dst
              · refine ⟨hSne, src, ?_⟩
                ext v; simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel, hld]
                split_ifs with hv
                · exact iff_of_true rfl hv
                · refine iff_of_false (fun hvd ↦ ?_) hv
                  have : v ∈ cwLabelPart e dst := hvd; rw [hdst] at this; exact this
              · refine ⟨hSne, l, ?_⟩
                ext v; simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.CwExpr.label_relabel]
                split_ifs with hv
                · exact iff_of_false (Ne.symm hld) (by rw [hv]; exact Ne.symm hls)
                · rfl
        · have hsrcE : cwLabelPart e src = ∅ := Set.not_nonempty_iff_eq_empty.mp hsrc
          have hlab_eq : ∀ v : e.Vertex,
              (_root_.SimpleGraph.CwExpr.relabel src dst hne e).label v = e.label v := fun v ↦ by
            rw [_root_.SimpleGraph.CwExpr.label_relabel]
            split_ifs with hv
            · have : v ∈ cwLabelPart e src := hv; rw [hsrcE] at this; exact this.elim
            · rfl
          simp only [hlab_eq]
      refine ⟨m, P, hP0, hPlast.trans hsame, hPstep, ?_, hmono'⟩
      rw [_root_.SimpleGraph.CwExpr.graph_relabel]; exact hPred

/-- **Clique-width bounds twin-width** (Bonnet–Kim–Thomassé–Watrigant 2022, Theorem 4.2, sharpened
linearly to `2 * k`): every simple graph of clique-width at most `k` has twin-width at most
`2 * k`. -/
theorem hasTwinWidthLe_of_hasCliqueWidth {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcw : _root_.SimpleGraph.HasCliqueWidth G k) :
    _root_.SimpleGraph.HasTwinWidthLe G (2 * k) := by
  obtain ⟨e, ⟨iso⟩⟩ := _root_.SimpleGraph.hasCliqueWidth_iff.mp hcw
  rw [← iso.hasTwinWidthLe_iff]
  by_cases hemp : IsEmpty e.Vertex
  · exact _root_.SimpleGraph.hasTwinWidthLe_of_subsingleton e.graph (2 * k)
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨m, P, hP0, hPlast, hPstep, hPred, _⟩ := exists_cw_monochromatic_weakSeq e
    have hPfin : (cwLabelPartition e).Finite :=
      (Set.finite_range (cwLabelPart e)).subset fun _ ⟨_, l, hl⟩ ↦ ⟨l, hl.symm⟩
    have hPne : (cwLabelPartition e).Nonempty := by
      obtain ⟨v₀⟩ := hemp
      exact ⟨cwLabelPart e (e.label v₀), ⟨v₀, rfl⟩, e.label v₀, rfl⟩
    obtain ⟨r, Q, hQ0, hQlast, hQstep, hQform⟩ :=
      _root_.Trigraph.exists_mergeSeq_sUnion_of_subset (isPartition_cwLabelPartition e)
        Set.Subset.rfl hPfin hPne
    have hQsub : (Q (Fin.last r)).Subsingleton := by
      rw [hQlast, Set.sdiff_self]
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at ha hb
      exact ha.trans hb.symm
    have hQred : ∀ j : Fin (r + 1), (e.graph.quotientTrigraph (Q j)).IsRedDegBounded (2 * k) := by
      intro j
      obtain ⟨U₀, hU₀sub, hU₀ne, hQj⟩ := hQform j
      have hfin_j : (Q j).Finite := by
        rw [hQj]; exact (hPfin.sdiff).insert _
      have hcard_j : (Q j).ncard ≤ 2 * k + 1 := by
        rw [hQj]
        have h1 : (insert (⋃₀ U₀) (cwLabelPartition e \ U₀)).ncard ≤
            (cwLabelPartition e \ U₀).ncard + 1 := Set.ncard_insert_le _ _
        have h2 : (cwLabelPartition e \ U₀).ncard + 1 ≤ (cwLabelPartition e).ncard := by
          obtain ⟨A₀, hA₀⟩ := hU₀ne
          have hsub' : cwLabelPartition e \ U₀ ⊆ cwLabelPartition e \ {A₀} :=
            Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hA₀)
          have hle := Set.ncard_le_ncard hsub' (hPfin.sdiff)
          have heq := Set.ncard_sdiff_singleton_add_one (hU₀sub hA₀) hPfin
          omega
        have h3 := ncard_cwLabelPartition_le e
        omega
      exact isRedDegBounded_of_ncard_le hfin_j hcard_j
    refine _root_.SimpleGraph.hasTwinWidthLe_of_isWeakPartitionDSequence
      (P := appendWeakSeq P Q) ?_
    rw [_root_.SimpleGraph.isWeakPartitionDSequence_iff]
    refine ⟨(appendWeakSeq_zero P Q).trans hP0, ?_, ?_,
      appendWeakSeq_prop
        (P := fun S ↦ (e.graph.quotientTrigraph S).IsRedDegBounded (2 * k)) hPred hQred⟩
    · rw [appendWeakSeq_last (hPlast.trans hQ0.symm)]; exact hQsub
    · exact appendWeakSeq_step (hPlast.trans hQ0.symm) hPstep (fun j ↦ Or.inr (hQstep j))

/-! ### 3. Twin-Width Stability Under Bipartite Complementation -/

private lemma isMixedPair_bipCompl_iff_of_sides {X Y : Type*} (G : ColoredBipartiteGraph X Y)
    {W U : Set (X ⊕ Y)}
    (hW : W ⊆ Set.range Sum.inl ∨ W ⊆ Set.range Sum.inr)
    (hU : U ⊆ Set.range Sum.inl ∨ U ⊆ Set.range Sum.inr) :
    G.bipCompl.toSimpleGraph.IsMixedPair W U ↔ G.toSimpleGraph.IsMixedPair W U := by
  rw [_root_.SimpleGraph.isMixedPair_iff, _root_.SimpleGraph.isMixedPair_iff]
  rcases hW with hWL | hWR <;> rcases hU with hUL | hUR
  · constructor
    · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
      obtain ⟨x, rfl⟩ := hWL hu; obtain ⟨x', rfl⟩ := hUL hv; cases hadj
    · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
      obtain ⟨x, rfl⟩ := hWL hu; obtain ⟨x', rfl⟩ := hUL hv; cases hadj
  · constructor
    · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
      obtain ⟨x₁, rfl⟩ := hWL hu₁; obtain ⟨y₁, rfl⟩ := hUR hv₁
      obtain ⟨x₂, rfl⟩ := hWL hu₂; obtain ⟨y₂, rfl⟩ := hUR hv₂
      exact ⟨⟨Sum.inl x₂, hu₂, Sum.inr y₂, hv₂, not_not.mp h2⟩,
        ⟨Sum.inl x₁, hu₁, Sum.inr y₁, hv₁, h1⟩⟩
    · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
      obtain ⟨x₁, rfl⟩ := hWL hu₁; obtain ⟨y₁, rfl⟩ := hUR hv₁
      obtain ⟨x₂, rfl⟩ := hWL hu₂; obtain ⟨y₂, rfl⟩ := hUR hv₂
      exact ⟨⟨Sum.inl x₂, hu₂, Sum.inr y₂, hv₂, h2⟩,
        ⟨Sum.inl x₁, hu₁, Sum.inr y₁, hv₁, not_not.mpr h1⟩⟩
  · constructor
    · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
      obtain ⟨y₁, rfl⟩ := hWR hu₁; obtain ⟨x₁, rfl⟩ := hUL hv₁
      obtain ⟨y₂, rfl⟩ := hWR hu₂; obtain ⟨x₂, rfl⟩ := hUL hv₂
      exact ⟨⟨Sum.inr y₂, hu₂, Sum.inl x₂, hv₂, not_not.mp h2⟩,
        ⟨Sum.inr y₁, hu₁, Sum.inl x₁, hv₁, h1⟩⟩
    · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
      obtain ⟨y₁, rfl⟩ := hWR hu₁; obtain ⟨x₁, rfl⟩ := hUL hv₁
      obtain ⟨y₂, rfl⟩ := hWR hu₂; obtain ⟨x₂, rfl⟩ := hUL hv₂
      exact ⟨⟨Sum.inr y₂, hu₂, Sum.inl x₂, hv₂, h2⟩,
        ⟨Sum.inr y₁, hu₁, Sum.inl x₁, hv₁, not_not.mpr h1⟩⟩
  · constructor
    · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
      obtain ⟨y, rfl⟩ := hWR hu; obtain ⟨y', rfl⟩ := hUR hv; cases hadj
    · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
      obtain ⟨y, rfl⟩ := hWR hu; obtain ⟨y', rfl⟩ := hUR hv; cases hadj

private lemma hasTwinWidthLe_bipCompl_of_hasConvexTwinWidthLe {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Preorder X] [Preorder Y]
    (G : ColoredBipartiteGraph X Y) {d : ℕ} (h : G.HasConvexTwinWidthLe d) :
    _root_.SimpleGraph.HasTwinWidthLe G.bipCompl.toSimpleGraph d := by
  obtain ⟨seq, hseq, hw⟩ := h
  refine ColoredBipartiteGraph.hasTwinWidthLe_of_hasConvexTwinWidthLe ⟨seq, hseq, ?_⟩
  rw [ColoredBipartiteGraph.convexSeqWidth_le_iff] at hw ⊢
  intro D hD
  have hside : ∀ W ∈ ColoredBipartiteGraph.liftDivision D,
      (W : Set (X ⊕ Y)) ⊆ Set.range Sum.inl ∨ (W : Set (X ⊕ Y)) ⊆ Set.range Sum.inr := by
    intro W hW
    rcases Finset.mem_union.mp hW with hL | hR
    · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hL
      left; intro u hu; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      exact ⟨x, rfl⟩
    · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hR
      right; intro u hu; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      exact ⟨y, rfl⟩
  rw [ColoredBipartiteGraph.divisionWidth_le_iff]
  intro W hW
  have hGw := hw D hD
  rw [ColoredBipartiteGraph.divisionWidth_le_iff] at hGw
  have hG := hGw W hW
  rw [_root_.SimpleGraph.partitionMixedDegree_def] at hG ⊢
  have hset : G.bipCompl.toSimpleGraph.partitionMixedNeighbors
        (ColoredBipartiteGraph.liftDivision D) W =
      G.toSimpleGraph.partitionMixedNeighbors (ColoredBipartiteGraph.liftDivision D) W := by
    ext U
    rw [_root_.SimpleGraph.mem_partitionMixedNeighbors,
      _root_.SimpleGraph.mem_partitionMixedNeighbors]
    constructor
    · rintro ⟨hU, hne, hmix⟩
      exact ⟨hU, hne, (isMixedPair_bipCompl_iff_of_sides G (hside W hW) (hside U hU)).mp hmix⟩
    · rintro ⟨hU, hne, hmix⟩
      exact ⟨hU, hne, (isMixedPair_bipCompl_iff_of_sides G (hside W hW) (hside U hU)).mpr hmix⟩
  rw [hset]
  exact hG

/-- **Bipartite complementation changes twin-width by at most `2`**: lifting a twin-width `d`
contraction sequence to a convex bipartite contraction sequence of width at most `d + 2` preserves
mixed pairs identically under bipartite complementation. -/
theorem hasTwinWidthLe_bipCompl {X Y : Type*} {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (h : _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d) :
    _root_.SimpleGraph.HasTwinWidthLe G.bipCompl.toSimpleGraph (d + 2) := by
  classical
  have hfin : Finite (X ⊕ Y) := h.finite
  have : Finite X := Finite.of_injective (Sum.inl : X → X ⊕ Y) Sum.inl_injective
  have : Finite Y := Finite.of_injective (Sum.inr : Y → X ⊕ Y) Sum.inr_injective
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨instLX, instLY, hconv⟩ := G.exists_linearOrder_hasConvexTwinWidthLe_add_two h
  exact @hasTwinWidthLe_bipCompl_of_hasConvexTwinWidthLe X Y _ _
    (Classical.decEq X) (Classical.decEq Y) instLX.toPreorder instLY.toPreorder G (d + 2) hconv

end PaperLib.SimpleGraph
