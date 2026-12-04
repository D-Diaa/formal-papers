module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Order.Partition.Finpartition

/-!
# Strong Partitions of Tournaments and Balanced Multipartite Tournaments

This module develops strong `k`-partitions (`Digraph.IsStrongFinpartition`,
`Digraph.HasStrongKPartition`), the folklore semidegree bound for non-strong tournaments,
balanced multipartite tournaments (`Digraph.IsBalancedMultipartite`), maximal-tournament and strong
tournament partitions (`Digraph.IsMaxTournamentPartition`, `Digraph.IsStrongTournamentPartition`,
`Digraph.HasStrongTournamentPartition`), counting maximal-tournament partitions, and the strong
partition number `Digraph.stPartitionNumber`.

## Main declarations

- `Digraph.finpartitionMapEquiv`, `Digraph.Iso.isStronglyConnected_iff`,
  `Digraph.IsStrongFinpartition`, `Digraph.HasStrongKPartition`,
  `Digraph.hasStrongKPartition_one_iff`
- `Digraph.isStronglyConnected_iff_forall_cut`, `Digraph.IsStronglyConnected.one_le_minSemidegree`,
  `Digraph.IsTournament.not_isStronglyConnected_of_card_eq_two`,
  `Digraph.IsTournament.three_le_card_of_isStronglyConnected`,
  `Digraph.IsTournament.minSemidegree_le_of_not_isStronglyConnected`,
  `Digraph.IsTournament.not_isStronglyConnected_iff_minSemidegree_eq_zero`
- `Digraph.IsBalancedMultipartite`, `Digraph.IsBalancedMultipartite.pos_order`,
  `Digraph.IsBalancedMultipartite.card_eq_mul`,
  `Digraph.IsBalancedMultipartite.outDegree_add_inDegree_eq`,
  `Digraph.IsBalancedMultipartite.isBalanced_iff_outDegree_eq`
- `Digraph.IsMaxTournamentPartition`, `Digraph.IsMaxTournamentPartition.card_parts_eq`,
  `Digraph.IsStrongTournamentPartition`, `Digraph.HasStrongTournamentPartition`
- `Digraph.card_isMaxTournamentPartition_eq`, `Digraph.nonempty_isMaxTournamentPartition`
- `Digraph.stPartitionNumber`,
  `Digraph.forall_hasStrongTournamentPartition_of_stPartitionNumber_le`,
  `Digraph.nonStrongBalancedTwoFour`, `Digraph.five_le_of_mem_stPartitionSet`,
  `Digraph.five_le_stPartitionNumber_two`, `Digraph.cyclicBlowUpThreeTwo`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Strong-k-Partitions (`Finpartition`) -/

section StrongFinpartition
variable {V W : Type*}

/-- Equivalence between finite partitions of `Finset.univ` induced by `e : V ≃ W`. -/
def finpartitionMapEquiv [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ≃ W) :
    Finpartition (Finset.univ : Finset V) ≃ Finpartition (Finset.univ : Finset W) :=
  let fwdV : Finset V ≃o Finset W :=
    { toFun := Finset.map e.toEmbedding, invFun := Finset.map e.symm.toEmbedding
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
      map_rel_iff' := Finset.map_subset_map }
  { toFun := fun P ↦ (P.map fwdV).copy (by ext; simp [fwdV])
    invFun := fun Q ↦ (Q.map fwdV.symm).copy (by ext; simp [fwdV])
    left_inv := fun P ↦ by
      ext S; simp only [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]
      refine ⟨fun ⟨T, ⟨U, hU, hUT⟩, hTS⟩ ↦ ?_, fun hS ↦ ⟨S.map e.toEmbedding, ⟨S, hS, rfl⟩, ?_⟩⟩
      · have h2 : S = (U.map e.toEmbedding).map e.symm.toEmbedding := by
          rw [← hTS, ← hUT]; rfl
        rw [h2]; convert hU using 1; ext; simp
      · dsimp [fwdV]; ext; simp
    right_inv := fun Q ↦ by
      ext T; simp only [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]
      refine ⟨fun ⟨S, ⟨U, hU, hUS⟩, hST⟩ ↦ ?_,
        fun hT ↦ ⟨T.map e.symm.toEmbedding, ⟨T, hT, rfl⟩, ?_⟩⟩
      · have h2 : T = (U.map e.symm.toEmbedding).map e.toEmbedding := by
          rw [← hST, ← hUS]; rfl
        rw [h2]; convert hU using 1; ext; simp
      · dsimp [fwdV]; ext; simp }

theorem parts_finpartitionMapEquiv [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V)) :
    (finpartitionMapEquiv e P).parts =
      P.parts.map ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩ := by
  ext T; rw [finpartitionMapEquiv]
  simp only [Equiv.coe_fn_mk, Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]; rfl

@[simp] theorem mem_parts_finpartitionMapEquiv [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V)) (T : Finset W) :
    T ∈ (finpartitionMapEquiv e P).parts ↔ ∃ S ∈ P.parts, S.map e.toEmbedding = T := by
  rw [parts_finpartitionMapEquiv, Finset.mem_map]; rfl

@[simp] theorem card_parts_finpartitionMapEquiv [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V)) :
    (finpartitionMapEquiv e P).parts.card = P.parts.card := by
  rw [parts_finpartitionMapEquiv, Finset.card_map]

private lemma coe_finset_map {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Finset V) :
    ((S.map φ.toEquiv.toEmbedding : Finset W) : Set W) = φ '' (S : Set V) := by ext w; simp

/-- Digraph isomorphisms preserve and reflect strong connectivity. -/
private theorem Iso.isStronglyConnected_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have hE : E = D.mapEquiv φ.toEquiv := by
    ext x y; obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    have hu : φ.toEquiv.symm (φ u) = u := φ.symm_apply_apply u
    have hv : φ.toEquiv.symm (φ v) = v := φ.symm_apply_apply v
    simp only [mapEquiv_adj, φ.map_rel_iff]; rw [hu, hv]
  rw [hE, isStronglyConnected_mapEquiv_iff]

private def Iso.induce {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    (D.induce S).Iso (E.induce (φ '' S)) where
  toEquiv :=
    { toFun := fun v ↦ ⟨φ v.1, Set.mem_image_of_mem φ v.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by obtain ⟨v, hv, h⟩ := w.2; rwa [← h, φ.symm_apply_apply]⟩
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  map_rel_iff' := by intro a b; simp [induce_adj, φ.map_rel_iff]

private def isoInduceUniv (D : Digraph V) : D.Iso (D.induce (Set.univ : Set V)) where
  toEquiv := (Equiv.Set.univ V).symm
  map_rel_iff' := by simp [induce_adj]

/-- A finite partition `P` of `Finset.univ` is strong for `D` if every part induces a strongly
connected subdigraph. -/
def IsStrongFinpartition [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S ∈ P.parts, (D.induce (S : Set V)).IsStronglyConnected

lemma isStrongFinpartition_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    D.IsStrongFinpartition P = ∀ S ∈ P.parts, (D.induce (S : Set V)).IsStronglyConnected := rfl

@[grind =] theorem isStrongFinpartition_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} :
    D.IsStrongFinpartition P ↔ ∀ S ∈ P.parts, (D.induce (S : Set V)).IsStronglyConnected := .rfl

@[simp] theorem isStrongFinpartition_reverse_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} :
    D.reverse.IsStrongFinpartition P ↔ D.IsStrongFinpartition P := by
  simp only [isStrongFinpartition_iff, ← reverse_induce, isStronglyConnected_reverse_iff]

/-- Strong finite partitions are upward closed under spanning subdigraph inclusion. -/
theorem IsStrongFinpartition.mono [Fintype V] [DecidableEq V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {P : Finpartition (Finset.univ : Finset V)} (h : D₁.IsStrongFinpartition P) :
    D₂.IsStrongFinpartition P :=
  fun S hS ↦ (h S hS).mono fun _ _ hadj ↦ induce_adj.mpr (hle (induce_adj.mp hadj))

/-- Digraph isomorphisms preserve and reflect strong finite partitions under `finpartitionMapEquiv`.
-/
theorem Iso.isStrongFinpartition_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (P : Finpartition (Finset.univ : Finset V)) :
    E.IsStrongFinpartition (finpartitionMapEquiv φ.toEquiv P) ↔ D.IsStrongFinpartition P := by
  simp only [Digraph.isStrongFinpartition_iff, mem_parts_finpartitionMapEquiv,
    forall_exists_index, and_imp]
  refine ⟨fun h S hS ↦ ?_, fun h T S hS hTS ↦ ?_⟩
  · have hT := h (S.map φ.toEquiv.toEmbedding) S hS rfl
    rw [coe_finset_map] at hT; exact (φ.induce (S : Set V)).isStronglyConnected_iff.mpr hT
  · subst hTS; rw [coe_finset_map]; exact (φ.induce (S : Set V)).isStronglyConnected_iff.mp (h S hS)

private lemma exists_finpartition_decEq_cast [Fintype V] (d₁ d₂ : DecidableEq V)
    (Q : ∀ [DecidableEq V], Finpartition (Finset.univ : Finset V) → Prop) :
    (@Exists (@Finpartition (Finset V) (@Finset.instLattice V d₁) _ Finset.univ)
      fun P ↦ @Q d₁ P) ↔
    (@Exists (@Finpartition (Finset V) (@Finset.instLattice V d₂) _ Finset.univ)
      fun P ↦ @Q d₂ P) := by cases Subsingleton.elim d₁ d₂; rfl

/-- `D` has a strong `k`-partition if `Finset.univ` admits a `k`-part strong `Finpartition`. -/
def HasStrongKPartition [Fintype V] (D : Digraph V) (k : ℕ) : Prop := by
  classical exact ∃ P : Finpartition (Finset.univ : Finset V),
    P.parts.card = k ∧ D.IsStrongFinpartition P

lemma hasStrongKPartition_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) :
    D.HasStrongKPartition k =
      ∃ P : Finpartition (Finset.univ : Finset V), P.parts.card = k ∧ D.IsStrongFinpartition P := by
  rw [HasStrongKPartition]
  exact propext (exists_finpartition_decEq_cast (Classical.decEq V) ‹DecidableEq V›
    (fun [DecidableEq V] P ↦ P.parts.card = k ∧ D.IsStrongFinpartition P))

@[simp, grind =] theorem hasStrongKPartition_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {k : ℕ} :
    D.HasStrongKPartition k ↔
      ∃ P : Finpartition (Finset.univ : Finset V), P.parts.card = k ∧ D.IsStrongFinpartition P := by
  rw [hasStrongKPartition_def]

@[simp] theorem hasStrongKPartition_reverse_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    D.reverse.HasStrongKPartition k ↔ D.HasStrongKPartition k := by
  classical
  simp only [hasStrongKPartition_iff, isStrongFinpartition_reverse_iff]

/-- Existence of a strong `k`-partition is upward closed under spanning subdigraph inclusion. -/
theorem HasStrongKPartition.mono [Fintype V] {D₁ D₂ : Digraph V} {k : ℕ} (hle : D₁ ≤ D₂)
    (h : D₁.HasStrongKPartition k) : D₂.HasStrongKPartition k := by
  classical
  obtain ⟨P, hc, hP⟩ := hasStrongKPartition_iff.mp h
  exact hasStrongKPartition_iff.mpr ⟨P, hc, hP.mono hle⟩

/-- Digraph isomorphisms preserve and reflect existence of a strong `k`-partition. -/
theorem Iso.hasStrongKPartition_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} : D.HasStrongKPartition k ↔ E.HasStrongKPartition k := by
  classical
  simp only [Digraph.hasStrongKPartition_iff]
  refine ⟨fun ⟨P, hc, hP⟩ ↦ ⟨finpartitionMapEquiv φ.toEquiv P, by simpa using hc,
    (φ.isStrongFinpartition_iff P).mpr hP⟩, fun ⟨Q, hc, hQ⟩ ↦
      ⟨(finpartitionMapEquiv φ.toEquiv).symm Q, ?_, ?_⟩⟩
  · have hcs : ((finpartitionMapEquiv φ.toEquiv).symm Q).parts.card = Q.parts.card := by
      rw [← card_parts_finpartitionMapEquiv φ.toEquiv, Equiv.apply_symm_apply]
    exact hcs.trans hc
  · rwa [← φ.isStrongFinpartition_iff ((finpartitionMapEquiv φ.toEquiv).symm Q),
      Equiv.apply_symm_apply]

/-- A finite nonempty digraph has a strong `1`-partition iff it is strongly connected. -/
theorem hasStrongKPartition_one_iff [Fintype V] [Nonempty V] {D : Digraph V} :
    D.HasStrongKPartition 1 ↔ D.IsStronglyConnected := by
  classical
  rw [hasStrongKPartition_iff]
  refine ⟨fun ⟨P, hc, hP⟩ ↦ ?_, fun hSC ↦ ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty,
      by simp, fun S hS ↦ ?_⟩⟩
  · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hc
    have hSuniv : S = Finset.univ := by simpa [hS] using P.biUnion_parts
    have hsc := hP S (hS ▸ Finset.mem_singleton_self S)
    rw [hSuniv, Finset.coe_univ] at hsc; exact (isoInduceUniv D).isStronglyConnected_iff.mpr hsc
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hS; subst hS
    rw [Finset.coe_univ]; exact (isoInduceUniv D).isStronglyConnected_iff.mp hSC

end StrongFinpartition

/-! ### 2. Cut Characterization and Folklore Semidegree Bound -/

section FolkloreSemidegree
variable {V : Type*}

/-- Cut characterization of strong connectivity: `D` is strongly connected iff every nonempty
proper vertex subset `S` has an outgoing arc from `S` to `Sᶜ`. -/
theorem isStronglyConnected_iff_forall_cut {D : Digraph V} :
    D.IsStronglyConnected ↔
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
  refine ⟨fun h S hne hnu ↦ h.exists_adj_mem_notMem hne hnu, fun hcut ↦ ?_⟩
  rw [isStronglyConnected_iff_forall_reflTransGen]; intro s t; by_contra hnt
  let S : Set V := {v : V | ReflTransGen D.Adj s v}
  obtain ⟨u, hu, v, hv, huv⟩ :=
    hcut S ⟨s, .refl⟩ fun heq ↦ hnt (show t ∈ S by rw [heq]; trivial)
  exact hv (hu.tail huv)

/-- Every non-strongly-connected digraph admits a nonempty proper cut closed under outgoing arcs. -/
theorem exists_cut_of_not_isStronglyConnected {D : Digraph V} (h : ¬ D.IsStronglyConnected) :
    ∃ S : Set V, S.Nonempty ∧ S ≠ Set.univ ∧ ∀ u ∈ S, ∀ v : V, D.Adj u v → v ∈ S := by
  have hnot := isStronglyConnected_iff_forall_cut.not.mp h; push Not at hnot
  obtain ⟨S, hne, hnu, hc⟩ := hnot
  exact ⟨S, hne, hnu, fun u hu v huv ↦ by_contra fun hv ↦ hc u hu v hv huv⟩

/-- In any finite strongly connected digraph on at least `2` vertices, `1 ≤ D.minSemidegree`. -/
theorem IsStronglyConnected.one_le_minSemidegree [Fintype V] {D : Digraph V}
    (h2 : 2 ≤ Fintype.card V) (h : D.IsStronglyConnected) : 1 ≤ D.minSemidegree := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [le_minSemidegree_iff]; intro v; obtain ⟨w, hw⟩ := exists_ne v
  refine ⟨Nat.succ_le_iff.mpr (outDegree_pos_iff.mpr ?_),
    Nat.succ_le_iff.mpr (inDegree_pos_iff.mpr ?_)⟩
  · cases ReflTransGen.cases_head (h.reflTransGen v w) with
    | inl heq => exact (hw heq.symm).elim
    | inr hstep => exact let ⟨x, hvx, _⟩ := hstep; ⟨x, hvx⟩
  · cases h.reflTransGen w v with
    | refl => exact (hw rfl).elim
    | @tail y _ _ hyv => exact ⟨y, hyv⟩

/-- No tournament on `2` vertices is strongly connected. -/
theorem IsTournament.not_isStronglyConnected_of_card_eq_two [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (h2 : Fintype.card V = 2) : ¬ D.IsStronglyConnected := by
  classical
  intro hSC
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have no_sink : ∀ a b : V, a ≠ b → ¬ D.Adj a b := fun a b hab hadj ↦ by
    have hall : ∀ x : V, x = a ∨ x = b := fun x ↦ by
      have hu : ({a, b} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, h2])
      have hx : x ∈ ({a, b} : Finset V) := hu ▸ Finset.mem_univ x; simpa using hx
    have hnu : ({b} : Set V) ≠ Set.univ := fun heq ↦
      hab (Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ a))
    obtain ⟨u', hu', w, hw, hbw⟩ := hSC.exists_adj_mem_notMem ⟨b, rfl⟩ hnu
    have hu'b : u' = b := hu'; subst hu'b
    rcases hall w with rfl | rfl
    exacts [hD.isOriented.not_adj_symm hadj hbw, hw rfl]
  rcases hD.adj_or_adj huv with hadj | hadj
  exacts [no_sink u v huv hadj, no_sink v u huv.symm hadj]

/-- Every strongly connected finite tournament on at least `2` vertices has at least `3` vertices.
-/
theorem IsTournament.three_le_card_of_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (h2 : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) :
    3 ≤ Fintype.card V := by
  by_contra hlt; exact hD.not_isStronglyConnected_of_card_eq_two (by omega) hSC

private lemma two_mul_minOutDegree_le_of_closed_out [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) {A : Finset V} (hAne : A.Nonempty)
    (hclosed : ∀ a ∈ A, ∀ w : V, D.Adj a w → w ∈ A) : 2 * D.minOutDegree ≤ A.card - 1 := by
  have hsum : ∑ a ∈ A, D.outDegree a = D.arcCountBetween A A := by
    rw [arcCountBetween_eq_sum_outNeighbor]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [outDegree_eq_ncard]; congr 1
    exact (Set.inter_eq_left.mpr fun w hw ↦ hclosed a ha w hw).symm
  have hle : A.card * (2 * D.minOutDegree) ≤ A.card * (A.card - 1) := calc
    A.card * (2 * D.minOutDegree) = 2 * ∑ _a ∈ A, D.minOutDegree := by
      rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ 2 * ∑ a ∈ A, D.outDegree a :=
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a _ ↦ D.minOutDegree_le a)
    _ = 2 * D.arcCountBetween A A := by rw [hsum]
    _ ≤ A.card * (A.card - 1) := two_mul_arcCountBetween_self_le hor A
  exact Nat.le_of_mul_le_mul_left hle hAne.card_pos

/-- **Folklore semidegree bound**: any non-strongly-connected finite tournament `D` satisfies
`D.minSemidegree ≤ (Fintype.card V - 2) / 4`. -/
theorem IsTournament.minSemidegree_le_of_not_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hns : ¬ D.IsStronglyConnected) :
    D.minSemidegree ≤ (Fintype.card V - 2) / 4 := by
  classical
  obtain ⟨S, hSne, hSnu, hclosed⟩ := exists_cut_of_not_isStronglyConnected hns
  let A : Finset V := Finset.univ.filter (· ∈ S); let B : Finset V := Finset.univ \ A
  have hAne : A.Nonempty := let ⟨s, hs⟩ := hSne; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hBne : B.Nonempty := let ⟨t, ht⟩ := Set.nonempty_compl.mpr hSnu
    ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun hm ↦ ht (Finset.mem_filter.mp hm).2⟩⟩
  have hAB : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hmo : D.minSemidegree ≤ D.minOutDegree := by rw [minSemidegree_def]; exact min_le_left _ _
  have hmi : D.minSemidegree ≤ D.minInDegree := by rw [minSemidegree_def]; exact min_le_right _ _
  by_cases hle : A.card ≤ B.card
  · have h2 := two_mul_minOutDegree_le_of_closed_out hD.isOriented hAne fun a ha w haw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hclosed a (Finset.mem_filter.mp ha).2 w haw⟩
    have hApos := hAne.card_pos; omega
  · have h2rev := two_mul_minOutDegree_le_of_closed_out (isTournament_reverse_iff.mpr hD).isOriented
      hBne fun b hb w hbw ↦ by
        rw [Finset.mem_sdiff] at hb ⊢
        exact ⟨Finset.mem_univ w, fun hwA ↦ hb.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, hclosed w (Finset.mem_filter.mp hwA).2 b hbw⟩)⟩
    rw [minOutDegree_reverse] at h2rev; have hBpos := hBne.card_pos; omega

/-- Small-order equivalence: for `2 ≤ Fintype.card V ≤ 5`, a tournament `D` fails to be strongly
connected iff `D.minSemidegree = 0`. -/
theorem IsTournament.not_isStronglyConnected_iff_minSemidegree_eq_zero [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (h2 : 2 ≤ Fintype.card V) (h5 : Fintype.card V ≤ 5) :
    ¬ D.IsStronglyConnected ↔ D.minSemidegree = 0 :=
  ⟨fun hns ↦ by have hle := hD.minSemidegree_le_of_not_isStronglyConnected hns; omega,
   fun h0 hSC ↦ by have h1 := hSC.one_le_minSemidegree h2; omega⟩

end FolkloreSemidegree

/-! ### 3. Balanced Multipartite Tournaments and Maximal-Tournament Partitions -/

section BalancedMultipartite
variable {V ι : Type*}

/-- A finite digraph `D` is an `r`-balanced multipartite tournament with part map `part : V → ι`
if it is a multipartite tournament whose part fibers each have cardinality `r`. -/
structure IsBalancedMultipartite [Fintype V] (D : Digraph V) (part : V → ι) (r : ℕ) : Prop where
  /-- `D` is a multipartite tournament with respect to `part`. -/
  isMultipartiteTournament : D.IsMultipartiteTournament part
  /-- Every part fiber `{v : V | part v = i}` has cardinality `r`. -/
  card_part_eq : ∀ i : ι, ({v : V | part v = i} : Set V).ncard = r

lemma isBalancedMultipartite_def [Fintype V] (D : Digraph V) (part : V → ι) (r : ℕ) :
    D.IsBalancedMultipartite part r =
      (D.IsMultipartiteTournament part ∧ ∀ i : ι, ({v : V | part v = i} : Set V).ncard = r) :=
  propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[grind =] theorem isBalancedMultipartite_iff [Fintype V] {D : Digraph V} {part : V → ι}
    {r : ℕ} :
    D.IsBalancedMultipartite part r ↔
      D.IsMultipartiteTournament part ∧ ∀ i : ι, ({v : V | part v = i} : Set V).ncard = r :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsBalancedMultipartite.card_filter_eq [Fintype V] [DecidableEq ι] {D : Digraph V}
    {part : V → ι} {r : ℕ} (hD : D.IsBalancedMultipartite part r) (i : ι) :
    (Finset.univ.filter fun v ↦ part v = i).card = r := by
  rw [← Set.ncard_coe_finset]; convert hD.card_part_eq i using 2; ext v; simp

/-- Construct `Digraph.IsBalancedMultipartite` from `Finset` fiber cardinalities. -/
theorem IsBalancedMultipartite.of_card_filter_eq [Fintype V] [DecidableEq ι] {D : Digraph V}
    {part : V → ι} {r : ℕ} (hmp : D.IsMultipartiteTournament part)
    (hcard : ∀ i : ι, (Finset.univ.filter fun v ↦ part v = i).card = r) :
    D.IsBalancedMultipartite part r where
  isMultipartiteTournament := hmp
  card_part_eq i := by
    have h : ({v : V | part v = i} : Set V) = ↑(Finset.univ.filter fun v ↦ part v = i) := by
      ext v; simp
    rw [h, Set.ncard_coe_finset, hcard i]

@[simp] theorem isBalancedMultipartite_reverse_iff [Fintype V] {D : Digraph V} {part : V → ι}
    {r : ℕ} : D.reverse.IsBalancedMultipartite part r ↔ D.IsBalancedMultipartite part r := by
  simp only [isBalancedMultipartite_iff, isMultipartiteTournament_reverse_iff]

/-- Relabeling part indices by an equivalence preserves and reflects `IsBalancedMultipartite`. -/
theorem isBalancedMultipartite_comp_equiv_iff [Fintype V] {κ : Type*} {D : Digraph V}
    {part : V → ι} (e : ι ≃ κ) {r : ℕ} :
    D.IsBalancedMultipartite (e ∘ part) r ↔ D.IsBalancedMultipartite part r := by
  rw [isBalancedMultipartite_iff, isBalancedMultipartite_iff]
  refine ⟨fun ⟨hmp, hc⟩ ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hmp, hc⟩ ↦ ⟨hmp.comp_equiv e, fun k ↦ ?_⟩⟩
  · simpa [Function.comp_def] using hmp.comp_equiv e.symm
  · convert hc (e i) using 2; ext v; simp [e.apply_eq_iff_eq]
  · convert hc (e.symm k) using 2; ext v; simp [Equiv.eq_symm_apply]

/-- Digraph isomorphisms preserve and reflect balanced multipartite tournaments. -/
theorem Iso.isBalancedMultipartite_iff [Fintype V] {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {part : W → ι} {r : ℕ} :
    D.IsBalancedMultipartite (part ∘ φ) r ↔ E.IsBalancedMultipartite part r := by
  rw [Digraph.isBalancedMultipartite_iff, Digraph.isBalancedMultipartite_iff,
    φ.isMultipartiteTournament_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  have himg : φ '' {u : V | part (φ u) = i} = {w : W | part w = i} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ hu, fun hw ↦ let ⟨u, hu⟩ := φ.surjective w; ⟨u, hu ▸ hw, hu⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]; rfl

namespace IsBalancedMultipartite
variable [Fintype V] {D : Digraph V} {part : V → ι} {r : ℕ}

/-- Positivity bounds `1 ≤ r ∧ 2 ≤ Fintype.card ι` for a balanced multipartite tournament. -/
theorem pos_order [Fintype ι] (hD : D.IsBalancedMultipartite part r) :
    1 ≤ r ∧ 2 ≤ Fintype.card ι := by
  obtain ⟨i⟩ := hD.isMultipartiteTournament.nontrivial.to_nonempty
  obtain ⟨v, hv⟩ := hD.isMultipartiteTournament.surjective i
  exact ⟨hD.card_part_eq i ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩,
    Fintype.one_lt_card_iff_nontrivial.mpr hD.isMultipartiteTournament.nontrivial⟩

/-- The total vertex count of a balanced multipartite tournament is `r * Fintype.card ι`. -/
theorem card_eq_mul [Fintype ι] (hD : D.IsBalancedMultipartite part r) :
    Fintype.card V = r * Fintype.card ι := by
  classical
  have hsum : ∑ i : ι, (Finset.univ.filter fun v ↦ part v = i).card = Fintype.card V := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp
    · exact fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ hij (h1.symm.trans h2)
  rw [← hsum, Finset.sum_congr rfl fun i _ ↦ hD.card_filter_eq i, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- At every vertex of a balanced multipartite tournament, `d⁺(v) + d⁻(v) = r * (|ι| - 1)`. -/
theorem outDegree_add_inDegree_eq [Fintype ι] (hD : D.IsBalancedMultipartite part r) (v : V) :
    D.outDegree v + D.inDegree v = r * (Fintype.card ι - 1) := by
  rw [hD.isMultipartiteTournament.outDegree_add_inDegree_eq_card_sub v,
    hD.card_part_eq (part v), hD.card_eq_mul]
  have h1 : 1 ≤ Fintype.card ι := by have hpos := hD.pos_order.2; omega
  rcases Nat.exists_eq_add_of_le h1 with ⟨k, hk⟩
  rw [hk]; simp only [Nat.add_sub_cancel_left]; ring_nf; omega

/-- Degree balance of a balanced multipartite tournament via `outDegree`. -/
theorem isBalanced_iff_outDegree_eq [Fintype ι] (hD : D.IsBalancedMultipartite part r) :
    D.IsBalanced ↔ ∀ v : V, 2 * D.outDegree v = r * (Fintype.card ι - 1) := by
  rw [isBalanced_iff]
  exact forall_congr' fun v ↦ by have hdeg := hD.outDegree_add_inDegree_eq v; omega

/-- Degree balance of a balanced multipartite tournament via `inDegree`. -/
theorem isBalanced_iff_inDegree_eq [Fintype ι] (hD : D.IsBalancedMultipartite part r) :
    D.IsBalanced ↔ ∀ v : V, 2 * D.inDegree v = r * (Fintype.card ι - 1) := by
  rw [hD.isBalanced_iff_outDegree_eq]
  exact forall_congr' fun v ↦ by have hdeg := hD.outDegree_add_inDegree_eq v; omega

end IsBalancedMultipartite

section MaxAndStrongTournamentPartition
variable [Fintype V] [Fintype ι]

/-- `P` is a maximal-tournament partition relative to `ι` if every part `S ∈ P.parts` induces a
tournament of cardinality `Fintype.card ι`. -/
@[nolint unusedArguments]
def IsMaxTournamentPartition [DecidableEq V] (D : Digraph V) (_part : V → ι)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S ∈ P.parts, (D.induce (S : Set V)).IsTournament ∧ S.card = Fintype.card ι

lemma isMaxTournamentPartition_def [DecidableEq V] (D : Digraph V) (part : V → ι)
    (P : Finpartition (Finset.univ : Finset V)) :
    D.IsMaxTournamentPartition part P =
      ∀ S ∈ P.parts, (D.induce (S : Set V)).IsTournament ∧ S.card = Fintype.card ι := rfl

@[grind =] theorem isMaxTournamentPartition_iff [DecidableEq V] {D : Digraph V}
    {part : V → ι} {P : Finpartition (Finset.univ : Finset V)} :
    D.IsMaxTournamentPartition part P ↔
      ∀ S ∈ P.parts, (D.induce (S : Set V)).IsTournament ∧ S.card = Fintype.card ι := .rfl

@[simp] theorem isMaxTournamentPartition_reverse_iff [DecidableEq V] {D : Digraph V}
    {part : V → ι} {P : Finpartition (Finset.univ : Finset V)} :
    D.reverse.IsMaxTournamentPartition part P ↔ D.IsMaxTournamentPartition part P := by
  simp only [isMaxTournamentPartition_iff, ← reverse_induce, isTournament_reverse_iff]

/-- Digraph isomorphisms preserve and reflect maximal-tournament partitions. -/
theorem Iso.isMaxTournamentPartition_iff {W κ : Type*} [Fintype W] [Fintype κ] [DecidableEq V]
    [DecidableEq W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (e : ι ≃ κ)
    {part : W → κ} (P : Finpartition (Finset.univ : Finset V)) :
    E.IsMaxTournamentPartition part (finpartitionMapEquiv φ.toEquiv P) ↔
      D.IsMaxTournamentPartition (e.symm ∘ part ∘ φ) P := by
  simp only [Digraph.isMaxTournamentPartition_iff, mem_parts_finpartitionMapEquiv,
    forall_exists_index, and_imp, Fintype.card_congr e.symm]
  refine ⟨fun h S hS ↦ ?_, fun h T S hS hTS ↦ ?_⟩
  · obtain ⟨hT, hc⟩ := h (S.map φ.toEquiv.toEmbedding) S hS rfl
    rw [coe_finset_map] at hT; rw [Finset.card_map] at hc
    exact ⟨(φ.induce (S : Set V)).isTournament_iff.mpr hT, hc⟩
  · subst hTS; rw [coe_finset_map, Finset.card_map]
    exact ⟨(φ.induce (S : Set V)).isTournament_iff.mp (h S hS).1, (h S hS).2⟩

/-- In a multipartite tournament, `P` is a maximal-tournament partition iff each part meets every
part fiber `{v | part v = i}` in a single vertex. -/
theorem isMaxTournamentPartition_iff_ncard_eq_one [DecidableEq V] {D : Digraph V} {part : V → ι}
    (hD : D.IsMultipartiteTournament part) {P : Finpartition (Finset.univ : Finset V)} :
    D.IsMaxTournamentPartition part P ↔
      ∀ S ∈ P.parts, ∀ i : ι, ({v : V | v ∈ S ∧ part v = i} : Set V).ncard = 1 := by
  classical
  rw [isMaxTournamentPartition_iff]
  refine forall₂_congr fun S _ ↦ ⟨?_, fun hfib ↦ ?_⟩
  · rintro ⟨hT, hcard⟩ i
    have hinj : Set.InjOn part (S : Set V) := fun u hu v hv heq ↦ by_contra fun hne ↦
      (hT.adj_or_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (fun h ↦ hne (congrArg Subtype.val h))).elim
        (fun huv ↦ hD.not_adj_of_part_eq heq (induce_adj.mp huv))
        (fun hvu ↦ hD.not_adj_of_part_eq heq.symm (induce_adj.mp hvu))
    have huniv := Finset.eq_univ_of_card (S.image part)
      ((Finset.card_image_of_injOn hinj).trans hcard)
    obtain ⟨v, hvS, hvi⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ i)
    have hset : ({x : V | x ∈ S ∧ part x = i} : Set V) = {v} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxS, hxi⟩ ↦ hinj hxS hvS (hxi.trans hvi.symm), fun hx ↦ hx ▸ ⟨hvS, hvi⟩⟩
    rw [hset, Set.ncard_singleton]
  · have hinj : Set.InjOn part (S : Set V) := fun u hu v hv heq ↦ by
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hfib (part u))
      have huw : u ∈ ({v | v ∈ S ∧ part v = part u} : Set V) := ⟨hu, rfl⟩
      have hvw : v ∈ ({v | v ∈ S ∧ part v = part u} : Set V) := ⟨hv, heq.symm⟩
      rw [hw] at huw hvw
      exact (Set.mem_singleton_iff.mp huw).trans (Set.mem_singleton_iff.mp hvw).symm
    refine ⟨?_, ?_⟩
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      exact ⟨hD.isLoopless.induce _, fun ⟨u, hu⟩ ⟨v, hv⟩ hne ↦ by
        simpa [induce_adj] using hD.adj_iff_not_adj (fun h ↦ hne (Subtype.ext (hinj hu hv h)))⟩
    · have hsum : ∑ i : ι, (S.filter fun v ↦ part v = i).card = S.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext v; simp
        · exact fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ hij (h1.symm.trans h2)
      have h1 : ∀ i : ι, (S.filter fun v ↦ part v = i).card = 1 := fun i ↦ by
        rw [← Set.ncard_coe_finset]; convert hfib i using 2; ext v; simp
      rw [← hsum]; simp [h1]

/-- Transversal `Finset.filter` characterization of `IsMaxTournamentPartition`. -/
theorem isMaxTournamentPartition_iff_card_filter_part_eq_one [DecidableEq V] [DecidableEq ι]
    {D : Digraph V} {part : V → ι} {r : ℕ} (hD : D.IsBalancedMultipartite part r)
    {P : Finpartition (Finset.univ : Finset V)} :
    D.IsMaxTournamentPartition part P ↔
      ∀ S ∈ P.parts, ∀ i : ι, (S.filter fun v ↦ part v = i).card = 1 := by
  rw [isMaxTournamentPartition_iff_ncard_eq_one hD.isMultipartiteTournament]
  refine forall₂_congr fun S _ ↦ forall_congr' fun i ↦ ?_
  have hset : ({v : V | v ∈ S ∧ part v = i} : Set V) = ↑(S.filter fun v ↦ part v = i) := by
    ext v; simp
  rw [hset, Set.ncard_coe_finset]

/-- Every maximal-tournament partition of an `r`-balanced multipartite tournament has `r` parts. -/
theorem IsMaxTournamentPartition.card_parts_eq [DecidableEq V] {D : Digraph V} {part : V → ι}
    {r : ℕ} (hD : D.IsBalancedMultipartite part r)
    {P : Finpartition (Finset.univ : Finset V)} (hP : D.IsMaxTournamentPartition part P) :
    P.parts.card = r := by
  have hmul : P.parts.card * Fintype.card ι = r * Fintype.card ι := calc
    P.parts.card * Fintype.card ι = ∑ _S ∈ P.parts, Fintype.card ι := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ S ∈ P.parts, S.card := Finset.sum_congr rfl fun S hS ↦ ((hP S hS).2).symm
    _ = Fintype.card V := by simpa [Finset.card_univ] using P.sum_card_parts
    _ = r * Fintype.card ι := hD.card_eq_mul
  have hc := hD.pos_order.2; exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- `P` is a strong tournament partition of `D` (relative to `part`) if it is both a
maximal-tournament partition and a strong finite partition. -/
def IsStrongTournamentPartition [DecidableEq V] (D : Digraph V) (part : V → ι)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  D.IsMaxTournamentPartition part P ∧ D.IsStrongFinpartition P

lemma isStrongTournamentPartition_def [DecidableEq V] (D : Digraph V) (part : V → ι)
    (P : Finpartition (Finset.univ : Finset V)) :
    D.IsStrongTournamentPartition part P =
      (D.IsMaxTournamentPartition part P ∧ D.IsStrongFinpartition P) := rfl

@[grind =] theorem isStrongTournamentPartition_iff [DecidableEq V] {D : Digraph V}
    {part : V → ι} {P : Finpartition (Finset.univ : Finset V)} :
    D.IsStrongTournamentPartition part P ↔
      D.IsMaxTournamentPartition part P ∧ D.IsStrongFinpartition P := .rfl

@[simp] theorem isStrongTournamentPartition_reverse_iff [DecidableEq V] {D : Digraph V}
    {part : V → ι} {P : Finpartition (Finset.univ : Finset V)} :
    D.reverse.IsStrongTournamentPartition part P ↔ D.IsStrongTournamentPartition part P := by
  simp only [isStrongTournamentPartition_iff, isMaxTournamentPartition_reverse_iff,
    isStrongFinpartition_reverse_iff]

/-- Digraph isomorphisms preserve and reflect strong tournament partitions. -/
theorem Iso.isStrongTournamentPartition_iff {W κ : Type*} [Fintype W] [Fintype κ] [DecidableEq V]
    [DecidableEq W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (e : ι ≃ κ)
    {part : W → κ} (P : Finpartition (Finset.univ : Finset V)) :
    E.IsStrongTournamentPartition part (finpartitionMapEquiv φ.toEquiv P) ↔
      D.IsStrongTournamentPartition (e.symm ∘ part ∘ φ) P :=
  and_congr (φ.isMaxTournamentPartition_iff e P) (φ.isStrongFinpartition_iff P)

/-- `D` has a strong tournament partition relative to `part` if some `Finpartition` of
`Finset.univ` satisfies `Digraph.IsStrongTournamentPartition`. -/
def HasStrongTournamentPartition (D : Digraph V) (part : V → ι) : Prop := by
  classical exact ∃ P : Finpartition (Finset.univ : Finset V), D.IsStrongTournamentPartition part P

lemma hasStrongTournamentPartition_def [DecidableEq V] (D : Digraph V) (part : V → ι) :
    D.HasStrongTournamentPartition part =
      ∃ P : Finpartition (Finset.univ : Finset V), D.IsStrongTournamentPartition part P := by
  rw [HasStrongTournamentPartition]
  exact propext (exists_finpartition_decEq_cast (Classical.decEq V) ‹DecidableEq V›
    (fun [DecidableEq V] P ↦ D.IsStrongTournamentPartition part P))

@[simp, grind =] theorem hasStrongTournamentPartition_iff [DecidableEq V] {D : Digraph V}
    {part : V → ι} :
    D.HasStrongTournamentPartition part ↔
      ∃ P : Finpartition (Finset.univ : Finset V), D.IsStrongTournamentPartition part P := by
  rw [hasStrongTournamentPartition_def]

@[simp] theorem hasStrongTournamentPartition_reverse_iff {D : Digraph V} {part : V → ι} :
    D.reverse.HasStrongTournamentPartition part ↔ D.HasStrongTournamentPartition part := by
  classical
  simp only [hasStrongTournamentPartition_iff, isStrongTournamentPartition_reverse_iff]

/-- Digraph isomorphisms preserve and reflect existence of a strong tournament partition. -/
theorem Iso.hasStrongTournamentPartition_iff {W κ : Type*} [Fintype W] [Fintype κ]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (e : ι ≃ κ) {part : W → κ} :
    D.HasStrongTournamentPartition (e.symm ∘ part ∘ φ) ↔ E.HasStrongTournamentPartition part := by
  classical
  simp only [Digraph.hasStrongTournamentPartition_iff]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨finpartitionMapEquiv φ.toEquiv P,
    (φ.isStrongTournamentPartition_iff e P).mpr hP⟩, fun ⟨Q, hQ⟩ ↦
      ⟨(finpartitionMapEquiv φ.toEquiv).symm Q, ?_⟩⟩
  rwa [← φ.isStrongTournamentPartition_iff e ((finpartitionMapEquiv φ.toEquiv).symm Q),
    Equiv.apply_symm_apply]

/-- Every strong tournament partition of an `r`-balanced multipartite tournament yields a strong
`r`-partition. -/
theorem HasStrongTournamentPartition.hasStrongKPartition {D : Digraph V} {part : V → ι} {r : ℕ}
    (hD : D.IsBalancedMultipartite part r) (h : D.HasStrongTournamentPartition part) :
    D.HasStrongKPartition r := by
  classical
  obtain ⟨P, hmax, hstrong⟩ := hasStrongTournamentPartition_iff.mp h
  exact hasStrongKPartition_iff.mpr ⟨P, hmax.card_parts_eq hD, hstrong⟩

end MaxAndStrongTournamentPartition
end BalancedMultipartite

/-! ### 4. Counting Maximal-Tournament Partitions -/

section CountingMaxPartitions
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {D : Digraph V} {part : V → ι} {r : ℕ}

private lemma maxPart_existsUnique (hD : D.IsBalancedMultipartite part r)
    {P : Finpartition (Finset.univ : Finset V)} (hP : D.IsMaxTournamentPartition part P)
    {S : Finset V} (hS : S ∈ P.parts) (i : ι) :
    ∃! v : {v : V // part v = i}, v.1 ∈ S := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
    ((isMaxTournamentPartition_iff_card_filter_part_eq_one hD).mp hP S hS i)
  obtain ⟨hvS, hvi⟩ := Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)
  refine ⟨⟨v, hvi⟩, hvS, fun w hwS ↦ Subtype.ext ?_⟩
  have hw' : w.1 ∈ S.filter (fun x ↦ part x = i) := Finset.mem_filter.mpr ⟨hwS, w.2⟩
  rwa [hv, Finset.mem_singleton] at hw'

/-- **Counting maximal-tournament partitions**: in a balanced multipartite tournament of part size
`r` over index type `ι`, the number of maximal-tournament partitions equals `(r!) ^ (|ι| - 1)`. -/
theorem card_isMaxTournamentPartition_eq (hD : D.IsBalancedMultipartite part r) :
    Nat.card {P : Finpartition (Finset.univ : Finset V) // D.IsMaxTournamentPartition part P} =
      (Nat.factorial r) ^ (Fintype.card ι - 1) := by
  have : DecidableEq ι := Classical.decEq ι
  obtain ⟨i₀⟩ := hD.isMultipartiteTournament.nontrivial.to_nonempty
  let Fiber (i : ι) := {v : V // part v = i}
  have hfib : ∀ i : ι, Fintype.card (Fiber i) = r := fun i ↦ by
    simpa [Fiber, Fintype.card_subtype] using hD.card_filter_eq i
  have hperm : ∀ j : {j : ι // j ≠ i₀}, Fintype.card (Fiber i₀ ≃ Fiber j.1) = Nat.factorial r :=
    fun j ↦ by
      have e0 := Fintype.equivOfCardEq ((hfib i₀).trans (hfib j.1).symm)
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e0.symm), Fintype.card_perm, hfib i₀]
  have hI0 : Fintype.card {j : ι // j ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (· ≠ i₀) = Finset.univ.erase i₀ from by
      ext; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpi : Nat.card ((j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) =
      (Nat.factorial r) ^ (Fintype.card ι - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp [hperm, hI0]
  rw [← hpi]
  let pick (P : Finpartition (Finset.univ : Finset V)) (hP : D.IsMaxTournamentPartition part P)
      (i : ι) (x : V) : Fiber i :=
    (maxPart_existsUnique hD hP (P.part_mem.mpr (Finset.mem_univ x)) i).choose
  have hpick_mem : ∀ (P : Finpartition (Finset.univ : Finset V))
      (hP : D.IsMaxTournamentPartition part P) i x, (pick P hP i x).1 ∈ P.part x :=
    fun P hP i x ↦ (maxPart_existsUnique hD hP (P.part_mem.mpr (Finset.mem_univ x)) i).choose_spec.1
  have hpick_eq : ∀ (P : Finpartition (Finset.univ : Finset V))
      (hP : D.IsMaxTournamentPartition part P) {i x} {w : Fiber i},
      w.1 ∈ P.part x → pick P hP i x = w := fun P hP {i x w} hw ↦
    (maxPart_existsUnique hD hP (P.part_mem.mpr (Finset.mem_univ x)) i).unique
      (hpick_mem P hP i x) hw
  let toFun (P : {P : Finpartition (Finset.univ : Finset V) // D.IsMaxTournamentPartition part P})
      (j : {j : ι // j ≠ i₀}) : Fiber i₀ ≃ Fiber j.1 :=
    { toFun := fun v ↦ pick P.1 P.2 j.1 v.1, invFun := fun w ↦ pick P.1 P.2 i₀ w.1
      left_inv := fun v ↦ hpick_eq P.1 P.2 <| (P.1.part_eq_of_mem
        (P.1.part_mem.mpr (Finset.mem_univ v.1)) (hpick_mem P.1 P.2 j.1 v.1)) ▸
          P.1.mem_part (Finset.mem_univ v.1)
      right_inv := fun w ↦ hpick_eq P.1 P.2 <| (P.1.part_eq_of_mem
        (P.1.part_mem.mpr (Finset.mem_univ w.1)) (hpick_mem P.1 P.2 i₀ w.1)) ▸
          P.1.mem_part (Finset.mem_univ w.1) }
  let extG (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) (i : ι) : Fiber i₀ ≃ Fiber i :=
    if h : i = i₀ then Equiv.cast (by subst h; rfl) else g ⟨i, h⟩
  have hextG_i0 (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) (v : Fiber i₀) :
      (extG g i₀ v).1 = v.1 := by simp [extG]
  have hextG_ne (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) (j : {j : ι // j ≠ i₀}) :
      extG g j.1 = g j := by simp [extG, j.2]
  let block (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) (v : Fiber i₀) : Finset V :=
    Finset.univ.image fun i : ι ↦ (extG g i v).1
  have hblock_mem (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) (v : Fiber i₀)
      (w : V) : w ∈ block g v ↔ (extG g (part w) v).1 = w := by
    simp only [block, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨part w, h⟩⟩
    obtain rfl : i = part w := hi ▸ (extG g i v).2.symm; exact hi
  let invFun (g : (j : {j : ι // j ≠ i₀}) → (Fiber i₀ ≃ Fiber j.1)) :
      {P : Finpartition (Finset.univ : Finset V) // D.IsMaxTournamentPartition part P} :=
    ⟨Finpartition.ofExistsUnique (Finset.univ.image (block g)) (fun _ _ ↦ Finset.subset_univ _)
        (fun x _ ↦ by
          let v : Fiber i₀ := (extG g (part x)).symm ⟨x, rfl⟩
          refine ⟨block g v, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v),
            (hblock_mem g v x).mpr (by simp [v])⟩, ?_⟩
          rintro B ⟨hB, hxB⟩; obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hB
          have hx' : extG g (part x) v' = ⟨x, rfl⟩ := Subtype.ext ((hblock_mem g v' x).mp hxB)
          have hvv' := congrArg (extG g (part x)).symm hx'
          rw [Equiv.symm_apply_apply] at hvv'; rw [hvv'])
        (fun h0 ↦ by
          obtain ⟨v, _, hv0⟩ := Finset.mem_image.mp h0
          have hv_mem : v.1 ∈ block g v := (hblock_mem g v v.1).mpr (by rw [v.2, hextG_i0])
          rw [hv0] at hv_mem; exact Finset.notMem_empty _ hv_mem),
      (isMaxTournamentPartition_iff_card_filter_part_eq_one hD).mpr fun S hS i ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.card_eq_one.mpr ⟨(extG g i v).1, ?_⟩
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, hblock_mem]
        exact ⟨fun ⟨hw1, hw2⟩ ↦ by subst hw2; exact hw1.symm,
          fun hw ↦ by subst hw; exact ⟨by rw [(extG g i v).2], (extG g i v).2⟩⟩⟩
  refine Nat.card_congr
    { toFun := toFun, invFun := invFun, left_inv := fun P ↦ ?_, right_inv := fun g ↦ ?_ }
  · apply Subtype.ext; apply Finpartition.ext; ext S
    change S ∈ Finset.univ.image (block (toFun P)) ↔ S ∈ P.1.parts
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hcard_b : ∀ v : Fiber i₀, (block (toFun P) v).card = Fintype.card ι := fun v ↦ by
      rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by
        rw [← (extG (toFun P) i₁ v).2, h, (extG (toFun P) i₂ v).2], Finset.card_univ]
    have hsub : ∀ v : Fiber i₀, block (toFun P) v ⊆ P.1.part v.1 := fun v w hw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      by_cases hi : i = i₀
      · subst hi; rw [hextG_i0]; exact P.1.mem_part (Finset.mem_univ v.1)
      · rw [hextG_ne (toFun P) ⟨i, hi⟩]; exact hpick_mem P.1 P.2 i v.1
    refine ⟨?_, fun hS ↦ ?_⟩
    · rintro ⟨v, hvS⟩; subst hvS
      have hv_part := P.1.part_mem.mpr (Finset.mem_univ v.1)
      exact (Finset.eq_of_subset_of_card_le (hsub v) (by rw [hcard_b, (P.2 _ hv_part).2])) ▸
        hv_part
    · obtain ⟨v, hv_mem, _⟩ := maxPart_existsUnique hD P.2 hS i₀
      have hpart := P.1.part_eq_of_mem hS hv_mem
      exact ⟨v, Finset.eq_of_subset_of_card_le (hpart ▸ hsub v) (by rw [hcard_b, (P.2 S hS).2])⟩
  · funext j; apply Equiv.ext; intro v; let P := invFun g
    have hv_part : P.1.part v.1 = block g v :=
      P.1.part_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        ((hblock_mem g v v.1).mpr (by rw [v.2, hextG_i0]))
    have hmem : (toFun P j v).1 ∈ block g v := by rw [← hv_part]; exact hpick_mem P.1 P.2 j.1 v.1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    obtain rfl : i = j.1 := (extG g i v).2.symm.trans (hi.symm ▸ (toFun P j v).2)
    rw [hextG_ne] at hi; exact Subtype.ext hi.symm

/-- Every balanced multipartite tournament admits at least one maximal-tournament partition. -/
theorem nonempty_isMaxTournamentPartition (hD : D.IsBalancedMultipartite part r) :
    Nonempty {P : Finpartition (Finset.univ : Finset V) // D.IsMaxTournamentPartition part P} := by
  have hpos : 0 < Nat.card
      {P : Finpartition (Finset.univ : Finset V) // D.IsMaxTournamentPartition part P} := by
    rw [card_isMaxTournamentPartition_eq hD]; exact pow_pos (Nat.factorial_pos r) _
  exact (Nat.card_pos_iff.mp hpos).1

end CountingMaxPartitions

/-! ### 5. Strong Partition Number and Finite Witnesses -/

section StrongPartitionNumber

/-- The strong partition number `ST(r)`: the least `c' ≥ 3` such that every degree-balanced
`r`-balanced `c`-partite tournament with `c ≥ c'` admits a strong tournament partition (defaulting
to `0` when the defining set is empty). -/
noncomputable def stPartitionNumber (r : ℕ) : ℕ :=
  sInf {c' : ℕ | 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
    ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
      Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
      D.HasStrongTournamentPartition part}

lemma stPartitionNumber_def (r : ℕ) :
    stPartitionNumber r = sInf {c' : ℕ | 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
        D.HasStrongTournamentPartition part} := rfl

/-- When the defining set of `stPartitionNumber r` is nonempty, `3 ≤ stPartitionNumber r`. -/
theorem three_le_stPartitionNumber_of_nonempty {r : ℕ}
    (hne : ∃ c' : ℕ, 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
        D.HasStrongTournamentPartition part) : 3 ≤ stPartitionNumber r := by
  have hne' : Set.Nonempty {c' : ℕ | 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
        D.HasStrongTournamentPartition part} := hne
  exact (Nat.sInf_mem hne').1

/-- Upper bound criterion for `stPartitionNumber r`. -/
theorem stPartitionNumber_le {r c' : ℕ} (hc' : 3 ≤ c')
    (huniv : ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
        D.HasStrongTournamentPartition part) : stPartitionNumber r ≤ c' :=
  Nat.sInf_le ⟨hc', huniv⟩

/-- Universe-polymorphic elimination of `stPartitionNumber r`: when `0 < stPartitionNumber r`,
every degree-balanced `r`-balanced multipartite tournament on `stPartitionNumber r ≤ |ι|` parts
admits a strong tournament partition. -/
theorem forall_hasStrongTournamentPartition_of_stPartitionNumber_le {V : Type*} {ι : Type*}
    [Fintype V] [Fintype ι] {D : Digraph V} {part : V → ι} {r : ℕ}
    (hpos : 0 < stPartitionNumber r) (hc : stPartitionNumber r ≤ Fintype.card ι)
    (hD : D.IsBalancedMultipartite part r) (hbal : D.IsBalanced) :
    D.HasStrongTournamentPartition part := by
  have hne : Set.Nonempty {c' : ℕ | 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V' ι' : Type) [Fintype V'] [Fintype ι'] (D' : Digraph V') (part' : V' → ι'),
        Fintype.card ι' = c → D'.IsBalancedMultipartite part' r → D'.IsBalanced →
        D'.HasStrongTournamentPartition part'} := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : stPartitionNumber r = 0 := by rw [stPartitionNumber_def, hemp, Nat.sInf_empty]
    omega
  have hmem := Nat.sInf_mem hne
  let eV := Fintype.equivFin V; let eι := Fintype.equivFin ι
  let D' := D.mapEquiv eV
  let part' : Fin (Fintype.card V) → Fin (Fintype.card ι) := eι ∘ part ∘ eV.symm
  let φ := D.isoMapEquiv eV
  have hpart_eq : eι.symm ∘ part' ∘ φ = part := by ext v; simp [part', φ]
  have hD' : D'.IsBalancedMultipartite part' r := by
    rw [← φ.isBalancedMultipartite_iff]
    exact (isBalancedMultipartite_comp_equiv_iff eι.symm).mp (by simpa [hpart_eq] using hD)
  have hstr := (φ.hasStrongTournamentPartition_iff eι).mpr
    (hmem.2 hc _ _ D' part' (Fintype.card_fin _) hD' (φ.isBalanced_iff.mp hbal))
  rwa [hpart_eq] at hstr

end StrongPartitionNumber

section Witnesses

/-- An `8`-vertex regular `4`-partite tournament of part size `2` admitting no strong tournament
partition, witnessing `5 ≤ c'` for every threshold `c'` in the defining set of `ST(2)`. -/
def nonStrongBalancedTwoFour : Digraph (Fin 4 × Fin 2) where
  Adj u v :=
    (u.1 = 0 ∧ (v = (3, u.2) ∨ v = (1, u.2) ∨ v = (2, u.2 + 1))) ∨
    (u.1 = 1 ∧ (v = (2, u.2) ∨ v = (3, u.2) ∨ v = (0, u.2 + 1))) ∨
    (u.1 = 2 ∧ (v = (0, u.2) ∨ v = (3, u.2) ∨ v = (1, u.2 + 1))) ∨
    (u.1 = 3 ∧ v.1 ≠ 3 ∧ v.2 = u.2 + 1)

lemma nonStrongBalancedTwoFour_def :
    nonStrongBalancedTwoFour = ⟨fun u v ↦
      (u.1 = 0 ∧ (v = (3, u.2) ∨ v = (1, u.2) ∨ v = (2, u.2 + 1))) ∨
      (u.1 = 1 ∧ (v = (2, u.2) ∨ v = (3, u.2) ∨ v = (0, u.2 + 1))) ∨
      (u.1 = 2 ∧ (v = (0, u.2) ∨ v = (3, u.2) ∨ v = (1, u.2 + 1))) ∨
      (u.1 = 3 ∧ v.1 ≠ 3 ∧ v.2 = u.2 + 1)⟩ := rfl

@[simp, grind =] theorem nonStrongBalancedTwoFour_adj (u v : Fin 4 × Fin 2) :
    nonStrongBalancedTwoFour.Adj u v ↔
      (u.1 = 0 ∧ (v = (3, u.2) ∨ v = (1, u.2) ∨ v = (2, u.2 + 1))) ∨
      (u.1 = 1 ∧ (v = (2, u.2) ∨ v = (3, u.2) ∨ v = (0, u.2 + 1))) ∨
      (u.1 = 2 ∧ (v = (0, u.2) ∨ v = (3, u.2) ∨ v = (1, u.2 + 1))) ∨
      (u.1 = 3 ∧ v.1 ≠ 3 ∧ v.2 = u.2 + 1) := .rfl

/-- Decidable adjacency instance for `Digraph.nonStrongBalancedTwoFour`. -/
instance instDecidableRelNonStrongBalancedTwoFourAdj :
    DecidableRel nonStrongBalancedTwoFour.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.1 = 0 ∧ (v = (3, u.2) ∨ v = (1, u.2) ∨ v = (2, u.2 + 1))) ∨
    (u.1 = 1 ∧ (v = (2, u.2) ∨ v = (3, u.2) ∨ v = (0, u.2 + 1))) ∨
    (u.1 = 2 ∧ (v = (0, u.2) ∨ v = (3, u.2) ∨ v = (1, u.2 + 1))) ∨
    (u.1 = 3 ∧ v.1 ≠ 3 ∧ v.2 = u.2 + 1)))

/-- `nonStrongBalancedTwoFour` is a balanced `4`-partite tournament with part size `2`. -/
theorem isBalancedMultipartite_nonStrongBalancedTwoFour :
    nonStrongBalancedTwoFour.IsBalancedMultipartite Prod.fst 2 := by
  refine IsBalancedMultipartite.of_card_filter_eq ⟨?_, ?_, fun i ↦ ⟨(i, 0), rfl⟩, inferInstance⟩
    fun i ↦ by fin_cases i <;> decide
  · rw [isOriented_iff]; decide
  · decide

/-- `nonStrongBalancedTwoFour` is degree-balanced (`d⁺(v) = d⁻(v) = 3` everywhere). -/
theorem isBalanced_nonStrongBalancedTwoFour : nonStrongBalancedTwoFour.IsBalanced := by
  rw [isBalancedMultipartite_nonStrongBalancedTwoFour.isBalanced_iff_outDegree_eq]
  rintro ⟨i, b⟩; rw [outDegree_eq_card_filter]; fin_cases i <;> fin_cases b <;> decide

private lemma not_sc_four_of_zero_deg {U : Finset (Fin 4 × Fin 2)}
    (hT : (nonStrongBalancedTwoFour.induce (U : Set (Fin 4 × Fin 2))).IsTournament)
    (h4 : U.card = 4)
    (hzero : ∃ u ∈ U, (∀ v ∈ U, ¬ nonStrongBalancedTwoFour.Adj u v) ∨
      (∀ v ∈ U, ¬ nonStrongBalancedTwoFour.Adj v u)) :
    ¬ (nonStrongBalancedTwoFour.induce (U : Set (Fin 4 × Fin 2))).IsStronglyConnected := by
  rw [hT.not_isStronglyConnected_iff_minSemidegree_eq_zero (by simp [h4]) (by simp [h4])]
  obtain ⟨u, hu, hu_out | hu_in⟩ := hzero
  · have hle := (nonStrongBalancedTwoFour.induce (U : Set _)).minSemidegree_le_outDegree ⟨u, hu⟩
    have hout0 : (nonStrongBalancedTwoFour.induce (U : Set _)).outDegree ⟨u, hu⟩ = 0 := by
      rw [outDegree_eq_zero_iff]; exact fun v ↦ induce_adj.not.mpr (hu_out v.1 v.2)
    omega
  · have hle := (nonStrongBalancedTwoFour.induce (U : Set _)).minSemidegree_le_inDegree ⟨u, hu⟩
    have hin0 : (nonStrongBalancedTwoFour.induce (U : Set _)).inDegree ⟨u, hu⟩ = 0 := by
      rw [inDegree_eq_zero_iff]; exact fun v ↦ induce_adj.not.mpr (hu_in v.1 v.2)
    omega

/-- `nonStrongBalancedTwoFour` admits no strong tournament partition with respect to `Prod.fst`.
-/
theorem not_hasStrongTournamentPartition_nonStrongBalancedTwoFour :
    ¬ nonStrongBalancedTwoFour.HasStrongTournamentPartition Prod.fst := by
  rw [hasStrongTournamentPartition_iff]; rintro ⟨P, hmax, hstrong⟩
  have hfib := (isMaxTournamentPartition_iff_card_filter_part_eq_one
    isBalancedMultipartite_nonStrongBalancedTwoFour).mp hmax
  let S := P.part (0, 0); let T := P.part (0, 1)
  have hSp : S ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have hTp : T ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have h00 : ((0 : Fin 4), (0 : Fin 2)) ∈ S := P.mem_part (Finset.mem_univ _)
  have h01 : ((0 : Fin 4), (1 : Fin 2)) ∈ T := P.mem_part (Finset.mem_univ _)
  have hST : S ≠ T := fun heq ↦ by
    have h2 : ({(0, 0), (0, 1)} : Finset (Fin 4 × Fin 2)).card ≤ (S.filter (·.1 = 0)).card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨h00, rfl⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨heq ▸ h01, rfl⟩)⟩)
    rw [Finset.card_pair (by decide), hfib S hSp 0] at h2; omega
  have hP : P.parts = {S, T} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hSp, Finset.singleton_subset_iff.mpr hTp⟩) (by
      rw [Finset.card_pair hST,
        hmax.card_parts_eq isBalancedMultipartite_nonStrongBalancedTwoFour])).symm
  have huniq : ∀ {X}, X ∈ P.parts → ∀ {i : Fin 4} {b : Fin 2},
      (i, b) ∈ X → ∀ v ∈ X, v.1 = i → v = (i, b) := fun {X} hX {i b} hib v hv hvi ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hfib X hX i)
    exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨hv, hvi⟩)).trans
      (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨hib, rfl⟩)).symm
  have hpick : ∀ i : Fin 4, ∃ b : Fin 2, (i, b) ∈ S ∧ (i, b + 1) ∈ T := fun i ↦ by
    obtain ⟨⟨i', v2⟩, hv⟩ := Finset.card_eq_one.mp (hfib S hSp i)
    obtain ⟨hvS, hvi⟩ := Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self _)
    dsimp at hvi; subst hvi; refine ⟨v2, hvS, ?_⟩
    obtain ⟨X, hX, hmemX⟩ := P.exists_mem (Finset.mem_univ (i', v2 + 1))
    rcases Finset.mem_insert.mp (hP ▸ hX) with rfl | hXT
    · have h2 := congrArg Prod.snd (huniq hSp hvS (i', v2 + 1) hmemX rfl)
      dsimp at h2; fin_cases v2 <;> simp at h2
    · rwa [← Finset.mem_singleton.mp hXT]
  obtain ⟨b0, hb0S, hb0T⟩ := hpick 1
  obtain ⟨b1, hb1S, hb1T⟩ := hpick 2
  obtain ⟨b2, hb2S, hb2T⟩ := hpick 3
  have two_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hSc : ∀ v ∈ S, v = (0, 0) ∨ v = (1, b0) ∨ v = (2, b1) ∨ v = (3, b2) := fun ⟨i, c⟩ hv ↦ by
    fin_cases i
    · exact .inl (huniq hSp h00 _ hv rfl)
    · exact .inr (.inl (huniq hSp hb0S _ hv rfl))
    · exact .inr (.inr (.inl (huniq hSp hb1S _ hv rfl)))
    · exact .inr (.inr (.inr (huniq hSp hb2S _ hv rfl)))
  have hTc : ∀ v ∈ T, v = (0, 1) ∨ v = (1, b0 + 1) ∨ v = (2, b1 + 1) ∨ v = (3, b2 + 1) :=
    fun ⟨i, c⟩ hv ↦ by
      fin_cases i
      · exact .inl (huniq hTp h01 _ hv rfl)
      · exact .inr (.inl (huniq hTp hb0T _ hv rfl))
      · exact .inr (.inr (.inl (huniq hTp hb1T _ hv rfl)))
      · exact .inr (.inr (.inr (huniq hTp hb2T _ hv rfl)))
  have hit : ∀ {X}, X ∈ P.parts → ∀ u ∈ X, ((∀ v ∈ X, ¬ nonStrongBalancedTwoFour.Adj u v) ∨
      (∀ v ∈ X, ¬ nonStrongBalancedTwoFour.Adj v u)) → False := fun {X} hX u hu hz ↦
    not_sc_four_of_zero_deg (hmax X hX).1 (hmax X hX).2 ⟨u, hu, hz⟩ (hstrong X hX)
  rcases two_cases b0 with rfl | rfl <;> rcases two_cases b1 with rfl | rfl <;>
    rcases two_cases b2 with rfl | rfl
  · exact hit hSp _ hb2S (.inl fun v hv ↦ by rcases hSc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hTp _ hb2T (.inr fun v hv ↦ by rcases hTc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hSp _ h00 (.inr fun v hv ↦ by rcases hSc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hTp _ hb0T (.inl fun v hv ↦ by rcases hTc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hSp _ hb1S (.inr fun v hv ↦ by rcases hSc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hTp _ h01 (.inl fun v hv ↦ by rcases hTc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hSp _ hb1S (.inl fun v hv ↦ by rcases hSc v hv with rfl|rfl|rfl|rfl <;> decide)
  · exact hit hTp _ hb0T (.inr fun v hv ↦ by rcases hTc v hv with rfl|rfl|rfl|rfl <;> decide)

/-- Every threshold `c'` in the defining set of `stPartitionNumber 2` satisfies `5 ≤ c'`. -/
theorem five_le_of_mem_stPartitionSet {c' : ℕ}
    (hc' : 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part 2 → D.IsBalanced →
        D.HasStrongTournamentPartition part) : 5 ≤ c' := by
  by_contra hlt
  exact not_hasStrongTournamentPartition_nonStrongBalancedTwoFour
    (hc'.2 (by omega) (Fin 4 × Fin 2) (Fin 4) nonStrongBalancedTwoFour Prod.fst
      (Fintype.card_fin 4) isBalancedMultipartite_nonStrongBalancedTwoFour
      isBalanced_nonStrongBalancedTwoFour)

/-- Whenever the defining set of `stPartitionNumber 2` is nonempty, `5 ≤ stPartitionNumber 2`. -/
theorem five_le_stPartitionNumber_two
    (hne : ∃ c' : ℕ, 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part 2 → D.IsBalanced →
        D.HasStrongTournamentPartition part) : 5 ≤ stPartitionNumber 2 := by
  have hne' : Set.Nonempty {c' : ℕ | 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part 2 → D.IsBalanced →
        D.HasStrongTournamentPartition part} := hne
  exact five_le_of_mem_stPartitionSet (Nat.sInf_mem hne')

/-- The cyclic `3`-partite blow-up of part size `2` on `Fin 3 × Fin 2`. -/
def cyclicBlowUpThreeTwo : Digraph (Fin 3 × Fin 2) where
  Adj u v := v.1 = u.1 + 1

lemma cyclicBlowUpThreeTwo_def : cyclicBlowUpThreeTwo = ⟨fun u v ↦ v.1 = u.1 + 1⟩ := rfl

@[simp, grind =] theorem cyclicBlowUpThreeTwo_adj (u v : Fin 3 × Fin 2) :
    cyclicBlowUpThreeTwo.Adj u v ↔ v.1 = u.1 + 1 := .rfl

/-- Decidable adjacency instance for `Digraph.cyclicBlowUpThreeTwo`. -/
instance instDecidableRelCyclicBlowUpThreeTwoAdj : DecidableRel cyclicBlowUpThreeTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.1 = u.1 + 1))

/-- `cyclicBlowUpThreeTwo` is a balanced `3`-partite tournament of part size `2`. -/
theorem isBalancedMultipartite_cyclicBlowUpThreeTwo :
    cyclicBlowUpThreeTwo.IsBalancedMultipartite Prod.fst 2 := by
  refine IsBalancedMultipartite.of_card_filter_eq ⟨?_, ?_, fun i ↦ ⟨(i, 0), rfl⟩, inferInstance⟩
    fun i ↦ by fin_cases i <;> decide
  · rintro ⟨u1, _⟩ ⟨v1, _⟩ h1 h2
    simp only [cyclicBlowUpThreeTwo_adj] at h1 h2; fin_cases u1 <;> fin_cases v1 <;> simp at h1 h2
  · rintro ⟨u1, _⟩ ⟨v1, _⟩
    simp only [cyclicBlowUpThreeTwo_adj, ne_eq]; fin_cases u1 <;> fin_cases v1 <;> decide

/-- `cyclicBlowUpThreeTwo` is degree-balanced (`d⁺(v) = d⁻(v) = 2` everywhere). -/
theorem isBalanced_cyclicBlowUpThreeTwo : cyclicBlowUpThreeTwo.IsBalanced := by
  rw [isBalancedMultipartite_cyclicBlowUpThreeTwo.isBalanced_iff_outDegree_eq]
  rintro ⟨i, b⟩; rw [outDegree_eq_card_filter]; fin_cases i <;> fin_cases b <;> decide

/-- Positive witness: `cyclicBlowUpThreeTwo` admits a strong tournament partition. -/
theorem hasStrongTournamentPartition_cyclicBlowUpThreeTwo :
    cyclicBlowUpThreeTwo.HasStrongTournamentPartition Prod.fst := by
  rw [hasStrongTournamentPartition_iff]
  let S (b : Fin 2) : Finset (Fin 3 × Fin 2) := Finset.univ.filter (·.2 = b)
  let P : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)) :=
    Finpartition.ofExistsUnique {S 0, S 1} (fun _ _ ↦ Finset.subset_univ _)
      (fun ⟨i, b⟩ _ ↦ by
        fin_cases b
        · refine ⟨S 0, ⟨Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
            fun X ⟨hX, hx⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · rfl
          · rw [Finset.mem_singleton.mp hX', Finset.mem_filter] at hx; exact absurd hx.2 (by simp)
        · refine ⟨S 1, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, fun X ⟨hX, hx⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · rw [Finset.mem_filter] at hx; exact absurd hx.2 (by simp)
          · exact Finset.mem_singleton.mp hX')
      (by decide)
  have hpart : ∀ b : Fin 2,
      ((cyclicBlowUpThreeTwo.induce (S b : Set (Fin 3 × Fin 2))).IsTournament ∧
        (S b).card = Fintype.card (Fin 3)) ∧
      (cyclicBlowUpThreeTwo.induce (S b : Set (Fin 3 × Fin 2))).IsStronglyConnected := by
    intro b
    refine ⟨⟨?_, by fin_cases b <;> decide⟩, fun ⟨⟨u1, _⟩, hu⟩ ⟨⟨v1, _⟩, hv⟩ ↦ ?_⟩
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨isBalancedMultipartite_cyclicBlowUpThreeTwo.isMultipartiteTournament.isLoopless.induce
          _, fun ⟨⟨u1, _⟩, hu⟩ ⟨⟨v1, _⟩, hv⟩ hne ↦ ?_⟩
      simp only [induce_adj, cyclicBlowUpThreeTwo_adj]
      have hne1 : u1 ≠ v1 := fun h ↦ hne (Subtype.ext (Prod.ext h
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)))
      fin_cases u1 <;> fin_cases v1 <;> simp_all
    · have hstep : ∀ i : Fin 3, (cyclicBlowUpThreeTwo.induce (S b : Set (Fin 3 × Fin 2))).Adj
          ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          ⟨(i + 1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := fun _ ↦
        induce_adj.mpr rfl
      have heq : ∀ {i : Fin 3} {c : Fin 2} (hc : (i, c) ∈ S b),
          (⟨(i, c), hc⟩ : (S b : Set _)) =
            ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := fun hc ↦
        Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hc).2)
      rw [heq hu, heq hv]; fin_cases u1 <;> fin_cases v1
      exacts [.refl, .single (hstep 0), (ReflTransGen.single (hstep 0)).tail (hstep 1),
        (ReflTransGen.single (hstep 1)).tail (hstep 2), .refl, .single (hstep 1),
        .single (hstep 2), (ReflTransGen.single (hstep 2)).tail (hstep 0), .refl]
  refine ⟨P, ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩⟩ <;>
    rcases Finset.mem_insert.mp hX with rfl | hX'
  exacts [(hpart 0).1, (Finset.mem_singleton.mp hX') ▸ (hpart 1).1,
    (hpart 0).2, (Finset.mem_singleton.mp hX') ▸ (hpart 1).2]

end Witnesses

end Digraph
