module

public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.K4MinorFree
import PaperLib.Combinatorics.GraphMinor.Treewidth
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Apex Forests, the 3-Sun Graph, Minor Heredity, and Forbidden Minors

This module introduces **apex forests** (`SimpleGraph.IsApexForest`, simple graphs of feedback
vertex number at most `1`) and establishes minor-heredity and the complete Dinneen–Cattell–Fellows
($k = 1$) forbidden-minor characterization using the canonical **$3$-sun graph**
(`SimpleGraph.threeSunGraph` from `ChordalMetric`):

1. **Apex forests and minor heredity (`SimpleGraph.IsApexForest`)**: equivalence between
   `G.feedbackVertexNum ≤ 1` and `G.IsAcyclic ∨ ∃ v, (G.induce {v}ᶜ).IsAcyclic`, isomorphism
   invariance, spanning-subgraph antitonicity, small-order membership (`≤ 3` vertices), and
   closure under `SimpleGraph.IsMinor`.
2. **Obstructions $\{K_4, S_3, K_3 \oplus K_3\}$**: non-apex-forest proofs for
   `completeGraph (Fin 4)`, `threeSunGraph`, and `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)`,
   and pairwise `SimpleGraph.IsMinor`-incomparability among those three obstructions.
3. **Dinneen–Cattell–Fellows ($k = 1$) forbidden-minor characterization**:
   `SimpleGraph.isApexForest_iff_not_isMinor_forbidden` proving that a finite simple graph `G` is
   an apex forest if and only if `G` excludes `completeGraph (Fin 4)`, `threeSunGraph`, and
   `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)` as minors.

## Main declarations

* `SimpleGraph.IsApexForest`, `SimpleGraph.isApexForest_def`, `SimpleGraph.isApexForest_iff`,
  `SimpleGraph.isApexForest_iff_isAcyclic_or_exists`, `SimpleGraph.isApexForest_iff_exists`,
  `SimpleGraph.IsAcyclic.isApexForest`, `SimpleGraph.IsApexForest.of_induce_compl_singleton`,
  `SimpleGraph.Iso.isApexForest_iff`, `SimpleGraph.IsApexForest.anti`,
  `SimpleGraph.IsApexForest.of_isMinor`, `SimpleGraph.isApexForest_of_card_le_three`.
* `SimpleGraph.not_isApexForest_threeSunGraph`,
  `SimpleGraph.not_isApexForest_completeGraph_fin4`,
  `SimpleGraph.not_isApexForest_sum_completeGraph_fin3`,
  `SimpleGraph.minimalObstructions_isApexForest_incomparable`,
  `SimpleGraph.isApexForest_iff_not_isMinor_forbidden`.
-/

public section

namespace SimpleGraph

section ApexForestBasics

variable {V W : Type*}

/-- A simple graph `G` is an **apex forest** if its feedback vertex number is at most `1`
(equivalently, `G` is acyclic or admits a vertex whose deletion leaves an acyclic graph). -/
def IsApexForest (G : SimpleGraph V) : Prop :=
  G.feedbackVertexNum ≤ 1

/-- Definitional expansion of `SimpleGraph.IsApexForest`. -/
lemma isApexForest_def (G : SimpleGraph V) :
    G.IsApexForest = (G.feedbackVertexNum ≤ 1) := by rfl

/-- Logical characterization of `SimpleGraph.IsApexForest`. -/
@[simp, grind =]
theorem isApexForest_iff {G : SimpleGraph V} :
    G.IsApexForest ↔ G.feedbackVertexNum ≤ 1 := by rfl

/-- Every acyclic graph is an apex forest. -/
theorem IsAcyclic.isApexForest {G : SimpleGraph V} (hG : G.IsAcyclic) : G.IsApexForest := by
  rw [isApexForest_iff, feedbackVertexNum_eq_zero.mpr hG]
  simp

/-- If deleting a single vertex `v` leaves an acyclic graph, then `G` is an apex forest. -/
theorem IsApexForest.of_induce_compl_singleton {G : SimpleGraph V} (v : V)
    (hv : (G.induce ({v}ᶜ : Set V)).IsAcyclic) : G.IsApexForest := by
  rw [isApexForest_iff]
  have hS : G.IsFeedbackVertexSet {v} := isFeedbackVertexSet_iff.mpr hv
  exact hS.feedbackVertexNum_le.trans (by simp)

/-- `G` is an apex forest if and only if `G` is acyclic or deleting some vertex makes `G`
acyclic. -/
theorem isApexForest_iff_isAcyclic_or_exists {G : SimpleGraph V} :
    G.IsApexForest ↔ G.IsAcyclic ∨ ∃ v : V, (G.induce ({v}ᶜ : Set V)).IsAcyclic := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsAcyclic.isApexForest fun ⟨v, hv⟩ ↦
    .of_induce_compl_singleton v hv⟩
  obtain ⟨S, hS_card, hS⟩ := G.feedbackVertexNum_exists
  have hle : S.encard ≤ 1 := hS_card.trans_le h
  rcases Set.encard_le_one_iff_eq.mp hle with rfl | ⟨v, rfl⟩
  · exact .inl (isFeedbackVertexSet_empty.mp hS)
  · exact .inr ⟨v, isFeedbackVertexSet_iff.mp hS⟩

/-- On a nonempty vertex type, `G` is an apex forest if and only if deleting some vertex leaves an
acyclic graph. -/
theorem isApexForest_iff_exists [Nonempty V] {G : SimpleGraph V} :
    G.IsApexForest ↔ ∃ v : V, (G.induce ({v}ᶜ : Set V)).IsAcyclic := by
  rw [isApexForest_iff_isAcyclic_or_exists]
  refine ⟨fun h ↦ h.elim (fun hA ↦ ⟨Classical.arbitrary V, hA.induce _⟩) id, Or.inr⟩

/-- Graph isomorphisms preserve and reflect `IsApexForest`. -/
theorem Iso.isApexForest_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsApexForest ↔ H.IsApexForest := by
  simp [feedbackVertexNum_congr e]

/-- Spanning-subgraph antitonicity of `IsApexForest`. -/
theorem IsApexForest.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (hG₂ : G₂.IsApexForest) :
    G₁.IsApexForest := by
  rw [isApexForest_iff] at hG₂ ⊢
  exact (feedbackVertexNum_mono hle).trans hG₂

private lemma isMinor_induce_of_subset_compl {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {v : V} (hsub : ∀ w : W, B w ⊆ ({v}ᶜ : Set V)) :
    IsMinor H (G.induce ({v}ᶜ : Set V)) := by
  let B' : W → Set ({v}ᶜ : Set V) := fun w ↦ Subtype.val ⁻¹' B w
  refine ⟨B', ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun w₁ w₂ hadj ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨⟨x, hsub w hx⟩, hx⟩
  · let iso : G.induce (B w) ≃g (G.induce ({v}ᶜ : Set V)).induce (B' w) :=
      ⟨⟨fun x ↦ ⟨⟨x.1, hsub w x.2⟩, x.2⟩, fun x ↦ ⟨x.1.1, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact iso.connected_iff.mp (hB.connected w)
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
  · obtain ⟨x, hx, y, hy, hadj'⟩ := hB.exists_adj hadj
    exact ⟨⟨x, hsub w₁ hx⟩, hx, ⟨y, hsub w₂ hy⟩, hy, hadj'⟩

/-- Minor closure of `IsApexForest` across arbitrary vertex types. -/
theorem IsApexForest.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hmin : IsMinor H G) (hG : G.IsApexForest) : H.IsApexForest := by
  rcases isApexForest_iff_isAcyclic_or_exists.mp hG with hA | ⟨v, hv⟩
  · refine IsAcyclic.isApexForest (isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hK3 ↦ ?_)
    exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hA (hK3.trans hmin)
  · obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hmin
    by_cases hex : ∃ w₀ : W, v ∈ B w₀
    · obtain ⟨w₀, hw₀⟩ := hex
      have hB_ind : IsMinorModel (H.induce ({w₀}ᶜ : Set W)) G (fun w ↦ B w.1) :=
        ⟨fun w ↦ hB.nonempty w.1, fun w ↦ hB.connected w.1,
          fun _ _ hne ↦ hB.disjoint (Subtype.coe_ne_coe.mpr hne),
          fun _ _ hadj ↦ hB.exists_adj hadj⟩
      have hsub : ∀ w : ({w₀}ᶜ : Set W), B w.1 ⊆ ({v}ᶜ : Set V) := fun w x hx hxv ↦
        Set.disjoint_left.mp (hB.disjoint w.2) hx (hxv ▸ hw₀)
      have hmin' := isMinor_induce_of_subset_compl hB_ind hsub
      refine IsApexForest.of_induce_compl_singleton w₀
        (isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hK3 ↦ ?_)
      exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hv (hK3.trans hmin')
    · push Not at hex
      have hmin' := isMinor_induce_of_subset_compl hB fun w x hx hxv ↦
        hex w (by rwa [Set.mem_singleton_iff.mp hxv] at hx)
      refine IsAcyclic.isApexForest
        (isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hK3 ↦ ?_)
      exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hv (hK3.trans hmin')

/-- Every graph on at most `3` vertices is an apex forest. -/
theorem isApexForest_of_card_le_three [Fintype V] (G : SimpleGraph V) (hcard : Fintype.card V ≤ 3) :
    G.IsApexForest := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    refine IsApexForest.of_induce_compl_singleton v (IsAcyclic.of_card_le_two ?_)
    rw [ENat.card_coe_set_eq, Set.encard_eq_coe_toFinset_card]
    have hcard_c : ({v}ᶜ : Set V).toFinset.card ≤ 2 := by
      have h1 : ({v}ᶜ : Set V).toFinset = ({v} : Finset V)ᶜ := by ext x; simp
      rw [h1, Finset.card_compl, Finset.card_singleton]
      omega
    exact_mod_cast hcard_c
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have : Subsingleton V := ⟨fun a ↦ isEmptyElim a⟩
    exact IsAcyclic.of_subsingleton.isApexForest

end ApexForestBasics

section ThreeSunAndObstructions

/-- `completeGraph (Fin 4)` is not an apex forest. -/
theorem not_isApexForest_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsApexForest := by
  rw [isApexForest_iff, feedbackVertexNum_completeGraph_fin_four]
  decide

/-- The $3$-sun graph `threeSunGraph` is not an apex forest. -/
theorem not_isApexForest_threeSunGraph : ¬ threeSunGraph.IsApexForest := by
  rw [isApexForest_iff_exists]
  rintro ⟨v, hv⟩
  have htri : ∀ a b c : Fin 6,
      (a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        threeSunGraph.Adj a b ∧ threeSunGraph.Adj b c ∧ threeSunGraph.Adj a c) → False := by
    rintro a b c ⟨hav, hbv, hcv, hab, hbc, hac, h1, h2, h3⟩
    let f : Fin 3 ↪ ({v}ᶜ : Set (Fin 6)) :=
      ⟨fun i ↦ match i with | 0 => ⟨a, hav⟩ | 1 => ⟨b, hbv⟩ | 2 => ⟨c, hcv⟩, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]⟩
    refine hv.cliqueFree_three (Finset.univ.map f) ⟨fun x hx y hy hxy ↦ ?_, by simp⟩
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
    fin_cases i <;> fin_cases j <;>
      first | exact (hxy rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
        exact h3 | exact h3.symm
  fin_cases v <;> first
    | exact htri 1 2 4 (by decide) | exact htri 0 2 5 (by decide) | exact htri 0 1 3 (by decide)

/-- The disjoint union $K_3 \oplus K_3$ is not an apex forest. -/
theorem not_isApexForest_sum_completeGraph_fin3 :
    ¬ (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).IsApexForest := by
  rw [isApexForest_iff_exists]
  rintro ⟨v | v, hv⟩
  · let f : Fin 3 ↪ ({Sum.inl v}ᶜ : Set (Fin 3 ⊕ Fin 3)) :=
      ⟨fun i ↦ ⟨.inr i, by simp⟩, fun _ _ h ↦ Sum.inr.inj (Subtype.ext_iff.mp h)⟩
    refine hv.cliqueFree_three (Finset.univ.map f) ⟨fun x hx y hy hxy ↦ ?_, by simp⟩
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩; rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
    exact (sum_adj_inr (G := completeGraph (Fin 3)) (H := completeGraph (Fin 3))).mpr
      fun hij ↦ hxy (congrArg f hij)
  · let f : Fin 3 ↪ ({Sum.inr v}ᶜ : Set (Fin 3 ⊕ Fin 3)) :=
      ⟨fun i ↦ ⟨.inl i, by simp⟩, fun _ _ h ↦ Sum.inl.inj (Subtype.ext_iff.mp h)⟩
    refine hv.cliqueFree_three (Finset.univ.map f) ⟨fun x hx y hy hxy ↦ ?_, by simp⟩
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩; rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
    exact (sum_adj_inl (G := completeGraph (Fin 3)) (H := completeGraph (Fin 3))).mpr
      fun hij ↦ hxy (congrArg f hij)

private lemma not_isMinor_sum_of_connected {U V₁ V₂ : Type*} [Fintype U] [Fintype V₁]
    [Fintype V₂] {H : SimpleGraph U} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hH : H.Connected) (h₁ : Fintype.card V₁ < Fintype.card U)
    (h₂ : Fintype.card V₂ < Fintype.card U) : ¬ IsMinor H (G₁ ⊕g G₂) := by
  rintro ⟨B, hB⟩; obtain ⟨w₀⟩ := hH.nonempty
  have hU_conn : ((G₁ ⊕g G₂).induce (⋃ w ∈ (Set.univ : Set U), B w)).Connected :=
    hB.connected_biUnion (@Connected.mk _ _
      (fun x y ↦ ((hH.preconnected x.val y.val).some.induce _ fun _ _ ↦ trivial).reachable)
      ⟨⟨w₀, Set.mem_univ w₀⟩⟩)
  have hsame_side : ∀ {x y : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Reachable x y → x.isLeft = y.isLeft := by
    rintro x y ⟨p⟩; induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine (?_ : a.isLeft = b.isLeft).trans ih
      rcases a with a | a <;> rcases b with b | b
      · rfl
      · exact (not_adj_sum_inl_inr a b hadj).elim
      · exact (not_adj_sum_inl_inr b a hadj.symm).elim
      · rfl
  choose f hf using fun w ↦ hB.nonempty w
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hf a) (hab ▸ hf b)
  have hreach : ∀ w : U, (G₁ ⊕g G₂).Reachable (f w₀) (f w) := fun w ↦ by
    obtain ⟨p⟩ := hU_conn.preconnected ⟨f w₀, Set.mem_biUnion trivial (hf w₀)⟩
      ⟨f w, Set.mem_biUnion trivial (hf w)⟩
    exact (p.map (Embedding.induce _).toHom).reachable
  rcases h0 : f w₀ with a₀ | b₀
  · have hl : ∀ w, ∃ v : V₁, f w = .inl v := fun w ↦ by
      have h := hsame_side (hreach w); rw [h0] at h
      cases hfw : f w with | inl v => exact ⟨v, rfl⟩ | inr _ => simp [hfw] at h
    choose g hg using hl
    have hinj : Function.Injective g := fun w₁ w₂ heq ↦
      hf_inj ((hg w₁).trans ((congrArg Sum.inl heq).trans (hg w₂).symm))
    exact Nat.not_le.mpr h₁ (Fintype.card_le_of_injective g hinj)
  · have hr : ∀ w, ∃ v : V₂, f w = .inr v := fun w ↦ by
      have h := hsame_side (hreach w); rw [h0] at h
      cases hfw : f w with | inr v => exact ⟨v, rfl⟩ | inl _ => simp [hfw] at h
    choose g hg using hr
    have hinj : Function.Injective g := fun w₁ w₂ heq ↦
      hf_inj ((hg w₁).trans ((congrArg Sum.inr heq).trans (hg w₂).symm))
    exact Nat.not_le.mpr h₂ (Fintype.card_le_of_injective g hinj)

/-- The three minimal forbidden minors for apex forests — `completeGraph (Fin 4)`, `threeSunGraph`,
and `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)` — are pairwise `IsMinor`-incomparable. -/
theorem minimalObstructions_isApexForest_incomparable :
    ¬ IsMinor (completeGraph (Fin 4)) threeSunGraph ∧
    ¬ IsMinor threeSunGraph (completeGraph (Fin 4)) ∧
    ¬ IsMinor (completeGraph (Fin 4)) (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) ∧
    ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) (completeGraph (Fin 4)) ∧
    ¬ IsMinor threeSunGraph (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) ∧
    ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) threeSunGraph := by
  refine ⟨?_, fun h ↦ absurd h.card_le (by decide), ?_, fun h ↦ absurd h.card_le (by decide),
    ?_, ?_⟩
  · rintro ⟨B, hB⟩
    have hex3 : ∀ i : Fin 4, ∃ x ∈ B i, x.val < 3 := fun i ↦ by
      by_contra hno; push Not at hno
      obtain ⟨v, hv⟩ := hB.nonempty i
      have hno_adj : ∀ a b : ↥(B i), ¬ (threeSunGraph.induce (B i)).Adj a b := fun a b hadj ↦ by
        have ha3 := hno a.1 a.2; have hb3 := hno b.1 b.2
        change threeSunGraph.Adj a.1 b.1 at hadj
        simp only [threeSunGraph_adj_iff, Fin.ext_iff] at hadj; omega
      have hsingle : ∀ y ∈ B i, y = v := fun y hy ↦ by
        obtain ⟨p⟩ := (hB.connected i).preconnected ⟨v, hv⟩ ⟨y, hy⟩
        cases p with
        | nil => rfl
        | @cons _ b _ hadj _ => exact (hno_adj ⟨v, hv⟩ b hadj).elim
      choose x hx nb hnb_mem hnb_adj using fun j : {j : Fin 4 // j ≠ i} ↦ hB.exists_adj j.2.symm
      have hnb_adj' : ∀ j : {j : Fin 4 // j ≠ i}, threeSunGraph.Adj v (nb j) :=
        fun j ↦ (hsingle _ (hx j)) ▸ hnb_adj j
      have hnb_inj : Function.Injective (fun j : {j : Fin 4 // j ≠ i} ↦
          (⟨nb j, (threeSunGraph.mem_neighborFinset v _).mpr (hnb_adj' j)⟩ :
            threeSunGraph.neighborFinset v)) := fun j₁ j₂ heq ↦ by
        by_contra hne
        have hval : nb j₁ = nb j₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (hB.disjoint (Subtype.coe_ne_coe.mpr hne))
          (hnb_mem j₁) (hval ▸ hnb_mem j₂)
      have hcard_nb : (threeSunGraph.neighborFinset v).card ≤ 2 := by
        have hv3 := hno v hv
        fin_cases v <;> simp at hv3 <;> decide
      have hcard_dom : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by fin_cases i <;> decide
      have hle := Fintype.card_le_of_injective _ hnb_inj
      rw [hcard_dom, Fintype.card_coe] at hle; omega
    choose f hf_mem hf_lt using hex3
    have hg : Function.Injective (fun i : Fin 4 ↦ (⟨(f i).val, hf_lt i⟩ : Fin 3)) :=
      fun i₁ i₂ heq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem i₁)
          (Fin.ext (Fin.mk.inj heq) ▸ hf_mem i₂)
    exact absurd (Fintype.card_le_of_injective _ hg) (by decide)
  · exact not_isMinor_sum_of_connected
      ⟨fun i j ↦ if h : i = j then h ▸ .rfl else Adj.reachable h⟩ (by decide) (by decide)
  · refine not_isMinor_sum_of_connected ⟨fun i j ↦ ?_⟩ (by decide) (by decide)
    have hr0 : ∀ k : Fin 6, threeSunGraph.Reachable 0 k := fun k ↦ by
      fin_cases k
      exacts [.rfl, Adj.reachable (by decide), Adj.reachable (by decide), Adj.reachable (by decide),
        (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide)),
        Adj.reachable (by decide)]
    exact (hr0 i).symm.trans (hr0 j)
  · rintro ⟨B, hB⟩
    choose f hf using fun w ↦ hB.nonempty w
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hf a) (hab ▸ hf b)
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by decide⟩
    have hsingle : ∀ w x, x ∈ B w → x = f w := fun w x hx ↦ by
      obtain ⟨w', rfl⟩ := hf_bij.2 x
      by_cases hw : w' = w
      · exact congrArg f hw
      · exact (Set.disjoint_left.mp (hB.disjoint hw) (hf w') hx).elim
    let e := Equiv.ofBijective f hf_bij; let tip : Fin 3 → Fin 6 := ![3, 4, 5]
    have htip_inj : Function.Injective tip := by decide
    obtain ⟨i, j, hij, hside⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin 3 ↦ (e.symm (tip k)).isLeft) (by decide)
    have hne_symm : e.symm (tip i) ≠ e.symm (tip j) := fun h ↦ hij (htip_inj (e.symm.injective h))
    have hadj_sum : (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).Adj
        (e.symm (tip i)) (e.symm (tip j)) := by
      rcases hi : e.symm (tip i) with a | a <;> rcases hj : e.symm (tip j) with b | b
      · exact sum_adj_inl.mpr fun hab ↦ hne_symm (hi.trans (hab ▸ hj.symm))
      · simp [hi, hj] at hside
      · simp [hi, hj] at hside
      · exact sum_adj_inr.mpr fun hab ↦ hne_symm (hi.trans (hab ▸ hj.symm))
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj_sum
    rw [hsingle _ x hx, hsingle _ y hy] at hxy
    have hadj_ts : threeSunGraph.Adj (tip i) (tip j) := by
      change threeSunGraph.Adj (e (e.symm (tip i))) (e (e.symm (tip j))) at hxy
      simpa using hxy
    revert hij hadj_ts; fin_cases i <;> fin_cases j <;> decide

end ThreeSunAndObstructions

section ForbiddenMinorCharacterization

open scoped Sym2

universe u

private lemma walk_induce_support_map {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (hS : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hS).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | @cons a b _ hab r ih =>
    rw [Walk.induce, Walk.support_cons, Walk.support_cons, List.map_cons,
      ih (fun z hz ↦ hS z (List.mem_cons_of_mem a hz))]

private lemma walk_induce_edges_map {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (hS : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hS).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | @cons a b _ hab r ih =>
    simp [Walk.induce, ih (fun z hz ↦ hS z (List.mem_cons_of_mem a hz))]

private lemma walk_induce_isPath {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hS : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hS).IsPath := by
  refine Walk.IsPath.mk' ?_
  have hnd : ((p.induce S hS).support.map Subtype.val).Nodup := by
    rw [walk_induce_support_map]; exact hp.support_nodup
  exact List.Nodup.of_map Subtype.val hnd

private lemma walk_induce_isCycle {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hS : ∀ z ∈ c.support, z ∈ S) :
    (c.induce S hS).IsCycle := by
  have hed : ((c.induce S hS).edges.map (Sym2.map Subtype.val)).Nodup := by
    rw [walk_induce_edges_map]; exact hc.edges_nodup
  cases c with
  | nil => exact (hc.not_nil .nil).elim
  | cons hab r =>
    have hnn : (Walk.cons hab r).induce S hS ≠ Walk.nil := fun h ↦ by cases h
    have hsup : ((Walk.cons hab r).induce S hS).support.tail.Nodup := by
      have hmap : ((Walk.cons hab r).induce S hS).support.tail.map Subtype.val =
          (Walk.cons hab r).support.tail :=
        walk_induce_support_map S r fun z hz ↦ hS z (List.mem_cons_of_mem u hz)
      exact List.Nodup.of_map Subtype.val (hmap ▸ hc.support_nodup)
    exact ⟨⟨⟨List.Nodup.of_map _ hed⟩, hnn⟩, hsup⟩

private lemma isAcyclic_of_induce_compl_of_unique_adj {V : Type*} {G : SimpleGraph V} (x : V)
    (hacyc : (G.induce ({x}ᶜ : Set V)).IsAcyclic)
    (hdeg : ∀ y z : V, G.Adj x y → G.Adj x z → y = z) : G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  by_cases hx : x ∈ c.support
  · have hc' := hc.rotate hx
    exact hc'.snd_ne_penultimate (hdeg _ _ ((c.rotate x hx).adj_snd hc'.not_nil)
      ((c.rotate x hx).adj_penultimate hc'.not_nil).symm)
  · exact isAcyclic_iff_forall_not_isCycle.mp hacyc
      (c.induce ({x}ᶜ) fun u hu hux ↦ hx (hux ▸ hu))
      (walk_induce_isCycle hc _)

private lemma isAcyclic_induce_of_insert_compl {V : Type*} {G : SimpleGraph V} {S : Set V} {x : V}
    (hxS : x ∉ S) (hacyc : (G.induce ((insert x S)ᶜ : Set V)).IsAcyclic)
    (hdeg : ∀ y z : V, y ∉ S → z ∉ S → G.Adj x y → G.Adj x z → y = z) :
    (G.induce (Sᶜ : Set V)).IsAcyclic := by
  refine isAcyclic_of_induce_compl_of_unique_adj ⟨x, hxS⟩ ?_
    (fun y z hy hz ↦ Subtype.ext (hdeg y.1 z.1 y.2 z.2 hy hz))
  let e : G.induce ((insert x S)ᶜ : Set V) ≃g
      (G.induce (Sᶜ : Set V)).induce ({⟨x, hxS⟩}ᶜ : Set (Sᶜ : Set V)) :=
    { toFun := fun a ↦ ⟨⟨a.1, fun hS ↦ a.2 (Or.inr hS)⟩,
        fun hax ↦ a.2 (Or.inl (congrArg Subtype.val hax))⟩
      invFun := fun a ↦ ⟨a.1.1, fun h ↦ h.elim (fun h1 ↦ a.2 (Subtype.ext h1)) a.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.isAcyclic_iff.mp hacyc

private lemma walk_mem_sdiff_of_no_edges {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    {s t : V} (q : G.Walk s t) (havoid : ∀ z ∈ q.support, z ∉ U₁ ∩ U₂) (hs : s ∈ U₁ \ U₂) :
    t ∈ U₁ \ U₂ := by
  induction q with
  | nil => exact hs
  | @cons a b _ hab r ih =>
    apply ih (fun z hz ↦ havoid z (List.mem_cons_of_mem a hz))
    have hb_ni : b ∉ U₁ ∩ U₂ := havoid b (List.mem_cons_of_mem a r.start_mem_support)
    rcases hcov.symm ▸ Set.mem_univ b with hb₁ | hb₂
    · exact ⟨hb₁, fun hb₂ ↦ hb_ni ⟨hb₁, hb₂⟩⟩
    · exact False.elim (hno a hs b ⟨hb₂, fun hb₁ ↦ hb_ni ⟨hb₁, hb₂⟩⟩ hab)

private lemma isAcyclic_of_separation {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V} {v : V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    (h₁ : (G.induce U₁).IsAcyclic) (h₂ : (G.induce U₂).IsAcyclic) : G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  by_cases hc₁ : ∀ z ∈ c.support, z ∈ U₁
  · exact isAcyclic_iff_forall_not_isCycle.mp h₁
      (c.induce U₁ hc₁) (walk_induce_isCycle hc hc₁)
  · push Not at hc₁; obtain ⟨y, hy_mem, hy_not₁⟩ := hc₁
    have hy₂ : y ∈ U₂ \ U₁ := ⟨(hcov.symm ▸ Set.mem_univ y).resolve_left hy_not₁, hy_not₁⟩
    let c' := c.rotate y hy_mem
    have hc' : c'.IsCycle := hc.rotate hy_mem
    by_cases hc₂ : ∀ z ∈ c'.support, z ∈ U₂
    · exact isAcyclic_iff_forall_not_isCycle.mp h₂
        (c'.induce U₂ hc₂) (walk_induce_isCycle hc' hc₂)
    · push Not at hc₂; obtain ⟨x, hx_mem, hx_not₂⟩ := hc₂
      have hx₁ : x ∈ U₁ \ U₂ := ⟨(hcov.symm ▸ Set.mem_univ x).resolve_right hx_not₂, hx_not₂⟩
      have hxy : x ≠ y := fun h ↦ hx_not₂ (h ▸ hy₂.1)
      cases hc'_eq : c' with
      | nil => exact hc'.not_nil (hc'_eq ▸ .nil)
      | @cons _ a _ hadj p =>
        have hnd : p.support.Nodup := by
          have h := hc'.support_nodup; simpa [hc'_eq] using h
        have hx_p : x ∈ p.support := by
          rw [hc'_eq, Walk.support_cons, List.mem_cons] at hx_mem
          exact hx_mem.resolve_left hxy
        let p₁ := p.takeUntil x hx_p
        let p₂ := p.dropUntil x hx_p
        have happ : p.support = p₁.support ++ p₂.support.tail := by
          have hp_eq := (p.take_spec hx_p).symm
          exact congrArg Walk.support hp_eq |>.trans (Walk.support_append p₁ p₂)
        by_cases hv₁ : v ∈ p₁.support
        · have hv_not_tail : v ∉ p₂.support.tail := by
            rw [happ, List.nodup_append] at hnd
            exact fun h ↦ hnd.2.2 v hv₁ v h rfl
          have hy_in_1 := walk_mem_sdiff_of_no_edges hcov hno p₂
            (fun z hz hzi ↦ by
              obtain rfl : z = v := hinter hzi
              cases hp₂_sup : p₂.support with
              | nil => exact List.ne_nil_of_mem p₂.start_mem_support hp₂_sup
              | cons hd tl =>
                have hhd : hd = x := by simpa [hp₂_sup] using Walk.head_support p₂
                rw [hp₂_sup, List.mem_cons, hhd] at hz
                rcases hz with rfl | htl
                · exact hx₁.2 hzi.2
                · exact hv_not_tail (by simpa [hp₂_sup] using htl)) hx₁
          exact hy₂.2 hy_in_1.1
        · have hno' : ∀ z₁ ∈ U₂ \ U₁, ∀ z₂ ∈ U₁ \ U₂, ¬ G.Adj z₁ z₂ :=
            fun z₁ hz₁ z₂ hz₂ ha ↦ hno z₂ hz₂ z₁ hz₁ ha.symm
          have hx_in_2 := walk_mem_sdiff_of_no_edges (Set.union_comm U₁ U₂ ▸ hcov) hno'
            (Walk.cons hadj p₁)
            (fun z hz hzi ↦ by
              obtain rfl : z = v := hinter ⟨hzi.2, hzi.1⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hy₂.2 hzi.2
              · exact hv₁ hz') hy₂
          exact hx₁.2 hx_in_2.1

private lemma isMinor_sum_of_disjoint {U₁ U₂ V : Type*} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} {G : SimpleGraph V} {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (hm₁ : IsMinor H₁ (G.induce S₁)) (hm₂ : IsMinor H₂ (G.induce S₂)) :
    IsMinor (H₁ ⊕g H₂) G := by
  refine (IsMinor.sum hm₁ hm₂).trans (IsMinor.of_injective_of_adj
    (f := Sum.elim Subtype.val Subtype.val) ?_ ?_)
  · rintro (x | x) (y | y) h <;> dsimp at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (Set.disjoint_left.mp hdisj x.2 (h ▸ y.2))
    · exact False.elim (Set.disjoint_left.mp hdisj y.2 (h.symm ▸ x.2))
    · exact congrArg Sum.inr (Subtype.ext h)
  · rintro (x | x) (y | y) hadj
    · exact (sum_adj_inl (G := G.induce S₁) (H := G.induce S₂)).mp hadj
    · exact False.elim (not_adj_sum_inl_inr _ _ hadj)
    · exact False.elim (not_adj_sum_inl_inr _ _ hadj.symm)
    · exact (sum_adj_inr (G := G.induce S₁) (H := G.induce S₂)).mp hadj

private lemma isMinor_completeGraph_fin3_of_triangle {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    IsMinor (completeGraph (Fin 3)) G := by
  let f : Fin 3 → V := fun | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    exacts [rfl, (hab.ne hij).elim, (hac.ne hij).elim, (hab.ne.symm hij).elim, rfl,
      (hbc.ne hij).elim, (hac.ne.symm hij).elim, (hbc.ne.symm hij).elim, rfl]
  refine IsMinor.of_injective_of_adj hinj fun {i j} hij ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [f]
  exacts [(hij rfl).elim, hab, hac, hab.symm, (hij rfl).elim, hbc, hac.symm, hbc.symm,
    (hij rfl).elim]

private def addPairEdge {W : Type*} (H : SimpleGraph W) (a b : W) : SimpleGraph W where
  Adj x y := H.Adj x y ∨ (x ≠ y ∧ s(x, y) = s(a, b))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨hne, he⟩ ↦ Or.inr ⟨hne.symm, Sym2.eq_swap.trans he⟩⟩
  loopless := ⟨fun x h ↦ h.elim (H.loopless.irrefl x) fun ⟨hne, _⟩ ↦ hne rfl⟩

private noncomputable def addPairEdgeInduceComplIso {V : Type*} (G : SimpleGraph V) (v : V)
    (a b : ({v}ᶜ : Set V)) (hvb : G.Adj v b.1)
    (hv_nb : ∀ z : ({v}ᶜ : Set V), G.Adj v z.1 → z = a ∨ z = b) :
    addPairEdge (G.induce ({v}ᶜ : Set V)) a b ≃g G.contractEdge s(v, a.1) := by
  classical
  refine
    { toFun := fun x ↦ contractProj s(v, a.1) x.1
      invFun := Quotient.lift
        (fun x ↦ if hx : x = v then a else ⟨x, show x ∈ ({v}ᶜ : Set V) from hx⟩) ?_
      left_inv := fun x ↦ by
        rw [contractProj_def, Quotient.lift_mk]; simp [show x.1 ≠ v from x.2]
      right_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rw [Quotient.lift_mk]
        by_cases hxv : x = v <;>
          simp only [hxv, ↓reduceDIte, ← contractProj_def, contractProj_eq_iff]
        exact Or.inr Sym2.eq_swap
      map_rel_iff' := ?_ }
  · rintro x y (rfl | hpair)
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨hxv, hya⟩ | ⟨hxa, hyv⟩
      · have hyv : y ≠ v := fun h ↦ a.2 (hya.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hya.symm
      · have hxv : x ≠ v := fun h ↦ a.2 (hxa.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hxa
  · intro x y
    have hproj : contractProj s(v, a.1) x.1 = contractProj s(v, a.1) y.1 ↔ x = y := by
      rw [contractProj_eq_iff]
      refine ⟨fun h ↦ h.elim Subtype.ext fun hpair ↦ ?_, fun h ↦ Or.inl (congrArg Subtype.val h)⟩
      rcases Sym2.eq_iff.mp hpair with ⟨hxv, _⟩ | ⟨_, hyv⟩ <;>
        first | exact False.elim (x.2 hxv) | exact False.elim (y.2 hyv)
    change (G.contractEdge s(v, a.1)).Adj (contractProj s(v, a.1) x.1)
      (contractProj s(v, a.1) y.1) ↔ (addPairEdge (G.induce ({v}ᶜ : Set V)) a b).Adj x y
    rw [contractEdge_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hcne, p, q, hpq, hp, hq⟩
      have hxne : x ≠ y := fun h ↦ hcne (hproj.mpr h)
      have hcases : ∀ {z : ({v}ᶜ : Set V)} {r : V},
          contractProj s(v, a.1) r = contractProj s(v, a.1) z.1 → r = z.1 ∨ (r = v ∧ z = a) := by
        intro z r hr; rcases contractProj_eq_iff.mp hr with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨hrv, hza⟩ | ⟨_, hzv⟩ <;>
            first | exact Or.inr ⟨hrv, Subtype.ext hza⟩ | exact False.elim (z.2 hzv)
      rcases hcases hp with rfl | ⟨rfl, rfl⟩ <;> rcases hcases hq with rfl | ⟨rfl, rfl⟩
      · exact Or.inl hpq
      · exact (hv_nb x hpq.symm).elim (fun h ↦ False.elim (hxne h))
          fun hxb ↦ Or.inr ⟨hxne, by rw [hxb, Sym2.eq_swap]⟩
      · exact (hv_nb y hpq).elim (fun h ↦ False.elim (hxne h.symm))
          fun hyb ↦ Or.inr ⟨hxne, by rw [hyb]⟩
      · exact False.elim (hpq.ne rfl)
    · rintro (hxy | ⟨hxne, hpair⟩)
      · exact ⟨(hproj.not).mpr hxy.ne, x.1, y.1, hxy, rfl, rfl⟩
      · rcases Sym2.eq_iff.mp hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact ⟨(hproj.not).mpr hxne, v, b.1, hvb,
            contractProj_eq_iff.mpr (Or.inr (by rw [hxa])), by rw [hyb]⟩
        · exact ⟨(hproj.not).mpr hxne, b.1, v, hvb.symm,
            by rw [hxb], contractProj_eq_iff.mpr (Or.inr (by rw [hya]))⟩

private lemma isMinor_addPairEdge_induce_compl {V : Type*} (G : SimpleGraph V) (v : V)
    (a b : ({v}ᶜ : Set V)) (hva : G.Adj v a.1) (hvb : G.Adj v b.1)
    (hv_nb : ∀ z : ({v}ᶜ : Set V), G.Adj v z.1 → z = a ∨ z = b) :
    IsMinor (addPairEdge (G.induce ({v}ᶜ : Set V)) a b) G :=
  (addPairEdgeInduceComplIso G v a b hvb hv_nb).isMinor_congr_left.mpr hva.isMinor_contractEdge

private lemma card_compl_singleton_lt {V : Type*} [Fintype V] (u : V)
    [Fintype ({u}ᶜ : Set V)] :
    Fintype.card ({u}ᶜ : Set V) < Fintype.card V := by
  classical
  have h : ({u}ᶜ : Set V).toFinset = ({u} : Finset V)ᶜ := by ext x; simp
  rw [← Set.toFinset_card, h, Finset.card_compl, Finset.card_singleton]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

private lemma exists_pair_of_degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (hdeg : G.degree u = 2) :
    ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ ∀ z : V, G.Adj u z → z = a ∨ z = b := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
  obtain ⟨a, b, hab, hset⟩ := hdeg
  have ha : G.Adj u a := (G.mem_neighborFinset u a).mp (hset ▸ Finset.mem_insert_self a {b})
  have hb : G.Adj u b := (G.mem_neighborFinset u b).mp
    (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨a, b, hab, ha, hb, fun z hz ↦ ?_⟩
  have hmem := (G.mem_neighborFinset u z).mpr hz
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem

private lemma dcf_biconnected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcard4 : 4 ≤ Fintype.card V) (hnotAF : ¬ G.IsApexForest)
    (h2K3 : ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) G)
    (ih_minor : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsMinor H G → H.IsApexForest) :
    G.IsBiconnected := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hnotbi
  obtain ⟨U₁, U₂, v, hcov, hinter, hno, hc₁, hc₂⟩ := exists_separation_of_not_isBiconnected hnotbi
  have hsep_side : ∀ (A B : Set V), A ∪ B = Set.univ → A ∩ B ⊆ {v} →
      (∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) →
      Nat.card A < Nat.card V → ¬ (G.induce (A \ {v})).IsAcyclic → False := by
    intro A B hcovAB hinterAB hnoAB hltA hcycA
    have hK3_A : IsMinor (completeGraph (Fin 3)) (G.induce (A \ {v})) :=
      of_not_not (isAcyclic_iff_not_isMinor_completeGraph_fin3.not.mp hcycA)
    have hB_acyc : (G.induce B).IsAcyclic := by
      by_contra hcycB
      have hK3_B : IsMinor (completeGraph (Fin 3)) (G.induce B) :=
        of_not_not (isAcyclic_iff_not_isMinor_completeGraph_fin3.not.mp hcycB)
      have hdisj : Disjoint (A \ {v}) B :=
        Set.disjoint_left.mpr fun x ⟨hxA, hxv⟩ hxB ↦ hxv (hinterAB ⟨hxA, hxB⟩)
      exact h2K3 (isMinor_sum_of_disjoint hdisj hK3_A hK3_B)
    have hneA : Nonempty A := by
      by_contra hem; rw [not_nonempty_iff] at hem
      have hsub : A \ {v} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ hem.false ⟨z, hz.1⟩
      exact hcycA (by rw [hsub]; exact IsAcyclic.of_subsingleton)
    have hAF_A : (G.induce A).IsApexForest := by
      let _ : Fintype A := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hltA
      exact ih_minor (G.induce A) hltA (isMinor_induce G A)
    obtain ⟨w, hw_acyc⟩ := isApexForest_iff_exists.mp hAF_A
    let S₁ : Set ({w.1}ᶜ : Set V) := Subtype.val ⁻¹' A
    let S₂ : Set ({w.1}ᶜ : Set V) := Subtype.val ⁻¹' B
    have hS₁_acyc : ((G.induce ({w.1}ᶜ)).induce S₁).IsAcyclic := by
      let e : (G.induce ({w.1}ᶜ)).induce S₁ ≃g (G.induce A).induce ({w}ᶜ) :=
        { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
          invFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, x.1.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact e.isAcyclic_iff.mpr hw_acyc
    have hS₂_acyc : ((G.induce ({w.1}ᶜ)).induce S₂).IsAcyclic := by
      let f : (G.induce ({w.1}ᶜ)).induce S₂ ↪g G.induce B :=
        ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩,
          Iff.rfl⟩
      exact hB_acyc.comap f.toHom f.injective
    have hw_compl_acyc : (G.induce ({w.1}ᶜ)).IsAcyclic := by
      have hcov_S : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ by
        change z.1 ∈ A ∪ B; rw [hcovAB]; trivial
      by_cases hvw : v = w.1
      · have hinter0 : S₁ ∩ S₂ = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzA, hzB⟩ ↦
          z.2 ((Set.mem_singleton_iff.mp (hinterAB ⟨hzA, hzB⟩)).trans hvw)
        obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w.1
        exact isAcyclic_of_separation (v := ⟨z, hz⟩) hcov_S
          (by rw [hinter0]; exact Set.empty_subset _)
          (fun x hx y hy hadj ↦ hnoAB x.1 hx y.1 hy hadj) hS₁_acyc hS₂_acyc
      · exact isAcyclic_of_separation (v := ⟨v, hvw⟩) hcov_S
          (fun z ⟨hzA, hzB⟩ ↦ Subtype.ext (hinterAB ⟨hzA, hzB⟩))
          (fun x hx y hy hadj ↦ hnoAB x.1 hx y.1 hy hadj) hS₁_acyc hS₂_acyc
    exact hnotAF (IsApexForest.of_induce_compl_singleton w.1 hw_compl_acyc)
  by_cases h1 : (G.induce (U₁ \ {v})).IsAcyclic
  · by_cases h2 : (G.induce (U₂ \ {v})).IsAcyclic
    · let S₁ : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' U₁
      let S₂ : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' U₂
      obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      have e1 : (G.induce ({v}ᶜ)).induce S₁ ≃g G.induce (U₁ \ {v}) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      have e2 : (G.induce ({v}ᶜ)).induce S₂ ≃g G.induce (U₂ \ {v}) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      have hinter0 : S₁ ∩ S₂ = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦
        z.2 (hinter ⟨hz1, hz2⟩)
      have hv_acyc := isAcyclic_of_separation (v := ⟨z, hz⟩)
        (Set.eq_univ_of_forall fun z ↦ by change z.1 ∈ U₁ ∪ U₂; rw [hcov]; trivial)
        (by rw [hinter0]; exact Set.empty_subset _)
        (fun x hx y hy hadj ↦ hno x.1 hx y.1 hy hadj)
        (e1.isAcyclic_iff.mpr h1) (e2.isAcyclic_iff.mpr h2)
      exact hnotAF (IsApexForest.of_induce_compl_singleton v hv_acyc)
    · exact hsep_side U₂ U₁ (Set.union_comm U₁ U₂ ▸ hcov) (Set.inter_comm U₁ U₂ ▸ hinter)
        (fun x hx y hy hadj ↦ hno y hy x hx hadj.symm) hc₂ h2
  · exact hsep_side U₁ U₂ hcov hinter hno hc₁ h1

private lemma dcf_deg2_triangle {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hnotAF : ¬ G.IsApexForest)
    (ih_minor : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsMinor H G → H.IsApexForest)
    {u a b : V} (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b)
    (hnb : ∀ z : V, G.Adj u z → z = a ∨ z = b) : G.Adj a b := by
  classical
  by_contra hnab
  let a' : ({u}ᶜ : Set V) := ⟨a, hua.ne.symm⟩
  let b' : ({u}ᶜ : Set V) := ⟨b, hub.ne.symm⟩
  let G' := addPairEdge (G.induce ({u}ᶜ : Set V)) a' b'
  have hmin' : IsMinor G' G := isMinor_addPairEdge_induce_compl G u a' b' hua hub
    fun z hz ↦ (hnb z.1 hz).imp Subtype.ext Subtype.ext
  have hAF' := ih_minor G' (card_compl_singleton_lt u) hmin'
  have _ : Nonempty ({u}ᶜ : Set V) := ⟨a'⟩
  obtain ⟨w, hw_acyc⟩ := isApexForest_iff_exists.mp hAF'
  have hwu : u ≠ w.1 := fun h ↦ w.2 h.symm
  have hsub_acyc : (G.induce ((insert u {w.1})ᶜ : Set V)).IsAcyclic := by
    let f : G.induce ((insert u {w.1})ᶜ : Set V) →g G'.induce ({w}ᶜ) :=
      ⟨fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Or.inl h)⟩,
          fun h ↦ x.2 (Or.inr (congrArg Subtype.val h))⟩,
        fun h ↦ Or.inl h⟩
    exact hw_acyc.comap f fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h))
  by_cases hwa : w.1 = a
  · subst hwa
    refine hnotAF (IsApexForest.of_induce_compl_singleton w.1
      (isAcyclic_induce_of_insert_compl (by simpa using hwu) hsub_acyc ?_))
    intro y z hy hz huy huz
    rcases hnb y huy with rfl | rfl; · exact (hy rfl).elim
    rcases hnb z huz with rfl | rfl; exacts [(hz rfl).elim, rfl]
  · by_cases hwb : w.1 = b
    · subst hwb
      refine hnotAF (IsApexForest.of_induce_compl_singleton w.1
        (isAcyclic_induce_of_insert_compl (by simpa using hwu) hsub_acyc ?_))
      intro y z hy hz huy huz
      rcases hnb y huy with rfl | rfl
      · rcases hnb z huz with rfl | rfl; exacts [rfl, (hz rfl).elim]
      · exact (hy rfl).elim
    · refine hnotAF (IsApexForest.of_induce_compl_singleton w.1 ?_)
      rw [isAcyclic_iff_forall_not_isCycle]
      intro v c hc
      let u_w : ({w.1}ᶜ : Set V) := ⟨u, hwu⟩
      by_cases hu_mem : u_w ∈ c.support
      · let cu := c.rotate u_w hu_mem
        have hcu : cu.IsCycle := hc.rotate hu_mem
        cases hcu_eq : cu with
        | nil => exact hcu.not_nil (hcu_eq ▸ .nil)
        | @cons _ x₁ _ hadj₁ p =>
          have hnd : p.support.Nodup := by
            have h := hcu.support_nodup; simpa [hcu_eq] using h
          cases hprev : p.reverse with
          | nil =>
            have : p = .nil := by simpa using congrArg Walk.reverse hprev
            subst this; exact hadj₁.ne rfl
          | @cons _ x₂ _ hadj₂ q_rev =>
            obtain ⟨q, hq_rev⟩ : ∃ q, q_rev.reverse = q := ⟨q_rev.reverse, rfl⟩
            have hp_eq : p = q.append (Walk.cons hadj₂.symm .nil) := by
              rw [← hq_rev]; simpa using congrArg Walk.reverse hprev
            have hsup_p : p.support = q.support ++ [u_w] := by
              rw [hp_eq, Walk.support_append]; rfl
            have hu_not_q : u_w ∉ q.support := by
              rw [hsup_p, List.nodup_append] at hnd
              exact fun h ↦ hnd.2.2 u_w h u_w (List.mem_singleton_self _) rfl
            have hq_nd : q.support.Nodup := by
              rw [hsup_p, List.nodup_append] at hnd; exact hnd.1
            have hq_path : q.IsPath := Walk.IsPath.mk' hq_nd
            have hx₁₂_ne : x₁ ≠ x₂ := by
              intro heq; subst heq
              cases q with
              | nil =>
                have hlen : cu.length = 2 := by
                  rw [hcu_eq, hp_eq]; rfl
                have h3 := hcu.three_le_length; omega
              | cons ha r =>
                simp only [Walk.support_cons, List.nodup_cons] at hq_nd
                exact hq_nd.1 r.end_mem_support
            have hpair : s(x₁.1, x₂.1) = s(a, b) := by
              rcases hnb x₁.1 hadj₁ with h1 | h1 <;> rcases hnb x₂.1 hadj₂ with h2 | h2
              · exact False.elim (hx₁₂_ne (Subtype.ext (h1.trans h2.symm)))
              · rw [h1, h2]
              · rw [h1, h2, Sym2.eq_swap]
              · exact False.elim (hx₁₂_ne (Subtype.ext (h1.trans h2.symm)))
            let fQ : (G.induce ({w.1}ᶜ)).induce ({u_w}ᶜ) →g G'.induce ({w}ᶜ) :=
              ⟨fun z ↦ ⟨⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩,
                  fun h ↦ z.1.2 (congrArg Subtype.val h)⟩,
                fun h ↦ Or.inl h⟩
            cases q with
            | nil => exact hx₁₂_ne rfl
            | @cons _ z _ hx₁z r =>
              let q₀ := (Walk.cons hx₁z r).induce ({u_w}ᶜ) fun t ht htu ↦ hu_not_q (htu ▸ ht)
              let q' := q₀.map fQ
              have hq'_path : q'.IsPath := by
                refine Walk.IsPath.mk' ?_
                rw [Walk.support_map]
                exact (walk_induce_isPath hq_path _).support_nodup.map
                  fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h)))
              have hadj_G' : (G'.induce ({w}ᶜ)).Adj
                  (fQ ⟨x₁, fun h ↦ hu_not_q (h ▸ (Walk.cons hx₁z r).start_mem_support)⟩)
                  (fQ ⟨x₂, fun h ↦ hu_not_q (h ▸ (Walk.cons hx₁z r).end_mem_support)⟩) := by
                refine Or.inr ⟨fun h ↦ hx₁₂_ne (Subtype.ext (Subtype.mk.inj h)), ?_⟩
                rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
              have hsnd_eq := hw_acyc.eq_snd_of_adj_start hq'_path hadj_G' q'.end_mem_support
              have hval : x₂.1 = z.1 := by
                cases r <;> exact congrArg (fun t ↦ t.1.1) hsnd_eq
              have hadj_x : G.Adj x₁.1 x₂.1 := hval ▸ hx₁z
              rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnab hadj_x
              · exact hnab hadj_x.symm
      · let e0 : (G.induce ({w.1}ᶜ)).induce ({u_w}ᶜ) ≃g G.induce ((insert u {w.1})ᶜ) :=
          { toFun := fun z ↦ ⟨z.1.1, fun h ↦ h.elim (fun h1 ↦ z.2 (Subtype.ext h1)) z.1.2⟩
            invFun := fun z ↦ ⟨⟨z.1, fun h ↦ z.2 (Or.inr h)⟩,
              fun h ↦ z.2 (Or.inl (congrArg Subtype.val h))⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact isAcyclic_iff_forall_not_isCycle.mp (e0.isAcyclic_iff.mpr hsub_acyc)
          (c.induce ({u_w}ᶜ) fun z hz hzu ↦ hu_mem (hzu ▸ hz))
          (walk_induce_isCycle hc _)

private lemma dcf_deg2_nb_ge3_and_pair_inj {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard4 : 4 ≤ Fintype.card V) (hnotAF : ¬ G.IsApexForest)
    (hbi : G.IsBiconnected) (hmin_deg : ∀ v : V, 2 ≤ G.degree v)
    (ih_minor : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsMinor H G → H.IsApexForest) :
    (∀ {u a b : V}, a ≠ b → G.Adj u a → G.Adj u b →
      (∀ z : V, G.Adj u z → z = a ∨ z = b) → 3 ≤ G.degree a) ∧
    (∀ {u₁ u₂ a b : V}, a ≠ b →
      G.Adj u₁ a → G.Adj u₁ b → (∀ z : V, G.Adj u₁ z → z = a ∨ z = b) →
      G.Adj u₂ a → G.Adj u₂ b → (∀ z : V, G.Adj u₂ z → z = a ∨ z = b) → u₁ = u₂) := by
  classical
  refine ⟨?_, ?_⟩
  · intro u a b hab hua hub hnb
    have hab_adj : G.Adj a b := dcf_deg2_triangle hnotAF ih_minor hab hua hub hnb
    by_contra! hlt3
    have hda : G.degree a = 2 := le_antisymm (by omega) (hmin_deg a)
    have hnb_a_ub : ∀ z : V, G.Adj a z → z = u ∨ z = b := by
      have hub_ne : u ≠ b := hub.ne
      intro z haz
      have hsub : ({u, b} : Finset V) ⊆ G.neighborFinset a := by
        intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with htu | htb
        · exact htu ▸ (G.mem_neighborFinset a u).mpr hua.symm
        · exact htb ▸ (G.mem_neighborFinset a b).mpr hab_adj
      have heq_s : ({u, b} : Finset V) = G.neighborFinset a :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [card_neighborFinset_eq_degree, hda, Finset.card_pair hub_ne])
      have hz_mem := (G.mem_neighborFinset a z).mpr haz
      rwa [← heq_s, Finset.mem_insert, Finset.mem_singleton] at hz_mem
    have hcut_b : G.IsCutVertex b := by
      rw [hbi.connected.isCutVertex_iff_not_preconnected]
      intro hpre
      have hlt_c : ({u, a, b} : Finset V).card < (Finset.univ : Finset V).card := by
        have hle3 : ({u, a, b} : Finset V).card ≤ 3 :=
          (Finset.card_insert_le u {a, b}).trans (by rw [Finset.card_pair hab])
        rw [Finset.card_univ]; omega
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_c
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      obtain ⟨p⟩ := hpre ⟨u, hub.ne⟩ ⟨z, hz.2.2⟩
      have hstay : ∀ {s t : ({b}ᶜ : Set V)},
          (G.induce ({b}ᶜ)).Walk s t → (s.1 = u ∨ s.1 = a) → (t.1 = u ∨ t.1 = a) := by
        intro s t q hs
        induction q with
        | nil => exact hs
        | @cons x y _ hxy _ ihq =>
          apply ihq
          rcases hs with hx | hx
          · rcases hnb y.1 (hx ▸ hxy) with hya | hyb
            · exact .inr hya
            · exact False.elim (y.2 hyb)
          · rcases hnb_a_ub y.1 (hx ▸ hxy) with hyu | hyb
            · exact .inl hyu
            · exact False.elim (y.2 hyb)
      rcases hstay p (.inl rfl) with hzu | hza
      · exact hz.1 hzu
      · exact hz.2.1 hza
    exact hbi.not_isCutVertex b hcut_b
  · intro u₁ u₂ a b hab hu₁a hu₁b hnb₁ hu₂a hu₂b hnb₂
    by_contra hne12
    have hab_adj : G.Adj a b := dcf_deg2_triangle hnotAF ih_minor hab hu₁a hu₁b hnb₁
    have hAF2 := ih_minor (G.induce ({u₂}ᶜ)) (card_compl_singleton_lt u₂) (isMinor_induce G _)
    have _ : Nonempty ({u₂}ᶜ : Set V) := ⟨⟨u₁, hne12⟩⟩
    obtain ⟨w, hw_acyc⟩ := isApexForest_iff_exists.mp hAF2
    have hwu₂ : u₂ ≠ w.1 := fun h ↦ w.2 h.symm
    have hpair_acyc : (G.induce ((insert u₂ {w.1})ᶜ : Set V)).IsAcyclic := by
      let e : G.induce ((insert u₂ {w.1})ᶜ : Set V) ≃g
          (G.induce ({u₂}ᶜ : Set V)).induce ({w}ᶜ) :=
        { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Or.inl h)⟩,
            fun h ↦ x.2 (Or.inr (congrArg Subtype.val h))⟩
          invFun := fun x ↦ ⟨x.1.1, fun h ↦ h.elim x.1.2 (fun h2 ↦ x.2 (Subtype.ext h2))⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact e.isAcyclic_iff.mpr hw_acyc
    by_cases hwa : w.1 = a
    · subst hwa
      have hac := isAcyclic_induce_of_insert_compl (by simpa using hwu₂) hpair_acyc
        fun y z hy hz hy2 hz2 ↦ by
          rcases hnb₂ y hy2 with rfl | rfl; · exact (hy rfl).elim
          rcases hnb₂ z hz2 with rfl | rfl; exacts [(hz rfl).elim, rfl]
      exact hnotAF (IsApexForest.of_induce_compl_singleton w.1 hac)
    · by_cases hwb : w.1 = b
      · subst hwb
        have hac := isAcyclic_induce_of_insert_compl (by simpa using hwu₂) hpair_acyc
          fun y z hy hz hy2 hz2 ↦ by
            rcases hnb₂ y hy2 with rfl | rfl
            · rcases hnb₂ z hz2 with rfl | rfl; exacts [rfl, (hz rfl).elim]
            · exact (hy rfl).elim
        exact hnotAF (IsApexForest.of_induce_compl_singleton w.1 hac)
      · by_cases hwu₁ : w.1 = u₁
        · subst hwu₁
          have h3_acyc : (G.induce ((insert u₂ (insert w.1 {a}))ᶜ : Set V)).IsAcyclic := by
            let f : G.induce ((insert u₂ (insert w.1 {a}))ᶜ : Set V) →g
                G.induce ((insert u₂ {w.1})ᶜ : Set V) :=
              ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (h.imp id Or.inl)⟩, id⟩
            exact hpair_acyc.comap f fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          have h2_acyc : (G.induce ((insert w.1 {a})ᶜ : Set V)).IsAcyclic :=
            isAcyclic_induce_of_insert_compl
              (fun h ↦ h.elim hwu₂ hu₂a.ne) h3_acyc
              fun y z hy hz hy2 hz2 ↦ by
                rcases hnb₂ y hy2 with rfl | rfl; · exact (hy (.inr rfl)).elim
                rcases hnb₂ z hz2 with rfl | rfl; exacts [(hz (.inr rfl)).elim, rfl]
          have h1_acyc : (G.induce ({a}ᶜ : Set V)).IsAcyclic :=
            isAcyclic_induce_of_insert_compl (by simp [hu₁a.ne]) h2_acyc
              fun y z hy hz hy1 hz1 ↦ by
                rcases hnb₁ y hy1 with rfl | rfl; · exact (hy rfl).elim
                rcases hnb₁ z hz1 with rfl | rfl; exacts [(hz rfl).elim, rfl]
          exact hnotAF (IsApexForest.of_induce_compl_singleton a h1_acyc)
        · have htri : IsMinor (completeGraph (Fin 3))
              (G.induce ((insert u₂ {w.1})ᶜ : Set V)) :=
            isMinor_completeGraph_fin3_of_triangle
              (a := ⟨u₁, fun h ↦ h.elim hne12 (Ne.symm hwu₁)⟩)
              (b := ⟨a, fun h ↦ h.elim hu₂a.ne.symm (Ne.symm hwa)⟩)
              (c := ⟨b, fun h ↦ h.elim hu₂b.ne.symm (Ne.symm hwb)⟩)
              hu₁a hab_adj hu₁b
          exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hpair_acyc htri

private lemma dcf_no_threeSun {V : Type u} {G : SimpleGraph V}
    (hS3 : ¬ IsMinor threeSunGraph G) {D₂ : Set V}
    {u₁ u₂ u₃ : D₂} {x y z : V} (hxD : x ∉ D₂) (hyD : y ∉ D₂) (hzD : z ∉ D₂)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hu12 : u₁.1 ≠ u₂.1) (hu13 : u₁.1 ≠ u₃.1) (hu23 : u₂.1 ≠ u₃.1)
    (hxy_adj : G.Adj x y) (hyz_adj : G.Adj y z) (hxz_adj : G.Adj x z)
    (hu₁x : G.Adj u₁.1 x) (hu₁y : G.Adj u₁.1 y)
    (hu₂y : G.Adj u₂.1 y) (hu₂z : G.Adj u₂.1 z)
    (hu₃x : G.Adj u₃.1 x) (hu₃z : G.Adj u₃.1 z) : False := by
  let f : Fin 6 → V := fun
    | 0 => x | 1 => y | 2 => z | 3 => u₁.1 | 4 => u₂.1 | 5 => u₃.1
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first
      | rfl
      | exact (hxy hij).elim | exact (hxy hij.symm).elim
      | exact (hyz hij).elim | exact (hyz hij.symm).elim
      | exact (hxz hij).elim | exact (hxz hij.symm).elim
      | exact (hu12 hij).elim | exact (hu12 hij.symm).elim
      | exact (hu13 hij).elim | exact (hu13 hij.symm).elim
      | exact (hu23 hij).elim | exact (hu23 hij.symm).elim
      | exact (hxD (hij ▸ u₁.2)).elim | exact (hxD (hij ▸ u₂.2)).elim
      | exact (hxD (hij ▸ u₃.2)).elim
      | exact (hyD (hij ▸ u₁.2)).elim | exact (hyD (hij ▸ u₂.2)).elim
      | exact (hyD (hij ▸ u₃.2)).elim
      | exact (hzD (hij ▸ u₁.2)).elim | exact (hzD (hij ▸ u₂.2)).elim
      | exact (hzD (hij ▸ u₃.2)).elim
  refine hS3 (IsMinor.of_injective_of_adj hinj fun {i j} hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> dsimp [f]
  all_goals first
    | exact (threeSunGraph.loopless.irrefl _ hij).elim
    | exact hxy_adj | exact hxy_adj.symm | exact hyz_adj | exact hyz_adj.symm
    | exact hxz_adj | exact hxz_adj.symm
    | exact hu₁x | exact hu₁x.symm | exact hu₁y | exact hu₁y.symm
    | exact hu₂y | exact hu₂y.symm | exact hu₂z | exact hu₂z.symm
    | exact hu₃x | exact hu₃x.symm | exact hu₃z | exact hu₃z.symm
    | exact absurd hij (by decide)

private lemma dcf_exists_hub {V : Type u} {G : SimpleGraph V}
    (hS3 : ¬ IsMinor threeSunGraph G) {D₂ : Set V} (u₀ : D₂) (nbA nbB : D₂ → V)
    (hnb_spec : ∀ u : D₂, nbA u ≠ nbB u ∧ G.Adj u.1 (nbA u) ∧ G.Adj u.1 (nbB u) ∧
      (∀ z : V, G.Adj u.1 z → z = nbA u ∨ z = nbB u) ∧ G.Adj (nbA u) (nbB u) ∧
      nbA u ∉ D₂ ∧ nbB u ∉ D₂)
    (hpair_meet : ∀ u₁ u₂ : D₂,
      nbA u₁ = nbA u₂ ∨ nbA u₁ = nbB u₂ ∨ nbB u₁ = nbA u₂ ∨ nbB u₁ = nbB u₂) :
    ∃ v_star : V, v_star ∉ D₂ ∧ ∀ u : D₂, v_star = nbA u ∨ v_star = nbB u := by
  classical
  let x := nbA u₀; let y := nbB u₀
  have hxy : x ≠ y := (hnb_spec u₀).1
  have hxD : x ∉ D₂ := (hnb_spec u₀).2.2.2.2.2.1
  have hyD : y ∉ D₂ := (hnb_spec u₀).2.2.2.2.2.2
  by_cases hall_x : ∀ u : D₂, x = nbA u ∨ x = nbB u
  · exact ⟨x, hxD, hall_x⟩
  · push Not at hall_x; obtain ⟨u₁, hu₁x⟩ := hall_x
    have hy_in_u₁ : y = nbA u₁ ∨ y = nbB u₁ := by
      rcases hpair_meet u₀ u₁ with h | h | h | h
      exacts [(hu₁x.1 h).elim, (hu₁x.2 h).elim, .inl h, .inr h]
    let z := if y = nbA u₁ then nbB u₁ else nbA u₁
    have hp₁ : s(nbA u₁, nbB u₁) = s(y, z) := by
      rcases hy_in_u₁ with hyA | hyB
      · simp only [z, hyA, ↓reduceIte]
      · have hneA : y ≠ nbA u₁ := fun h ↦ (hnb_spec u₁).1 (h.symm.trans hyB)
        simp only [z, hneA, ↓reduceIte]
        rw [← hyB, Sym2.eq_swap]
    have hyz : y ≠ z := by
      rcases hy_in_u₁ with hyA | hyB
      · simp only [z, hyA, ↓reduceIte]; exact hyA ▸ (hnb_spec u₁).1
      · have hneA : y ≠ nbA u₁ := fun h ↦ (hnb_spec u₁).1 (h.symm.trans hyB)
        simp only [z, hneA, ↓reduceIte]; exact hyB ▸ (hnb_spec u₁).1.symm
    have hzD : z ∉ D₂ := by
      by_cases hyA : y = nbA u₁ <;> simp only [z, hyA, ↓reduceIte]
      exacts [(hnb_spec u₁).2.2.2.2.2.2, (hnb_spec u₁).2.2.2.2.2.1]
    have hxz : x ≠ z := by
      intro hxz_eq
      have hmem : z ∈ s(nbA u₁, nbB u₁) := by rw [hp₁]; exact Sym2.mem_mk_right y z
      rcases Sym2.mem_iff.mp hmem with hA | hB
      exacts [hu₁x.1 (hxz_eq.trans hA), hu₁x.2 (hxz_eq.trans hB)]
    by_cases hall_y : ∀ u : D₂, y = nbA u ∨ y = nbB u
    · exact ⟨y, hyD, hall_y⟩
    · push Not at hall_y; obtain ⟨u₂, hu₂y⟩ := hall_y
      have hx_in_u₂ : x = nbA u₂ ∨ x = nbB u₂ := by
        rcases hpair_meet u₀ u₂ with h | h | h | h
        exacts [.inl h, .inr h, (hu₂y.1 h).elim, (hu₂y.2 h).elim]
      have hz_in_u₂ : z = nbA u₂ ∨ z = nbB u₂ := by
        have hmem1 : nbA u₁ = y ∨ nbA u₁ = z :=
          Sym2.mem_iff.mp (hp₁ ▸ Sym2.mem_mk_left _ _)
        have hmem2 : nbB u₁ = y ∨ nbB u₁ = z :=
          Sym2.mem_iff.mp (hp₁ ▸ Sym2.mem_mk_right _ _)
        rcases hpair_meet u₁ u₂ with h | h | h | h
        · rcases hmem1 with hy1 | hz1
          exacts [(hu₂y.1 (hy1.symm.trans h)).elim, .inl (hz1.symm.trans h)]
        · rcases hmem1 with hy1 | hz1
          exacts [(hu₂y.2 (hy1.symm.trans h)).elim, .inr (hz1.symm.trans h)]
        · rcases hmem2 with hy1 | hz1
          exacts [(hu₂y.1 (hy1.symm.trans h)).elim, .inl (hz1.symm.trans h)]
        · rcases hmem2 with hy1 | hz1
          exacts [(hu₂y.2 (hy1.symm.trans h)).elim, .inr (hz1.symm.trans h)]
      have hp₂ : s(nbA u₂, nbB u₂) = s(x, z) := by
        rcases hx_in_u₂ with hxA | hxB <;> rcases hz_in_u₂ with hzA | hzB
        · exact (hxz (hxA.trans hzA.symm)).elim
        · rw [← hxA, ← hzB]
        · rw [← hzA, ← hxB, Sym2.eq_swap]
        · exact (hxz (hxB.trans hzB.symm)).elim
      have hadj_pair : ∀ (u : D₂) {p q : V}, s(nbA u, nbB u) = s(p, q) →
          G.Adj u.1 p ∧ G.Adj u.1 q ∧ G.Adj p q := fun u p q hpq ↦ by
        rcases hnb_spec u with ⟨_, ha, hb, _, hadj, _, _⟩
        rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨h1 ▸ ha, h2 ▸ hb, h1 ▸ h2 ▸ hadj⟩,
          ⟨h2 ▸ hb, h1 ▸ ha, (h1 ▸ h2 ▸ hadj).symm⟩]
      rcases hadj_pair u₀ rfl with ⟨hu₀x, hu₀y, hxy_adj⟩
      rcases hadj_pair u₁ hp₁ with ⟨hu₁y, hu₁z, hyz_adj⟩
      rcases hadj_pair u₂ hp₂ with ⟨hu₂x, hu₂z, hxz_adj⟩
      have hu01 : u₀.1 ≠ u₁.1 := fun h ↦ by
        have hp : s(x, y) = s(y, z) := (congrArg (fun t : D₂ ↦ s(nbA t, nbB t))
          (Subtype.ext h)).trans hp₁
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
        exacts [hxz (h1.trans h2), hxz h1]
      have hu02 : u₀.1 ≠ u₂.1 := fun h ↦ by
        have hp : s(x, y) = s(x, z) := (congrArg (fun t : D₂ ↦ s(nbA t, nbB t))
          (Subtype.ext h)).trans hp₂
        rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
        exacts [hyz h2, hxy h2.symm]
      have hu12 : u₁.1 ≠ u₂.1 := fun h ↦ by
        have hp : s(y, z) = s(x, z) := hp₁.symm.trans ((congrArg
          (fun t : D₂ ↦ s(nbA t, nbB t)) (Subtype.ext h)).trans hp₂)
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        exacts [hxy h1.symm, hyz h1]
      exact False.elim (dcf_no_threeSun hS3 hxD hyD hzD hxy hyz hxz hu01 hu02 hu12
        hxy_adj hyz_adj hxz_adj hu₀x hu₀y hu₁y hu₁z hu₂x hu₂z)

private lemma isApexForest_of_not_isMinor_forbidden_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ¬ IsMinor (completeGraph (Fin 4)) G →
      ¬ IsMinor threeSunGraph G →
      ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) G →
      G.IsApexForest := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hK4 hS3 h2K3
    classical
    by_contra hnotAF
    have hcard4 : 4 ≤ Fintype.card V := by
      by_contra! hlt
      exact hnotAF (isApexForest_of_card_le_three G (by omega))
    have ih_minor : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        Fintype.card W < Fintype.card V → IsMinor H G → H.IsApexForest :=
      fun H hlt hmin ↦ ih (Fintype.card _) (hcard ▸ hlt) H rfl
        (fun h ↦ hK4 (h.trans hmin)) (fun h ↦ hS3 (h.trans hmin)) (fun h ↦ h2K3 (h.trans hmin))
    have hmin_deg : ∀ u : V, 2 ≤ G.degree u := by
      intro u; by_contra! hlt2
      have hAF' := ih_minor (G.induce ({u}ᶜ)) (card_compl_singleton_lt u) (isMinor_induce G _)
      have hne' : Nonempty ({u}ᶜ : Set V) := by
        obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
        exact ⟨⟨x, hx⟩⟩
      obtain ⟨w, hw⟩ := isApexForest_iff_exists.mp hAF'
      have hwu : u ≠ w.1 := fun h ↦ w.2 h.symm
      have hpair_acyc : (G.induce ((insert u {w.1})ᶜ : Set V)).IsAcyclic := by
        let e : G.induce ((insert u {w.1})ᶜ : Set V) ≃g
            (G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ) :=
          { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Or.inl h)⟩,
              fun h ↦ x.2 (Or.inr (congrArg Subtype.val h))⟩
            invFun := fun x ↦ ⟨x.1.1, fun h ↦ h.elim x.1.2 (fun h2 ↦ x.2 (Subtype.ext h2))⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact e.isAcyclic_iff.mpr hw
      have hdeg_le : (G.neighborFinset u).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree]; omega
      have hw_acyc : (G.induce ({w.1}ᶜ : Set V)).IsAcyclic :=
        isAcyclic_induce_of_insert_compl (by simpa using hwu) hpair_acyc
          fun y z _ _ hy hz ↦ Finset.card_le_one.mp hdeg_le y
            ((G.mem_neighborFinset u y).mpr hy) z ((G.mem_neighborFinset u z).mpr hz)
      exact hnotAF (IsApexForest.of_induce_compl_singleton w.1 hw_acyc)
    have hbi : G.IsBiconnected := dcf_biconnected hcard4 hnotAF h2K3 ih_minor
    obtain ⟨hdeg2_nb_ge3, hdeg2_pair_inj⟩ :=
      dcf_deg2_nb_ge3_and_pair_inj hcard4 hnotAF hbi hmin_deg ih_minor
    let D₂ : Set V := {u : V | G.degree u = 2}
    have hG_K4 : G.IsK4MinorFree := hK4
    obtain ⟨u₀_raw, _, _, hdu₀_le, _⟩ :=
      hG_K4.exists_two_degree_le_two (by omega : 2 ≤ Fintype.card V)
    have hu₀_mem : u₀_raw ∈ D₂ := le_antisymm hdu₀_le (hmin_deg u₀_raw)
    let nbA : ∀ u : D₂, V := fun u ↦ (exists_pair_of_degree_eq_two u.2).choose
    let nbB : ∀ u : D₂, V := fun u ↦ (exists_pair_of_degree_eq_two u.2).choose_spec.choose
    have hnb_spec : ∀ u : D₂, nbA u ≠ nbB u ∧ G.Adj u.1 (nbA u) ∧ G.Adj u.1 (nbB u) ∧
        (∀ z : V, G.Adj u.1 z → z = nbA u ∨ z = nbB u) ∧ G.Adj (nbA u) (nbB u) ∧
        nbA u ∉ D₂ ∧ nbB u ∉ D₂ := fun u ↦ by
      have hs : nbA u ≠ nbB u ∧ G.Adj u.1 (nbA u) ∧ G.Adj u.1 (nbB u) ∧
          ∀ z : V, G.Adj u.1 z → z = nbA u ∨ z = nbB u :=
        (exists_pair_of_degree_eq_two u.2).choose_spec.choose_spec
      rcases hs with ⟨hne, ha, hb, hall⟩
      have hadj := dcf_deg2_triangle hnotAF ih_minor hne ha hb hall
      have ha3 := hdeg2_nb_ge3 hne ha hb hall
      have hb3 := hdeg2_nb_ge3 hne.symm hb ha fun z hz ↦ (hall z hz).symm
      exact ⟨hne, ha, hb, hall, hadj, fun h ↦ by change G.degree (nbA u) = 2 at h; omega,
        fun h ↦ by change G.degree (nbB u) = 2 at h; omega⟩
    have hpair_meet : ∀ u₁ u₂ : D₂,
        nbA u₁ = nbA u₂ ∨ nbA u₁ = nbB u₂ ∨ nbB u₁ = nbA u₂ ∨ nbB u₁ = nbB u₂ := by
      intro u₁ u₂
      by_contra hdisj; push Not at hdisj
      rcases hnb_spec u₁ with ⟨_, ha₁, hb₁, _, hadj₁, ha₁D, hb₁D⟩
      rcases hnb_spec u₂ with ⟨_, ha₂, hb₂, _, hadj₂, ha₂D, hb₂D⟩
      have hu₁₂ : u₁.1 ≠ u₂.1 := fun h ↦ hdisj.1 (congrArg nbA (Subtype.ext h))
      let S₁ : Set V := {u₁.1, nbA u₁, nbB u₁}
      let S₂ : Set V := {u₂.1, nbA u₂, nbB u₂}
      have hS_disj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]
        rintro z (hz₁ | hz₁ | hz₁) (hz₂ | hz₂ | hz₂)
        · exact hu₁₂ (hz₁.symm.trans hz₂)
        · exact ha₂D ((hz₁.symm.trans hz₂) ▸ u₁.2)
        · exact hb₂D ((hz₁.symm.trans hz₂) ▸ u₁.2)
        · exact ha₁D ((hz₂.symm.trans hz₁) ▸ u₂.2)
        · exact hdisj.1 (hz₁.symm.trans hz₂)
        · exact hdisj.2.1 (hz₁.symm.trans hz₂)
        · exact hb₁D ((hz₂.symm.trans hz₁) ▸ u₂.2)
        · exact hdisj.2.2.1 (hz₁.symm.trans hz₂)
        · exact hdisj.2.2.2 (hz₁.symm.trans hz₂)
      have hm₁ : IsMinor (completeGraph (Fin 3)) (G.induce S₁) :=
        isMinor_completeGraph_fin3_of_triangle
          (a := ⟨u₁.1, Or.inl rfl⟩) (b := ⟨nbA u₁, Or.inr (Or.inl rfl)⟩)
          (c := ⟨nbB u₁, Or.inr (Or.inr rfl)⟩) ha₁ hadj₁ hb₁
      have hm₂ : IsMinor (completeGraph (Fin 3)) (G.induce S₂) :=
        isMinor_completeGraph_fin3_of_triangle
          (a := ⟨u₂.1, Or.inl rfl⟩) (b := ⟨nbA u₂, Or.inr (Or.inl rfl)⟩)
          (c := ⟨nbB u₂, Or.inr (Or.inr rfl)⟩) ha₂ hadj₂ hb₂
      exact h2K3 (isMinor_sum_of_disjoint hS_disj hm₁ hm₂)
    obtain ⟨v_star, hv_star_not_D₂, hv_star_hub⟩ :=
      dcf_exists_hub hS3 ⟨u₀_raw, hu₀_mem⟩ nbA nbB hnb_spec hpair_meet
    have hcard_D₂c : 2 ≤ Fintype.card (D₂ᶜ : Set V) := by
      let u₀ : D₂ := ⟨u₀_raw, hu₀_mem⟩
      rcases hnb_spec u₀ with ⟨hne, _, _, _, _, haD, hbD⟩
      exact Fintype.one_lt_card_iff.mpr ⟨⟨nbA u₀, haD⟩, ⟨nbB u₀, hbD⟩, Subtype.coe_ne_coe.mp hne⟩
    obtain ⟨x₁, x₂, hx12, hdx₁, hdx₂⟩ :=
      (hG_K4.induce (D₂ᶜ : Set V)).exists_two_degree_le_two hcard_D₂c
    obtain ⟨x, hxv_star, hdx_compl⟩ :
        ∃ x : (D₂ᶜ : Set V), x.1 ≠ v_star ∧ (G.induce (D₂ᶜ : Set V)).degree x ≤ 2 :=
      if h : x₁.1 = v_star then ⟨x₂, fun h2 ↦ hx12 (Subtype.ext (h.trans h2.symm)), hdx₂⟩
      else ⟨x₁, h, hdx₁⟩
    have huniq_D₂_nb : ∀ u₁ u₂ : D₂, G.Adj x.1 u₁.1 → G.Adj x.1 u₂.1 → u₁ = u₂ := by
      intro u₁ u₂ ha₁ ha₂
      have hpair_eq : ∀ u : D₂, G.Adj x.1 u.1 → s(nbA u, nbB u) = s(x.1, v_star) := fun u ha ↦ by
        rcases (hnb_spec u).2.2.2.1 x.1 ha.symm with hxA | hxB <;>
          rcases hv_star_hub u with hvA | hvB
        · exact (hxv_star (hxA.trans hvA.symm)).elim
        · rw [← hxA, ← hvB]
        · rw [← hvA, ← hxB, Sym2.eq_swap]
        · exact (hxv_star (hxB.trans hvB.symm)).elim
      have hp12 := (hpair_eq u₁ ha₁).trans (hpair_eq u₂ ha₂).symm
      rcases hnb_spec u₁ with ⟨hne₁, hu₁A, hu₁B, hall₁, _, _, _⟩
      rcases hnb_spec u₂ with ⟨_, hu₂A, hu₂B, hall₂, _, _, _⟩
      rcases Sym2.eq_iff.mp hp12 with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Subtype.ext (hdeg2_pair_inj hne₁ hu₁A hu₁B hall₁
          (hA ▸ hu₂A) (hB ▸ hu₂B) fun z hz ↦ (hall₂ z hz).imp (·.trans hA.symm) (·.trans hB.symm))
      · exact Subtype.ext (hdeg2_pair_inj hne₁ hu₁A hu₁B hall₁
          (hA ▸ hu₂B) (hB ▸ hu₂A) fun z hz ↦
            ((hall₂ z hz).symm).imp (·.trans hA.symm) (·.trans hB.symm))
    have hdeg_x_ge3 : 3 ≤ G.degree x.1 := by
      have h2 := hmin_deg x.1; have hne2 : G.degree x.1 ≠ 2 := x.2; omega
    have hex_u_D₂ : ∃ u : D₂, G.Adj x.1 u.1 := by
      by_contra! hno_D₂
      have hsub : G.neighborFinset x.1 ⊆
          ((G.induce (D₂ᶜ : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro w hw
        have hadj_xw : G.Adj x.1 w := (G.mem_neighborFinset x.1 w).mp hw
        have hw_not_D₂ : w ∉ D₂ := fun hwD ↦ hno_D₂ ⟨w, hwD⟩ hadj_xw
        exact Finset.mem_map.mpr ⟨⟨w, hw_not_D₂⟩,
          ((G.induce (D₂ᶜ : Set V)).mem_neighborFinset x ⟨w, hw_not_D₂⟩).mpr hadj_xw, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
      omega
    obtain ⟨u, hxu⟩ := hex_u_D₂
    have hu_pair : s(nbA u, nbB u) = s(x.1, v_star) := by
      rcases (hnb_spec u).2.2.2.1 x.1 hxu.symm with hxA | hxB <;>
        rcases hv_star_hub u with hvA | hvB
      · exact (hxv_star (hxA.trans hvA.symm)).elim
      · rw [← hxA, ← hvB]
      · rw [← hvA, ← hxB, Sym2.eq_swap]
      · exact (hxv_star (hxB.trans hvB.symm)).elim
    have hu_nb : ∀ z : V, G.Adj u.1 z → z = x.1 ∨ z = v_star := fun z hz ↦ by
      have hm : z ∈ s(nbA u, nbB u) := by
        rcases (hnb_spec u).2.2.2.1 z hz with rfl | rfl
        exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
      rwa [hu_pair, Sym2.mem_iff] at hm
    have hxv_adj : G.Adj x.1 v_star := by
      have hadj := (hnb_spec u).2.2.2.2.1
      rcases Sym2.eq_iff.mp hu_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hadj
      · exact (h1 ▸ h2 ▸ hadj).symm
    have huv_adj : G.Adj u.1 v_star := by
      rcases Sym2.eq_iff.mp hu_pair with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ (hnb_spec u).2.2.1
      · exact h1 ▸ (hnb_spec u).2.1
    have hx_rest_uniq : ∀ y₁ y₂ : V,
        y₁ ∉ ({u.1, v_star} : Set V) → y₂ ∉ ({u.1, v_star} : Set V) →
        G.Adj x.1 y₁ → G.Adj x.1 y₂ → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂ ha₁ ha₂
      have hy₁_compl : y₁ ∉ D₂ := fun hD ↦ hy₁ (Or.inl (congrArg Subtype.val
        (huniq_D₂_nb ⟨y₁, hD⟩ u ha₁ hxu)))
      have hy₂_compl : y₂ ∉ D₂ := fun hD ↦ hy₂ (Or.inl (congrArg Subtype.val
        (huniq_D₂_nb ⟨y₂, hD⟩ u ha₂ hxu)))
      by_contra hne_y
      let s3 : Finset (D₂ᶜ : Set V) :=
        {⟨v_star, hv_star_not_D₂⟩, ⟨y₁, hy₁_compl⟩, ⟨y₂, hy₂_compl⟩}
      have hs3_sub : s3 ⊆ (G.induce (D₂ᶜ : Set V)).neighborFinset x := by
        intro t ht
        simp only [s3, Finset.mem_insert, Finset.mem_singleton] at ht
        rw [mem_neighborFinset]
        rcases ht with rfl | rfl | rfl
        exacts [hxv_adj, ha₁, ha₂]
      have hcard3 : s3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Subtype.coe_ne_coe.mp hne_y)]
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]
        exact ⟨fun h ↦ hy₁ (Or.inr h.symm), fun h ↦ hy₂ (Or.inr h.symm)⟩
      have hle := Finset.card_le_card hs3_sub
      rw [hcard3, card_neighborFinset_eq_degree] at hle
      omega
    have hrest_acyc : (G.induce ((insert x.1 (insert u.1 {v_star}))ᶜ : Set V)).IsAcyclic := by
      by_contra hcyc
      have hK3_rest : IsMinor (completeGraph (Fin 3))
          (G.induce ((insert x.1 (insert u.1 {v_star}))ᶜ : Set V)) :=
        of_not_not (isAcyclic_iff_not_isMinor_completeGraph_fin3.not.mp hcyc)
      let T : Set V := insert x.1 (insert u.1 {v_star})
      have hK3_T : IsMinor (completeGraph (Fin 3)) (G.induce T) :=
        isMinor_completeGraph_fin3_of_triangle
          (a := ⟨x.1, Or.inl rfl⟩) (b := ⟨u.1, Or.inr (Or.inl rfl)⟩)
          (c := ⟨v_star, Or.inr (Or.inr rfl)⟩) hxu huv_adj hxv_adj
      exact h2K3 (isMinor_sum_of_disjoint disjoint_compl_right hK3_T hK3_rest)
    have hx_peel : (G.induce ((insert u.1 {v_star})ᶜ : Set V)).IsAcyclic :=
      isAcyclic_induce_of_insert_compl
        (fun h ↦ h.elim hxu.ne hxv_star) hrest_acyc hx_rest_uniq
    have hu_peel : (G.induce ({v_star}ᶜ : Set V)).IsAcyclic :=
      isAcyclic_induce_of_insert_compl (by simp [huv_adj.ne]) hx_peel
        fun y₁ y₂ hy₁ hy₂ ha₁ ha₂ ↦ by
          rcases hu_nb y₁ ha₁ with rfl | h1
          · rcases hu_nb y₂ ha₂ with rfl | h2
            exacts [rfl, (hy₂ h2).elim]
          · exact (hy₁ h1).elim
    exact hnotAF (IsApexForest.of_induce_compl_singleton v_star hu_peel)

/-- **Dinneen–Cattell–Fellows ($k = 1$) forbidden-minor characterization of apex forests**:
a finite simple graph `G` is an apex forest if and only if `G` excludes `completeGraph (Fin 4)`,
`threeSunGraph`, and `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)` as minors. -/
theorem isApexForest_iff_not_isMinor_forbidden {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsApexForest ↔
      ¬ IsMinor (completeGraph (Fin 4)) G ∧
      ¬ IsMinor threeSunGraph G ∧
      ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) G := by
  refine ⟨fun hG ↦ ⟨fun h ↦ not_isApexForest_completeGraph_fin4 (hG.of_isMinor h),
      fun h ↦ not_isApexForest_threeSunGraph (hG.of_isMinor h),
      fun h ↦ not_isApexForest_sum_completeGraph_fin3 (hG.of_isMinor h)⟩, ?_⟩
  rintro ⟨hK4, hS3, h2K3⟩
  let _ : Fintype V := Fintype.ofFinite V
  exact isApexForest_of_not_isMinor_forbidden_aux (Fintype.card V) G rfl hK4 hS3 h2K3

end ForbiddenMinorCharacterization

end SimpleGraph
