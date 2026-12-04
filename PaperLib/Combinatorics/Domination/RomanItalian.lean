module

public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.Domination.RomanDomination
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Italian Domination and Semitotal Domination

Foundational graph domination invariants for Italian (Roman $\{2\}$-) dominating functions and
semitotal dominating sets on canonical Mathlib `SimpleGraph` carriers, extending
`PaperLib.Combinatorics.Domination.RomanDomination` with comparison chains and tree,
maximum-degree, and minimum-degree bounds.

## Main declarations

- **Italian domination**: `SimpleGraph.IsItalianDominating`, `SimpleGraph.isItalianDominating_def`,
  `SimpleGraph.isItalianDominating_iff`, `SimpleGraph.isItalianDominating_one`,
  `SimpleGraph.isItalianDominating_two`,
  `SimpleGraph.isItalianDominating_iff_sum_neighborFinset`,
  `SimpleGraph.italianDominationNumber`,
  `SimpleGraph.exists_isItalianDominating_weight_eq_italianDominationNumber`,
  `SimpleGraph.italianDominationNumber_le_of_isItalianDominating`,
  `SimpleGraph.italianDominationNumber_le_card`,
  `SimpleGraph.IsRomanDomination.isItalianDominating`,
  `SimpleGraph.isRomanDomination_val_of_forall_zero`,
  `SimpleGraph.italianDominationNumber_le_romanDominationNumber`,
  `SimpleGraph.italianDominationNumber_le_two_mul_dominationNumber`,
  `SimpleGraph.italianDominationNumber_le_multiDominationNumber_two`,
  `SimpleGraph.dominationNumber_le_italianDominationNumber`.
- **Semitotal domination**: `SimpleGraph.IsSemitotalDominating`,
  `SimpleGraph.isSemitotalDominating_def`, `SimpleGraph.isSemitotalDominating_iff`,
  `SimpleGraph.semitotalDominationNumber`,
  `SimpleGraph.exists_isSemitotalDominating_card_eq_semitotalDominationNumber`,
  `SimpleGraph.semitotalDominationNumber_le_of_isSemitotalDominating`,
  `SimpleGraph.dominationNumber_le_semitotalDominationNumber`,
  `SimpleGraph.semitotalDominationNumber_le_multiDominationNumber_two`.
- **Tree, maximum-degree, and minimum-degree bounds**:
  `SimpleGraph.IsTree.dominationNumber_add_one_le_italianDominationNumber`,
  `SimpleGraph.two_mul_card_le_maxDegree_add_two_mul_italianDominationNumber`,
  `SimpleGraph.two_mul_italianDominationNumber_le_card_of_three_le_minDegree`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Italian Domination -/

section ItalianDomination

variable {V W : Type*}

/-- A function `f : V → Fin 3` is an **Italian dominating function** (or **Roman
$\{2\}$-dominating function**) on `G` if every vertex `u` with `f u = 0` either has a neighbor `v`
with `f v = 2` or has at least two neighbors `v` with `f v = 1`. -/
def IsItalianDominating (G : SimpleGraph V) (f : V → Fin 3) : Prop :=
  ∀ u : V, f u = 0 →
    (∃ v : V, G.Adj u v ∧ f v = 2) ∨ (2 : ℕ∞) ≤ {v : V | G.Adj u v ∧ f v = 1}.encard

lemma isItalianDominating_def (G : SimpleGraph V) (f : V → Fin 3) :
    G.IsItalianDominating f =
      (∀ u : V, f u = 0 →
        (∃ v : V, G.Adj u v ∧ f v = 2) ∨ (2 : ℕ∞) ≤ {v : V | G.Adj u v ∧ f v = 1}.encard) := rfl

@[grind =]
lemma isItalianDominating_iff {G : SimpleGraph V} {f : V → Fin 3} :
    G.IsItalianDominating f ↔
      ∀ u : V, f u = 0 →
        (∃ v : V, G.Adj u v ∧ f v = 2) ∨ (2 : ℕ∞) ≤ {v : V | G.Adj u v ∧ f v = 1}.encard :=
  Iff.rfl

/-- The constant-`1` function is Italian dominating on every graph. -/
@[simp]
lemma isItalianDominating_one (G : SimpleGraph V) : G.IsItalianDominating (fun _ ↦ 1) := by
  intro u hu; simp at hu

/-- The constant-`2` function is Italian dominating on every graph. -/
@[simp]
lemma isItalianDominating_two (G : SimpleGraph V) : G.IsItalianDominating (fun _ ↦ 2) := by
  intro u hu; simp at hu

/-- Every Roman dominating function `f : V → ℕ` induces an Italian dominating function
`v ↦ ⟨f v, _⟩ : V → Fin 3` of the same vertex-wise weight. -/
theorem IsRomanDomination.isItalianDominating {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsRomanDomination f) :
    G.IsItalianDominating (fun v ↦ ⟨f v, Nat.lt_succ_of_le (hf.le_two v)⟩) := by
  intro u hu
  have hu0 : f u = 0 := congrArg Fin.val hu
  obtain ⟨v, hv2, huv⟩ := hf.exists_adj_eq_two hu0
  exact Or.inl ⟨v, huv, Fin.ext hv2⟩

/-- A `Fin 3`-valued function `f : V → Fin 3` yields a Roman dominating function
`v ↦ (f v : ℕ)` whenever every vertex `u` with `f u = 0` has a neighbor `v` with `f v = 2`. -/
theorem isRomanDomination_val_of_forall_zero {G : SimpleGraph V} {f : V → Fin 3}
    (hf : ∀ u : V, f u = 0 → ∃ v : V, G.Adj u v ∧ f v = 2) :
    G.IsRomanDomination (fun v ↦ (f v : ℕ)) := by
  refine ⟨fun v ↦ Nat.le_of_lt_succ (f v).2, fun u hu ↦ ?_⟩
  have hu0 : f u = 0 := Fin.ext hu
  obtain ⟨v, huv, hv2⟩ := hf u hu0
  exact ⟨v, congrArg Fin.val hv2, huv⟩

/-- On a finite graph, `f : V → Fin 3` is Italian dominating iff every vertex `u` with `f u = 0`
satisfies $\sum_{v \in N(u)} f(v) \ge 2$. -/
theorem isItalianDominating_iff_sum_neighborFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → Fin 3) :
    G.IsItalianDominating f ↔
      ∀ u : V, f u = 0 → 2 ≤ ∑ v ∈ G.neighborFinset u, (f v : ℕ) := by
  classical
  refine forall₂_congr fun u _ ↦ ?_
  have hfin : {v : V | G.Adj u v ∧ f v = 1}.Finite := Set.toFinite _
  have hcard : (2 : ℕ∞) ≤ {v : V | G.Adj u v ∧ f v = 1}.encard ↔ 2 ≤ hfin.toFinset.card := by
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    rfl
  rw [hcard]
  refine ⟨?_, ?_⟩
  · rintro (⟨v, huv, hv⟩ | h2)
    · have hvN : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hfv : (f v : ℕ) = 2 := by simp [hv]
      rw [← hfv]
      exact Finset.single_le_sum (fun w _ ↦ Nat.zero_le (f w : ℕ)) hvN
    · have hsub : hfin.toFinset ⊆ G.neighborFinset u := by
        intro v hv
        have hv' : G.Adj u v ∧ f v = 1 := hfin.mem_toFinset.mp hv
        exact (G.mem_neighborFinset u v).mpr hv'.1
      calc 2 ≤ hfin.toFinset.card := h2
        _ = ∑ _ ∈ hfin.toFinset, 1 := by simp
        _ ≤ ∑ v ∈ hfin.toFinset, (f v : ℕ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hv' : G.Adj u v ∧ f v = 1 := hfin.mem_toFinset.mp hv
            simp [hv'.2]
        _ ≤ ∑ v ∈ G.neighborFinset u, (f v : ℕ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  · intro hsum
    by_cases hex2 : ∃ v : V, G.Adj u v ∧ f v = 2
    · exact Or.inl hex2
    · right
      push Not at hex2
      have hle : ∑ v ∈ G.neighborFinset u, (f v : ℕ) ≤ hfin.toFinset.card := by
        calc ∑ v ∈ G.neighborFinset u, (f v : ℕ)
            = ∑ v ∈ (G.neighborFinset u).filter (fun v ↦ f v = 1), (f v : ℕ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
              have hne2 : f v ≠ 2 := hex2 v huv
              match hfv : f v with
              | 0 => simp
              | 1 => simp
              | 2 => exact absurd hfv hne2
          _ ≤ ∑ _ ∈ (G.neighborFinset u).filter (fun v ↦ f v = 1), 1 := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hv1 : f v = 1 := (Finset.mem_filter.mp hv).2
              simp [hv1]
          _ = ((G.neighborFinset u).filter (fun v ↦ f v = 1)).card := by simp
          _ ≤ hfin.toFinset.card := by
              refine Finset.card_le_card fun v hv ↦ ?_
              simp only [Finset.mem_filter, mem_neighborFinset] at hv
              exact hfin.mem_toFinset.mpr hv
      omega

/-- Italian domination is monotone with respect to spanning subgraphs `G ≤ H`. -/
theorem IsItalianDominating.of_le {G H : SimpleGraph V} {f : V → Fin 3}
    (hf : G.IsItalianDominating f) (hGH : G ≤ H) : H.IsItalianDominating f := by
  intro u hu
  rcases hf u hu with ⟨v, huv, hv⟩ | h2
  · exact Or.inl ⟨v, hGH huv, hv⟩
  · right
    refine h2.trans (Set.encard_le_encard fun v hv ↦ ⟨hGH hv.1, hv.2⟩)

/-- Invariance of Italian domination under graph isomorphism. -/
theorem Iso.isItalianDominating_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → Fin 3) :
    G.IsItalianDominating (f ∘ e) ↔ H.IsItalianDominating f := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h (e.symm u) (by simpa using hu) with ⟨v, huv, hv⟩ | h2
    · exact Or.inl ⟨e v, by simpa using e.map_adj_iff.mpr huv, hv⟩
    · right
      have himg : e '' {v : V | G.Adj (e.symm u) v ∧ f (e v) = 1} =
          {w : W | H.Adj u w ∧ f w = 1} := by
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨v, ⟨huv, hfv⟩, rfl⟩
          exact ⟨by simpa using e.map_adj_iff.mpr huv, hfv⟩
        · rintro ⟨huw, hfw⟩
          refine ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using huw), by simpa using hfw⟩,
            e.apply_symm_apply w⟩
      rw [← himg, e.injective.encard_image]
      exact h2
  · rcases h (e u) hu with ⟨v, huv, hv⟩ | h2
    · exact Or.inl ⟨e.symm v, e.map_adj_iff.mp (by simpa using huv), by simpa using hv⟩
    · right
      have himg : e.symm '' {w : W | H.Adj (e u) w ∧ f w = 1} =
          {v : V | G.Adj u v ∧ (f ∘ e) v = 1} := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, ⟨huw, hfw⟩, rfl⟩
          exact ⟨e.map_adj_iff.mp (by simpa using huw), by simpa using hfw⟩
        · rintro ⟨huv, hfv⟩
          refine ⟨e v, ⟨by simpa using e.map_adj_iff.mpr huv, hfv⟩, e.symm_apply_apply v⟩
      rw [← himg, e.symm.injective.encard_image]
      exact h2

/-- The **Italian domination number** $\gamma_I(G)$ is the minimum weight $\sum_{v} f(v)$ among
all Italian dominating functions `f : V → Fin 3` on `G`. -/
noncomputable def italianDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V → Fin 3, G.IsItalianDominating f ∧ ∑ v, (f v : ℕ) = w}

lemma italianDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.italianDominationNumber =
      sInf {w : ℕ | ∃ f : V → Fin 3, G.IsItalianDominating f ∧ ∑ v, (f v : ℕ) = w} := rfl

private lemma italianDominationWeights_nonempty [Fintype V] (G : SimpleGraph V) :
    {w : ℕ | ∃ f : V → Fin 3, G.IsItalianDominating f ∧ ∑ v, (f v : ℕ) = w}.Nonempty :=
  ⟨Fintype.card V, _, G.isRomanDomination_const_one.isItalianDominating, by simp⟩

/-- Every finite graph admits an Italian dominating function achieving
`G.italianDominationNumber`. -/
theorem exists_isItalianDominating_weight_eq_italianDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ f : V → Fin 3, G.IsItalianDominating f ∧ ∑ v, (f v : ℕ) = G.italianDominationNumber :=
  Nat.sInf_mem G.italianDominationWeights_nonempty

/-- Upper bound on `G.italianDominationNumber` from any Italian dominating function. -/
theorem italianDominationNumber_le_of_isItalianDominating [Fintype V] {G : SimpleGraph V}
    {f : V → Fin 3} (hf : G.IsItalianDominating f) :
    G.italianDominationNumber ≤ ∑ v, (f v : ℕ) :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- `G.italianDominationNumber ≤ Fintype.card V` for every finite graph `G`. -/
theorem italianDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.italianDominationNumber ≤ Fintype.card V := by
  simpa using G.italianDominationNumber_le_of_isItalianDominating
    G.isRomanDomination_const_one.isItalianDominating

/-- Antitonicity of `italianDominationNumber` under adding edges (`G ≤ H`). -/
theorem italianDominationNumber_anti [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.italianDominationNumber ≤ G.italianDominationNumber := by
  obtain ⟨f, hf, hw⟩ := G.exists_isItalianDominating_weight_eq_italianDominationNumber
  exact hw ▸ H.italianDominationNumber_le_of_isItalianDominating (hf.of_le hGH)

/-- Invariance of `italianDominationNumber` under graph isomorphism. -/
theorem Iso.italianDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.italianDominationNumber = H.italianDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hw⟩ := H.exists_isItalianDominating_weight_eq_italianDominationNumber
    have hcomp := (e.isItalianDominating_comp_iff f).mpr hf
    calc G.italianDominationNumber ≤ ∑ v, ((f ∘ e) v : ℕ) :=
          G.italianDominationNumber_le_of_isItalianDominating hcomp
      _ = ∑ w, (f w : ℕ) := Equiv.sum_comp e.toEquiv fun w ↦ (f w : ℕ)
      _ = H.italianDominationNumber := hw
  · obtain ⟨f, hf, hw⟩ := G.exists_isItalianDominating_weight_eq_italianDominationNumber
    have hcomp := (e.symm.isItalianDominating_comp_iff f).mpr hf
    calc H.italianDominationNumber ≤ ∑ w, ((f ∘ e.symm) w : ℕ) :=
          H.italianDominationNumber_le_of_isItalianDominating hcomp
      _ = ∑ v, (f v : ℕ) := Equiv.sum_comp e.symm.toEquiv fun v ↦ (f v : ℕ)
      _ = G.italianDominationNumber := hw

/-- $\gamma_I(G) \le \gamma_R(G)$ for every finite graph `G` (Chellali et al., 2016). -/
theorem italianDominationNumber_le_romanDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.italianDominationNumber ≤ G.romanDominationNumber := by
  obtain ⟨f, hf, hw⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
  calc G.italianDominationNumber
      ≤ ∑ v, ((⟨f v, Nat.lt_succ_of_le (hf.le_two v)⟩ : Fin 3) : ℕ) :=
        G.italianDominationNumber_le_of_isItalianDominating hf.isItalianDominating
    _ = ∑ v, f v := rfl
    _ = G.romanDominationNumber := hw

/-- $\gamma_I(G) \le 2 \gamma(G)$ for every finite graph `G`. -/
theorem italianDominationNumber_le_two_mul_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.italianDominationNumber ≤ 2 * G.dominationNumber :=
  G.italianDominationNumber_le_romanDominationNumber.trans
    G.romanDominationNumber_le_two_mul_dominationNumber

/-- $\gamma_I(G) \le \gamma_2(G)$ for every finite graph `G` (Chellali et al., 2016). -/
theorem italianDominationNumber_le_multiDominationNumber_two [Fintype V] (G : SimpleGraph V) :
    G.italianDominationNumber ≤ G.multiDominationNumber 2 := by
  classical
  obtain ⟨S, hS2, hScard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber 2
  let f : V → Fin 3 := fun v ↦ if v ∈ S then 1 else 0
  have hf : G.IsItalianDominating f := by
    intro u hu
    have huS : u ∉ S := by
      intro hmem
      simp [f, hmem] at hu
    right
    have hsub : G.neighborSet u ∩ (S : Set V) ⊆ {v : V | G.Adj u v ∧ f v = 1} := by
      intro v ⟨huv, hvS⟩
      have hvS' : v ∈ S := Finset.mem_coe.mp hvS
      exact ⟨huv, by simp [f, hvS']⟩
    exact (hS2 u huS).trans (Set.encard_le_encard hsub)
  have hfn : (fun v ↦ (f v : ℕ)) = fun v ↦ if v ∈ S then 1 else 0 := by
    ext v; by_cases hv : v ∈ S <;> simp [f, hv]
  have hsum : ∑ v, (f v : ℕ) = S.card := by
    rw [hfn]
    simp
  exact (G.italianDominationNumber_le_of_isItalianDominating hf).trans_eq (by omega)

/-- $\gamma(G) \le \gamma_I(G)$ for every finite graph `G`. -/
theorem dominationNumber_le_italianDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.italianDominationNumber := by
  classical
  obtain ⟨f, hf, hw⟩ := G.exists_isItalianDominating_weight_eq_italianDominationNumber
  let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hSdom : G.IsDominatingSet (S : Set V) := by
    intro u hu
    have hfu : f u = 0 := by
      by_contra hne
      exact hu (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩))
    rcases hf u hfu with ⟨v, huv, hfv⟩ | h2
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv]⟩), huv⟩
    · have hne_empty : {v : V | G.Adj u v ∧ f v = 1}.Nonempty := by
        rw [← Set.one_le_encard_iff_nonempty]
        exact le_trans (by decide : (1 : ℕ∞) ≤ 2) h2
      obtain ⟨v, huv, hfv⟩ := hne_empty
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv]⟩), huv⟩
  calc G.dominationNumber ≤ S.card := G.dominationNumber_le_of_isDominatingSet hSdom
    _ = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ v ∈ S, (f v : ℕ) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hne : f v ≠ 0 := (Finset.mem_filter.mp hv).2
        match hfv : f v with
        | 0 => exact absurd hfv hne
        | 1 => simp
        | 2 => simp
    _ ≤ ∑ v, (f v : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _
    _ = G.italianDominationNumber := hw

end ItalianDomination

/-! ### 2. Semitotal Domination -/

section SemitotalDomination

variable {V W : Type*}

/-- A vertex subset `D : Set V` is a **semitotal dominating set** of `G` if `D` is a dominating
set of `G` and every vertex `v ∈ D` lies within extended graph distance at most `2` of another
vertex `u ∈ D`. -/
def IsSemitotalDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ v ∈ D, ∃ u ∈ D, u ≠ v ∧ G.edist v u ≤ 2

lemma isSemitotalDominating_def (G : SimpleGraph V) (D : Set V) :
    G.IsSemitotalDominating D =
      (G.IsDominatingSet D ∧ ∀ v ∈ D, ∃ u ∈ D, u ≠ v ∧ G.edist v u ≤ 2) := rfl

@[grind =]
lemma isSemitotalDominating_iff {G : SimpleGraph V} {D : Set V} :
    G.IsSemitotalDominating D ↔
      G.IsDominatingSet D ∧ ∀ v ∈ D, ∃ u ∈ D, u ≠ v ∧ G.edist v u ≤ 2 := Iff.rfl

private lemma edist_le_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  simpa [Walk.length_cons, Walk.length_nil] using G.edist_le h.toWalk

/-- Every `2`-dominating set in an isolate-free graph is semitotal dominating. -/
theorem IsMultiDominatingSet.isSemitotalDominating_two {G : SimpleGraph V}
    (hG : G.IsIsolateFree) {D : Set V} (hD : G.IsMultiDominatingSet 2 D) :
    G.IsSemitotalDominating D := by
  refine ⟨hD.isDominatingSet (by decide), fun v hv ↦ ?_⟩
  obtain ⟨w, hvw⟩ := hG v
  by_cases hw : w ∈ D
  · exact ⟨w, hw, hvw.ne', (edist_le_one_of_adj hvw).trans (by norm_num)⟩
  · have h2 := (G.isMultiDominatingSet_two_iff D).mp hD w hw
    obtain ⟨x, hx, y, hy, hxy, hwx, hwy⟩ := h2
    by_cases hxv : x = v
    · refine ⟨y, hy, fun hy_eq ↦ hxy (hxv.trans hy_eq.symm), ?_⟩
      calc G.edist v y ≤ G.edist v w + G.edist w y := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj hvw) (edist_le_one_of_adj hwy)
        _ = 2 := by norm_num
    · refine ⟨x, hx, hxv, ?_⟩
      calc G.edist v x ≤ G.edist v w + G.edist w x := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj hvw) (edist_le_one_of_adj hwx)
        _ = 2 := by norm_num

/-- `Set.univ` is semitotal dominating whenever `G` is isolate-free. -/
theorem isSemitotalDominating_univ_of_isIsolateFree {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    G.IsSemitotalDominating Set.univ :=
  (G.isMultiDominatingSet_univ 2).isSemitotalDominating_two hG

/-- The **semitotal domination number** $\gamma_{t2}(G)$ is the minimum cardinality among all
semitotal dominating sets of `G`. -/
noncomputable def semitotalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, G.IsSemitotalDominating (D : Set V) ∧ D.card = k}

lemma semitotalDominationNumber_def (G : SimpleGraph V) :
    G.semitotalDominationNumber =
      sInf {k : ℕ | ∃ D : Finset V, G.IsSemitotalDominating (D : Set V) ∧ D.card = k} := rfl

/-- Every finite isolate-free graph admits a semitotal dominating finset achieving
`G.semitotalDominationNumber`. -/
theorem exists_isSemitotalDominating_card_eq_semitotalDominationNumber [Finite V]
    {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    ∃ D : Finset V, G.IsSemitotalDominating (D : Set V) ∧ D.card = G.semitotalDominationNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ D : Finset V, G.IsSemitotalDominating (D : Set V) ∧ D.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using isSemitotalDominating_univ_of_isIsolateFree hG,
      Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `G.semitotalDominationNumber` from any semitotal dominating finset. -/
theorem semitotalDominationNumber_le_of_isSemitotalDominating {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsSemitotalDominating (D : Set V)) :
    G.semitotalDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- $\gamma(G) \le \gamma_{t2}(G)$ for every finite isolate-free graph `G`. -/
theorem dominationNumber_le_semitotalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) :
    G.dominationNumber ≤ G.semitotalDominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isSemitotalDominating_card_eq_semitotalDominationNumber hG
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hD.1

/-- $\gamma_{t2}(G) \le \gamma_2(G)$ for every finite isolate-free graph `G`. -/
theorem semitotalDominationNumber_le_multiDominationNumber_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) :
    G.semitotalDominationNumber ≤ G.multiDominationNumber 2 := by
  obtain ⟨D, hD2, hcard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber 2
  exact hcard ▸ G.semitotalDominationNumber_le_of_isSemitotalDominating
    (hD2.isSemitotalDominating_two hG)

end SemitotalDomination

/-! ### 3. Tree, Maximum-Degree, and Minimum-Degree Bounds on Italian Domination -/

section TreeAndDegreeBounds

variable {V : Type*}

/-- For every nontrivial finite tree `T`, $\gamma(T) + 1 \le \gamma_I(T)$
(Klostermeyer and MacGillivray, 2019). -/
theorem IsTree.dominationNumber_add_one_le_italianDominationNumber [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.dominationNumber + 1 ≤ T.italianDominationNumber := by
  classical
  have hle := T.dominationNumber_le_italianDominationNumber
  by_contra hlt
  have heq : T.italianDominationNumber = T.dominationNumber := by omega
  obtain ⟨f, hf, hw⟩ := T.exists_isItalianDominating_weight_eq_italianDominationNumber
  let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hSdom : T.IsDominatingSet (S : Set V) := by
    intro u hu
    have hfu : f u = 0 := by
      by_contra hne
      exact hu (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩))
    rcases hf u hfu with ⟨v, huv, hfv⟩ | h2
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv]⟩), huv⟩
    · have hne : {v : V | T.Adj u v ∧ f v = 1}.Nonempty := by
        rw [← Set.one_le_encard_iff_nonempty]
        exact le_trans (by decide : (1 : ℕ∞) ≤ 2) h2
      obtain ⟨v, huv, hfv⟩ := hne
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv]⟩), huv⟩
  have hScard_ge : T.dominationNumber ≤ S.card := T.dominationNumber_le_of_isDominatingSet hSdom
  have hScard_le : S.card ≤ T.dominationNumber := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, (f v : ℕ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hne : f v ≠ 0 := (Finset.mem_filter.mp hv).2
          match hfv : f v with
          | 0 => exact absurd hfv hne
          | 1 => simp
          | 2 => simp
      _ ≤ ∑ v, (f v : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _
      _ = T.dominationNumber := hw.trans heq
  have hScard : S.card = T.dominationNumber := le_antisymm hScard_le hScard_ge
  have hno2 : ∀ v : V, f v ≠ 2 := by
    intro v hfv2
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv2]⟩
    have hlt_sum : S.card < ∑ u ∈ S, (f u : ℕ) := by
      have : S.card = ∑ _ ∈ S, 1 := by simp
      rw [this]
      refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨v, hvS, by simp [hfv2]⟩
      have hne : f u ≠ 0 := (Finset.mem_filter.mp hu).2
      match hfu : f u with
      | 0 => exact absurd hfu hne
      | 1 => simp
      | 2 => simp
    have hsum_le : ∑ u ∈ S, (f u : ℕ) ≤ ∑ u, (f u : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _
    omega
  have hS2 : T.IsMultiDominatingSet 2 (S : Set V) := by
    rw [isMultiDominatingSet_iff]
    intro u hu
    have hfu : f u = 0 := by
      by_contra hne
      exact hu (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩))
    rcases hf u hfu with ⟨v, _, hfv⟩ | h2
    · exact absurd hfv (hno2 v)
    · refine h2.trans (Set.encard_le_encard fun v ⟨huv, hfv⟩ ↦ ?_)
      exact ⟨huv, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv]⟩)⟩
  have hiso : T.IsIsolateFree := by
    intro v
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected.preconnected v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  have hore : 2 * T.dominationNumber ≤ Fintype.card V :=
    hiso.two_mul_dominationNumber_le_card
  have hedge : 2 * Sᶜ.card ≤ #T.edgeFinset := by
    let darts : Finset (V × V) := Sᶜ.biUnion fun u ↦ (T.neighborFinset u ∩ S).image fun v ↦ (u, v)
    have hdart_card : 2 * Sᶜ.card ≤ darts.card := by
      calc 2 * Sᶜ.card = ∑ _ ∈ Sᶜ, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ Sᶜ, (T.neighborFinset u ∩ S).card := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have huS : (u : V) ∉ (S : Set V) := by
              simpa using (Finset.mem_compl.mp hu)
            have h2 := hS2 u huS
            have hcoe : ((T.neighborFinset u ∩ S : Finset V) : Set V) =
                T.neighborSet u ∩ (S : Set V) := by
              ext w; simp
            rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hcoe]
            exact h2
        _ = ∑ u ∈ Sᶜ, ((T.neighborFinset u ∩ S).image fun v ↦ (u, v)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2]
        _ = darts.card := by
            symm
            refine Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
              Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
            obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨v₂, _, h2⟩ := Finset.mem_image.mp hp2
            exact hne (Prod.mk.inj h2).1.symm
    have hmap : darts.card ≤ #T.edgeFinset := by
      refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · obtain ⟨u, _, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp'
        simp only [Finset.mem_coe, mem_edgeFinset]
        exact (T.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1
      · obtain ⟨u₁, hu₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hp₁'
        obtain ⟨u₂, hu₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
        obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hp₂'
        have hu₁' : u₁ ∉ S := Finset.mem_compl.mp hu₁
        have hv₁' : v₁ ∈ S := (Finset.mem_inter.mp hv₁).2
        have hu₂' : u₂ ∉ S := Finset.mem_compl.mp hu₂
        have hv₂' : v₂ ∈ S := (Finset.mem_inter.mp hv₂).2
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · dsimp only at h1
          exact absurd hv₂' (h1 ▸ hu₁')
    exact hdart_card.trans hmap
  have htree_edges := hT.card_edgeFinset
  have hcomp := Finset.card_add_card_compl S
  omega

/-- For every finite graph `G`, $2|V(G)| \le (\Delta(G) + 2)\gamma_I(G)$
(Chellali et al., 2016). -/
theorem two_mul_card_le_maxDegree_add_two_mul_italianDominationNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * Fintype.card V ≤ (G.maxDegree + 2) * G.italianDominationNumber := by
  classical
  obtain ⟨f, hf, hw⟩ := G.exists_isItalianDominating_weight_eq_italianDominationNumber
  let V₀ : Finset V := Finset.univ.filter fun u ↦ f u = 0
  let D : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hsum_V₀ : 2 * V₀.card ≤ G.maxDegree * ∑ v ∈ D, (f v : ℕ) := by
    calc 2 * V₀.card = ∑ _ ∈ V₀, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ V₀, ∑ v ∈ G.neighborFinset u, (f v : ℕ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          exact (G.isItalianDominating_iff_sum_neighborFinset f).mp hf u
            (Finset.mem_filter.mp hu).2
      _ = ∑ u ∈ V₀, ∑ v ∈ D, (if G.Adj u v then (f v : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have h1 : ∑ v ∈ G.neighborFinset u, (f v : ℕ) =
              ∑ v ∈ Finset.univ, (if G.Adj u v then (f v : ℕ) else 0) := by
            rw [← Finset.sum_filter]
            congr 1; ext v; simp
          have h2 : ∑ v ∈ Finset.univ, (if G.Adj u v then (f v : ℕ) else 0) =
              ∑ v ∈ D, (if G.Adj u v then (f v : ℕ) else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ D) fun v _ hvD ↦ ?_
            have hfv : f v = 0 := by
              by_contra hne
              exact hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
            simp [hfv]
          exact h1.trans h2
      _ = ∑ v ∈ D, ∑ u ∈ V₀, (if G.Adj u v then (f v : ℕ) else 0) := Finset.sum_comm
      _ ≤ ∑ v ∈ D, G.maxDegree * (f v : ℕ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hinner : ∑ u ∈ V₀, (if G.Adj u v then (f v : ℕ) else 0) =
              (V₀.filter fun u ↦ G.Adj u v).card * (f v : ℕ) := by
            simp [Finset.sum_ite]
          rw [hinner]
          refine Nat.mul_le_mul_right _ ?_
          calc (V₀.filter fun u ↦ G.Adj u v).card
              ≤ (G.neighborFinset v).card := by
                refine Finset.card_le_card fun u hu ↦ ?_
                rw [mem_neighborFinset]
                exact (Finset.mem_filter.mp hu).2.symm
            _ = G.degree v := G.card_neighborFinset_eq_degree v
            _ ≤ G.maxDegree := G.degree_le_maxDegree v
      _ = G.maxDegree * ∑ v ∈ D, (f v : ℕ) := (Finset.mul_sum _ _ _).symm
  have hsum_D : D.card ≤ ∑ v ∈ D, (f v : ℕ) := by
    calc D.card = ∑ _ ∈ D, 1 := by simp
      _ ≤ ∑ v ∈ D, (f v : ℕ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hne : f v ≠ 0 := (Finset.mem_filter.mp hv).2
          match hfv : f v with
          | 0 => exact absurd hfv hne
          | 1 => simp
          | 2 => simp
  have hsum_eq : ∑ v ∈ D, (f v : ℕ) = G.italianDominationNumber := by
    rw [← hw]
    refine Finset.sum_subset (Finset.subset_univ D) fun v _ hvD ↦ ?_
    have hfv : f v = 0 := by
      by_contra hne
      exact hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
    simp [hfv]
  have hpart : V₀.card + D.card = Fintype.card V := by
    have hcomp : D = V₀ᶜ := by
      ext v; simp [V₀, D]
    rw [hcomp]
    exact Finset.card_add_card_compl V₀
  nlinarith

/-- If $\delta(G) \ge 3$, then $2 \gamma_I(G) \le |V(G)|$ (Klostermeyer and MacGillivray, 2019). -/
theorem two_mul_italianDominationNumber_le_card_of_three_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 3 ≤ G.minDegree) :
    2 * G.italianDominationNumber ≤ Fintype.card V := by
  classical
  let cutVal : Finset V → ℕ := fun A ↦
    ∑ v ∈ A, (Finset.univ.filter fun u ↦ u ∉ A ∧ G.Adj v u).card
  obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image Finset.univ cutVal
    ⟨∅, Finset.mem_univ ∅⟩
  have hA2 : G.IsMultiDominatingSet 2 (A : Set V) := by
    rw [isMultiDominatingSet_iff]
    intro u huA
    have hu : u ∉ A := by simpa using huA
    have hdeg_split : (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card +
        (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card = G.degree u := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset]
        tauto
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    have hcut_le : cutVal (insert u A) ≤ cutVal A := hAmax (insert u A) (Finset.mem_univ _)
    have hdiff : cutVal (insert u A) + (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card =
        cutVal A + (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card := by
      simp only [cutVal, Finset.sum_insert hu]
      have hother : ∑ v ∈ A, (Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj v w).card +
          (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card =
          ∑ v ∈ A, (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj v w).card := by
        have hstep : ∀ v ∈ A,
            (Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj v w).card +
              (if G.Adj u v then 1 else 0) =
            (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj v w).card := by
          intro v hvA
          by_cases huv : G.Adj u v
          · simp only [huv, ↓reduceIte]
            have hset : (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj v w) =
                insert u (Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj v w) := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
              refine ⟨fun ⟨hwA, hvw⟩ ↦ ?_, ?_⟩
              · by_cases hwu : w = u
                · exact Or.inl hwu
                · exact Or.inr ⟨⟨hwu, hwA⟩, hvw⟩
              · rintro (rfl | ⟨⟨_, hwA⟩, hvw⟩)
                · exact ⟨hu, huv.symm⟩
                · exact ⟨hwA, hvw⟩
            rw [hset, Finset.card_insert_of_notMem]
            simp
          · simp only [huv, ↓reduceIte, add_zero]
            congr 1; ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
            refine ⟨fun ⟨⟨_, hwA⟩, hvw⟩ ↦ ⟨hwA, hvw⟩, fun ⟨hwA, hvw⟩ ↦ ⟨⟨?_, hwA⟩, hvw⟩⟩
            rintro rfl
            exact huv hvw.symm
        have hsum_adj : ∑ v ∈ A, (if G.Adj u v then 1 else 0) =
            (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp
        calc ∑ v ∈ A, (Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj v w).card +
              (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card
            = ∑ v ∈ A, ((Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj v w).card +
                (if G.Adj u v then 1 else 0)) := by
              rw [Finset.sum_add_distrib, hsum_adj]
          _ = ∑ v ∈ A, (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj v w).card :=
              Finset.sum_congr rfl hstep
      have hhead : (Finset.univ.filter fun w ↦ w ∉ insert u A ∧ G.Adj u w).card =
          (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card := by
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        refine ⟨fun ⟨⟨_, hwA⟩, huw⟩ ↦ ⟨hwA, huw⟩, fun ⟨hwA, huw⟩ ↦ ⟨⟨?_, hwA⟩, huw⟩⟩
        rintro rfl
        exact G.irrefl huw
      omega
    have hdegu : 3 ≤ G.degree u := hδ.trans (G.minDegree_le_degree u)
    have hge2 : 2 ≤ (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card := by omega
    have hcoe : ((Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w : Finset V) : Set V) =
        G.neighborSet u ∩ (A : Set V) := by
      ext w; simp [and_comm]
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hcoe] at hge2
    exact hge2
  have hAc2 : G.IsMultiDominatingSet 2 ((Aᶜ : Finset V) : Set V) := by
    rw [isMultiDominatingSet_iff]
    intro u huAc
    have hu : u ∈ A := by
      by_contra hnot
      exact huAc (Finset.mem_coe.mpr (Finset.mem_compl.mpr hnot))
    have hdeg_split : (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card +
        (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card = G.degree u := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset]
        tauto
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    have hcut_le : cutVal (A.erase u) ≤ cutVal A := hAmax (A.erase u) (Finset.mem_univ _)
    have hins : insert u (A.erase u) = A := Finset.insert_erase hu
    have hnot : u ∉ A.erase u := Finset.notMem_erase u A
    have h1 : (Finset.univ.filter fun w ↦ w ∈ A.erase u ∧ G.Adj u w).card =
        (Finset.univ.filter fun w ↦ w ∈ A ∧ G.Adj u w).card := by
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hwA⟩, huw⟩ ↦ ⟨hwA, huw⟩, fun ⟨hwA, huw⟩ ↦ ⟨⟨?_, hwA⟩, huw⟩⟩
      rintro rfl
      exact G.irrefl huw
    have h2 : (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj u w).card =
        (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card := by
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and]
      refine ⟨fun ⟨hnotw, huw⟩ ↦ ⟨fun hwA ↦ hnotw (fun hwu ↦ G.irrefl (hwu ▸ huw)) hwA, huw⟩,
        fun ⟨hwA, huw⟩ ↦ ⟨fun _ hwA' ↦ hwA hwA', huw⟩⟩
    have hdiff : cutVal A + (Finset.univ.filter fun w ↦ w ∈ A.erase u ∧ G.Adj u w).card =
        cutVal (A.erase u) + (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj u w).card := by
      have hcut_ins : cutVal A =
          (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj u w).card +
            ∑ v ∈ A.erase u,
              (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w).card := by
        conv_lhs => rw [← hins]
        simp only [cutVal, Finset.sum_insert hnot]
      have hother : ∑ v ∈ A.erase u,
            (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w).card +
            (Finset.univ.filter fun w ↦ w ∈ A.erase u ∧ G.Adj u w).card =
          ∑ v ∈ A.erase u, (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj v w).card := by
        have hstep : ∀ v ∈ A.erase u,
            (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w).card +
              (if G.Adj u v then 1 else 0) =
            (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj v w).card := by
          intro v hvA
          by_cases huv : G.Adj u v
          · simp only [huv, ↓reduceIte]
            have hset : (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj v w) =
                insert u (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w) := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
              refine ⟨fun ⟨hwA, hvw⟩ ↦ ?_, ?_⟩
              · by_cases hwu : w = u
                · exact Or.inl hwu
                · exact Or.inr ⟨⟨hwu, hwA⟩, hvw⟩
              · rintro (rfl | ⟨⟨_, hwA⟩, hvw⟩)
                · exact ⟨hnot, huv.symm⟩
                · exact ⟨hwA, hvw⟩
            rw [hset, Finset.card_insert_of_notMem]
            simp
          · simp only [huv, ↓reduceIte, add_zero]
            congr 1; ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
            refine ⟨fun ⟨⟨_, hwA⟩, hvw⟩ ↦ ⟨hwA, hvw⟩, fun ⟨hwA, hvw⟩ ↦ ⟨⟨?_, hwA⟩, hvw⟩⟩
            rintro rfl
            exact huv hvw.symm
        have hsum_adj : ∑ v ∈ A.erase u, (if G.Adj u v then 1 else 0) =
            (Finset.univ.filter fun w ↦ w ∈ A.erase u ∧ G.Adj u w).card := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp
        calc ∑ v ∈ A.erase u,
              (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w).card +
              (Finset.univ.filter fun w ↦ w ∈ A.erase u ∧ G.Adj u w).card
            = ∑ v ∈ A.erase u,
                ((Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj v w).card +
                  (if G.Adj u v then 1 else 0)) := by
              rw [Finset.sum_add_distrib, hsum_adj]
          _ = ∑ v ∈ A.erase u, (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj v w).card :=
              Finset.sum_congr rfl hstep
      have hhead : (Finset.univ.filter fun w ↦ w ∉ insert u (A.erase u) ∧ G.Adj u w).card =
          (Finset.univ.filter fun w ↦ w ∉ A.erase u ∧ G.Adj u w).card := by
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        refine ⟨fun ⟨⟨_, hwA⟩, huw⟩ ↦ ⟨hwA, huw⟩, fun ⟨hwA, huw⟩ ↦ ⟨⟨?_, hwA⟩, huw⟩⟩
        rintro rfl
        exact G.irrefl huw
      rw [hcut_ins, hhead]
      dsimp only [cutVal]
      omega
    have hdegu : 3 ≤ G.degree u := hδ.trans (G.minDegree_le_degree u)
    have hge2 : 2 ≤ (Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w).card := by omega
    have hcoe : ((Finset.univ.filter fun w ↦ w ∉ A ∧ G.Adj u w : Finset V) : Set V) =
        G.neighborSet u ∩ ((Aᶜ : Finset V) : Set V) := by
      ext w; simp [and_comm]
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hcoe] at hge2
    exact hge2
  have hleA := G.multiDominationNumber_le_of_isMultiDominatingSet hA2
  have hleAc := G.multiDominationNumber_le_of_isMultiDominatingSet hAc2
  have hI2 := G.italianDominationNumber_le_multiDominationNumber_two
  have hcomp := Finset.card_add_card_compl A
  omega

end TreeAndDegreeBounds

end SimpleGraph
