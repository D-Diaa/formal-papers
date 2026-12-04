module

public import PaperLib.Combinatorics.Hypergraph.Uniform.Basic
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hypergraphs: Matchings, Transversals, LP Duality, Independent Sets, and Property B

This module develops matching theory, vertex covers (transversals), fractional relaxations with
linear-programming strong duality, independent sets, and 2-colorability (Property B) for
`r`-uniform hypergraphs `Combinatorics.UniformHypergraph V r`.

## Main declarations

- `Combinatorics.UniformHypergraph.IsMatching`, `Combinatorics.UniformHypergraph.matchingNumber`:
  hypergraph matchings and the matching number `ν(H)`.
- `Combinatorics.UniformHypergraph.IsTransversal`,
  `Combinatorics.UniformHypergraph.transversalNumber`: hypergraph transversals (vertex covers),
  the transversal number `τ(H)`, and the sharp bounds `ν(H) ≤ τ(H) ≤ r * ν(H)` (with sharpness
  witnesses attaining both endpoints for every `r ≥ 1`).
- `Combinatorics.UniformHypergraph.IsFractionalMatching`,
  `Combinatorics.UniformHypergraph.fractionalMatchingNumber`,
  `Combinatorics.UniformHypergraph.IsFractionalTransversal`,
  `Combinatorics.UniformHypergraph.fractionalTransversalNumber`: fractional relaxations with
  LP strong duality `ν*(H) = τ*(H)` and integrality gap `ν(H) ≤ ν*(H) = τ*(H) ≤ τ(H) ≤ r * τ*(H)`.
- `Combinatorics.UniformHypergraph.IsIndependent`,
  `Combinatorics.UniformHypergraph.independenceNumber`: independent sets and the Gallai identity
  `α(H) + τ(H) = |V|`.
- `Combinatorics.UniformHypergraph.HasPropertyB`,
  `Combinatorics.UniformHypergraph.edgeInterDegree`: 2-colorability (Property B) and edge
  intersection degrees.
- `Combinatorics.UniformHypergraph.erdos_propertyB_edge_bound`: Erdős's (1963) first-moment bound
  `r ≥ 1 ∧ |E(H)| < 2^{r - 1} → H.HasPropertyB`.
- `Combinatorics.UniformHypergraph.lovasz_local_propertyB_deg_bound`: symmetric Lovász Local
  Lemma bound showing `H.HasPropertyB` when every hyperedge intersects at most `2^{r - 1} / e - 1`
  other hyperedges.
-/

universe u

public section

namespace Combinatorics

namespace UniformHypergraph

variable {V : Type u} {r : ℕ}

/-! ### Matchings and Matching Number -/

/-- A set `M` of hyperedges of `H` is a *matching* if `M ⊆ H.edges` and the members of `M` are
pairwise disjoint. -/
def IsMatching (H : UniformHypergraph V r) (M : Set (Finset V)) : Prop :=
  M ⊆ H.edges ∧ M.Pairwise Disjoint

/-- Definitional unfolding of `IsMatching`. -/
lemma isMatching_def (H : UniformHypergraph V r) (M : Set (Finset V)) :
    H.IsMatching M = (M ⊆ H.edges ∧ M.Pairwise Disjoint) := by rfl

@[simp, grind =]
theorem isMatching_iff {H : UniformHypergraph V r} {M : Set (Finset V)} :
    H.IsMatching M ↔ M ⊆ H.edges ∧ M.Pairwise Disjoint := by rfl

/-- The empty edge set is a matching in every uniform hypergraph. -/
theorem isMatching_empty (H : UniformHypergraph V r) : H.IsMatching ∅ :=
  ⟨Set.empty_subset _, Set.pairwise_empty _⟩

/-- Any subset of a matching is a matching. -/
theorem IsMatching.subset {H : UniformHypergraph V r} {M₁ M₂ : Set (Finset V)}
    (hsub : M₁ ⊆ M₂) (hM : H.IsMatching M₂) : H.IsMatching M₁ :=
  ⟨hsub.trans hM.1, hM.2.mono hsub⟩

/-- A matching in a subhypergraph is a matching in the superhypergraph. -/
theorem IsMatching.mono {H₁ H₂ : UniformHypergraph V r} {M : Set (Finset V)}
    (hH : H₁ ≤ H₂) (hM : H₁.IsMatching M) : H₂.IsMatching M :=
  ⟨hM.1.trans hH, hM.2⟩

/-- The matching number `ν(H)` of a uniform hypergraph: the supremum of cardinalities of finite
matchings in `H`. -/
noncomputable def matchingNumber (H : UniformHypergraph V r) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Finset V), H.IsMatching (M : Set (Finset V)) ∧ M.card = k}

/-- Definitional unfolding of `matchingNumber`. -/
lemma matchingNumber_def (H : UniformHypergraph V r) :
    H.matchingNumber =
      sSup {k : ℕ | ∃ M : Finset (Finset V), H.IsMatching (M : Set (Finset V)) ∧ M.card = k} := by
  rfl

private lemma matchingCardSet_nonempty (H : UniformHypergraph V r) :
    {k : ℕ | ∃ M : Finset (Finset V), H.IsMatching (M : Set (Finset V)) ∧ M.card = k}.Nonempty :=
  ⟨0, ∅, by simp, rfl⟩

private lemma matchingCardSet_bddAbove [Finite V] (H : UniformHypergraph V r) :
    BddAbove
      {k : ℕ | ∃ M : Finset (Finset V), H.IsMatching (M : Set (Finset V)) ∧ M.card = k} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card (Finset V), ?_⟩
  rintro k ⟨M, _, rfl⟩
  exact M.card_le_univ

/-- Every finite matching in `H` has cardinality at most `H.matchingNumber` (for finite `V`). -/
theorem IsMatching.card_le_matchingNumber [Finite V] {H : UniformHypergraph V r}
    {M : Finset (Finset V)} (hM : H.IsMatching (M : Set (Finset V))) :
    M.card ≤ H.matchingNumber :=
  le_csSup (matchingCardSet_bddAbove H) ⟨M, hM, rfl⟩

/-- Every uniform hypergraph on a finite vertex type admits a matching attaining
`H.matchingNumber`. -/
theorem exists_isMatching_card_eq_matchingNumber [Finite V] (H : UniformHypergraph V r) :
    ∃ M : Finset (Finset V), H.IsMatching (M : Set (Finset V)) ∧ M.card = H.matchingNumber :=
  Nat.sSup_mem (matchingCardSet_nonempty H) (matchingCardSet_bddAbove H)

/-- Monotonicity of `matchingNumber` with respect to the subhypergraph order. -/
theorem matchingNumber_mono [Finite V] {H₁ H₂ : UniformHypergraph V r} (h : H₁ ≤ H₂) :
    H₁.matchingNumber ≤ H₂.matchingNumber := by
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber H₁
  rw [← hcard]
  exact (hM.mono h).card_le_matchingNumber

@[simp]
theorem matchingNumber_bot : (⊥ : UniformHypergraph V r).matchingNumber = 0 := by
  have hS :
      {k : ℕ | ∃ M : Finset (Finset V),
        (⊥ : UniformHypergraph V r).IsMatching (M : Set (Finset V)) ∧ M.card = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨M, hM, rfl⟩
      have hMempty : M = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        exact hM.1 he
      simp [hMempty]
    · rintro rfl
      exact ⟨∅, by simp, rfl⟩
  rw [matchingNumber, hS, csSup_singleton]

/-- In any `r`-uniform hypergraph on `V`, `r * ν(H) ≤ |V|`. -/
theorem mul_matchingNumber_le_card [Fintype V] (H : UniformHypergraph V r) :
    r * H.matchingNumber ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber H
  have hdisj : (M : Set (Finset V)).PairwiseDisjoint id := hM.2
  have hcard_biUnion : (M.biUnion id).card = r * M.card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ e ∈ M, (id e).card = r := fun e he ↦ H.edge_card (hM.1 he)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard, ← hcard_biUnion]
  exact Finset.card_le_univ _

/-- The matching number is at most the total number of hyperedges. -/
theorem matchingNumber_le_card_edgeFinset [Fintype V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.matchingNumber ≤ H.edgeFinset.card := by
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber H
  rw [← hcard]
  refine Finset.card_le_card fun e he ↦ (mem_edgeFinset_iff H).mpr (hM.1 he)

/-! ### Transversals (Vertex Covers) and Sharp Bounds `ν(H) ≤ τ(H) ≤ r * ν(H)` -/

/-- A vertex set `T : Set V` is a *transversal* (or *vertex cover*) of `H` if every hyperedge of
`H` contains at least one vertex of `T`. -/
def IsTransversal (H : UniformHypergraph V r) (T : Set V) : Prop :=
  ∀ ⦃e : Finset V⦄, e ∈ H.edges → (T ∩ (e : Set V)).Nonempty

/-- Definitional unfolding of `IsTransversal`. -/
lemma isTransversal_def (H : UniformHypergraph V r) (T : Set V) :
    H.IsTransversal T = ∀ ⦃e : Finset V⦄, e ∈ H.edges → (T ∩ (e : Set V)).Nonempty := by rfl

@[simp, grind =]
theorem isTransversal_iff {H : UniformHypergraph V r} {T : Set V} :
    H.IsTransversal T ↔ ∀ ⦃e : Finset V⦄, e ∈ H.edges → ∃ v ∈ e, v ∈ T := by
  constructor
  · intro h e he
    obtain ⟨v, hvT, hve⟩ := h he
    exact ⟨v, hve, hvT⟩
  · intro h e he
    obtain ⟨v, hve, hvT⟩ := h he
    exact ⟨v, hvT, hve⟩

/-- Any superset of a transversal is a transversal. -/
theorem IsTransversal.mono_set {H : UniformHypergraph V r} {T₁ T₂ : Set V}
    (hsub : T₁ ⊆ T₂) (hT : H.IsTransversal T₁) : H.IsTransversal T₂ :=
  fun _ he ↦ (hT he).mono (Set.inter_subset_inter_left _ hsub)

/-- A transversal of a superhypergraph is a transversal of every subhypergraph. -/
theorem IsTransversal.anti {H₁ H₂ : UniformHypergraph V r} {T : Set V}
    (hH : H₁ ≤ H₂) (hT : H₂.IsTransversal T) : H₁.IsTransversal T :=
  fun _ he ↦ hT (hH he)

/-- Whenever `1 ≤ r`, the full vertex set `Set.univ` is a transversal of `H`. -/
theorem isTransversal_univ (H : UniformHypergraph V r) (hr : 1 ≤ r) :
    H.IsTransversal Set.univ := by
  intro e he
  have hpos : 0 < e.card := by rw [H.edge_card he]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, Set.mem_univ v, hv⟩

/-- The transversal number `τ(H)` of a uniform hypergraph: the infimum of cardinalities of finite
transversals of `H`. -/
noncomputable def transversalNumber (H : UniformHypergraph V r) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, H.IsTransversal (T : Set V) ∧ T.card = k}

/-- Definitional unfolding of `transversalNumber`. -/
lemma transversalNumber_def (H : UniformHypergraph V r) :
    H.transversalNumber =
      sInf {k : ℕ | ∃ T : Finset V, H.IsTransversal (T : Set V) ∧ T.card = k} := by rfl

/-- Every finite transversal of `H` has cardinality at least `H.transversalNumber`. -/
theorem IsTransversal.transversalNumber_le {H : UniformHypergraph V r}
    {T : Finset V} (hT : H.IsTransversal (T : Set V)) :
    H.transversalNumber ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- Whenever `1 ≤ r`, every uniform hypergraph on a finite vertex type admits a transversal
attaining `H.transversalNumber`. -/
theorem exists_isTransversal_card_eq_transversalNumber [Finite V] (H : UniformHypergraph V r)
    (hr : 1 ≤ r) :
    ∃ T : Finset V, H.IsTransversal (T : Set V) ∧ T.card = H.transversalNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ T : Finset V, H.IsTransversal (T : Set V) ∧ T.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using isTransversal_univ H hr, Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Monotonicity of `transversalNumber` with respect to the subhypergraph order when `1 ≤ r`. -/
theorem transversalNumber_mono [Finite V] {H₁ H₂ : UniformHypergraph V r} (hr : 1 ≤ r)
    (h : H₁ ≤ H₂) :
    H₁.transversalNumber ≤ H₂.transversalNumber := by
  obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq_transversalNumber H₂ hr
  rw [← hcard]
  exact (hT.anti h).transversalNumber_le

@[simp]
theorem transversalNumber_bot : (⊥ : UniformHypergraph V r).transversalNumber = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hT : (⊥ : UniformHypergraph V r).IsTransversal ((∅ : Finset V) : Set V) :=
    fun _ he ↦ he.elim
  simpa using hT.transversalNumber_le

/-- Weak matching–transversal duality: for every `r`-uniform hypergraph with `1 ≤ r`,
`ν(H) ≤ τ(H)`. -/
theorem matchingNumber_le_transversalNumber [Finite V] (H : UniformHypergraph V r) (hr : 1 ≤ r) :
    H.matchingNumber ≤ H.transversalNumber := by
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_card_eq_matchingNumber H
  obtain ⟨T, hT, hTcard⟩ := exists_isTransversal_card_eq_transversalNumber H hr
  rw [← hMcard, ← hTcard]
  have hpick : ∀ e : M, ∃ v : T, v.1 ∈ e.1 := fun ⟨e, he⟩ ↦ by
    obtain ⟨v, hve, hvT⟩ := isTransversal_iff.mp hT (hM.1 he)
    exact ⟨⟨v, hvT⟩, hve⟩
  let φ : M → T := fun e ↦ (hpick e).choose
  have hinj : Function.Injective φ := by
    intro e₁ e₂ hEq
    by_contra hne
    have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdisj : Disjoint e₁.1 e₂.1 := hM.2 e₁.2 e₂.2 hne_val
    have hv₁ : (φ e₁).1 ∈ e₁.1 := (hpick e₁).choose_spec
    have hv₂ : (φ e₁).1 ∈ e₂.1 := hEq ▸ (hpick e₂).choose_spec
    exact Finset.disjoint_left.mp hdisj hv₁ hv₂
  calc M.card = Fintype.card M := (Fintype.card_coe M).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_injective φ hinj
    _ = T.card := Fintype.card_coe T

/-- Greedy covering bound: for every `r`-uniform hypergraph with `1 ≤ r`,
`τ(H) ≤ r * ν(H)`. -/
theorem transversalNumber_le_mul_matchingNumber [Finite V] (H : UniformHypergraph V r)
    (hr : 1 ≤ r) :
    H.transversalNumber ≤ r * H.matchingNumber := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_card_eq_matchingNumber H
  let T : Finset V := M.biUnion id
  have hT : H.IsTransversal (T : Set V) := by
    rw [isTransversal_iff]
    intro e he
    by_contra hnone
    push Not at hnone
    have he_notMem : e ∉ M := by
      intro heM
      have hpos : 0 < e.card := by rw [H.edge_card he]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hvT : v ∈ T := Finset.mem_biUnion.mpr ⟨e, heM, hv⟩
      exact hnone v hv hvT
    have hM' : H.IsMatching ((insert e M : Finset (Finset V)) : Set (Finset V)) := by
      refine ⟨?_, ?_⟩
      · intro f hf
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hf
        rcases hf with rfl | hfM
        · exact he
        · exact hM.1 hfM
      · intro f₁ hf₁ f₂ hf₂ hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hf₁ hf₂
        have hdisj_e : ∀ g ∈ M, Disjoint e g := fun g hg ↦
          Finset.disjoint_left.mpr fun v hve hvg ↦
            hnone v hve (Finset.mem_biUnion.mpr ⟨g, hg, hvg⟩)
        rcases hf₁ with rfl | hf₁ <;> rcases hf₂ with rfl | hf₂
        · exact absurd rfl hne
        · exact hdisj_e f₂ hf₂
        · exact (hdisj_e f₁ hf₁).symm
        · exact hM.2 hf₁ hf₂ hne
    have hle := hM'.card_le_matchingNumber
    rw [Finset.card_insert_of_notMem he_notMem, hMcard] at hle
    omega
  calc H.transversalNumber
      ≤ T.card := hT.transversalNumber_le
    _ ≤ ∑ e ∈ M, (id e).card := Finset.card_biUnion_le
    _ = r * M.card := by
        have hterm : ∀ e ∈ M, (id e).card = r := fun e he ↦ H.edge_card (hM.1 he)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = r * H.matchingNumber := by rw [hMcard]

/-- Sharpness of `τ(H) ≤ r * ν(H)` for every `r ≥ 1`: the complete `r`-uniform hypergraph on
`2r - 1` vertices has matching number `1`. -/
theorem matchingNumber_top_two_mul_sub_one (hr : 1 ≤ r) :
    (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber = 1 := by
  have hle : (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber ≤ 1 := by
    have hmul := mul_matchingNumber_le_card (⊤ : UniformHypergraph (Fin (2 * r - 1)) r)
    rw [Fintype.card_fin] at hmul
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber := hgt
    have hprod : 2 * r ≤ r * (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber := by
      calc 2 * r = r * 2 := Nat.mul_comm 2 r
        _ ≤ r * (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber :=
          Nat.mul_le_mul_left r h2
    omega
  have hge : 1 ≤ (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).matchingNumber := by
    let e : Finset (Fin (2 * r - 1)) :=
      (Finset.univ : Finset (Fin r)).map
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
    have he : e ∈ (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).edges := by
      rw [mem_edges_top]
      simp [e]
    have hM : (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).IsMatching
        (({e} : Finset (Finset (Fin (2 * r - 1)))) : Set (Finset (Fin (2 * r - 1)))) := by
      refine ⟨?_, by simp⟩
      intro f hf
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hf
      exact hf ▸ he
    simpa using hM.card_le_matchingNumber
  omega

/-- Sharpness of `τ(H) ≤ r * ν(H)` for every `r ≥ 1`: the complete `r`-uniform hypergraph on
`2r - 1` vertices has transversal number `r = r * ν(H)`. -/
theorem transversalNumber_top_two_mul_sub_one (hr : 1 ≤ r) :
    (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).transversalNumber = r := by
  have hle : (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).transversalNumber ≤ r := by
    have h := transversalNumber_le_mul_matchingNumber
      (⊤ : UniformHypergraph (Fin (2 * r - 1)) r) hr
    rw [matchingNumber_top_two_mul_sub_one hr, mul_one] at h
    exact h
  have hge : r ≤ (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).transversalNumber := by
    obtain ⟨T, hT, hTcard⟩ := exists_isTransversal_card_eq_transversalNumber
      (⊤ : UniformHypergraph (Fin (2 * r - 1)) r) hr
    rw [← hTcard]
    by_contra hlt
    push Not at hlt
    have hcompl_card : r ≤ Tᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq hcompl_card
    have he : e ∈ (⊤ : UniformHypergraph (Fin (2 * r - 1)) r).edges := hecard
    obtain ⟨v, hve, hvT⟩ := isTransversal_iff.mp hT he
    have hvC : v ∈ Tᶜ := hesub hve
    exact (Finset.mem_compl.mp hvC) hvT
  omega

/-! ### Fractional Matchings, Fractional Transversals, and LP Strong Duality -/

/-- A function `w : Finset V → ℝ` is a *fractional matching* of `H` if it is nonnegative, vanishes
outside `H.edges`, and assigns total weight at most `1` to the edges incident to each vertex. -/
def IsFractionalMatching [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (w : Finset V → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ H.edges → w e = 0) ∧
    ∀ v : V, ∑ e ∈ H.edgeFinset.filter (v ∈ ·), w e ≤ 1

/-- Definitional unfolding of `IsFractionalMatching`. -/
lemma isFractionalMatching_def [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (w : Finset V → ℝ) :
    H.IsFractionalMatching w =
      ((∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ H.edges → w e = 0) ∧
        ∀ v : V, ∑ e ∈ H.edgeFinset.filter (v ∈ ·), w e ≤ 1) := by rfl

@[simp, grind =]
theorem isFractionalMatching_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph V r}
    [DecidablePred (· ∈ H.edges)] {w : Finset V → ℝ} :
    H.IsFractionalMatching w ↔
      (∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ H.edges → w e = 0) ∧
        ∀ v : V, ∑ e ∈ H.edgeFinset.filter (v ∈ ·), w e ≤ 1 := by rfl

/-- The zero weight function is a fractional matching in every uniform hypergraph. -/
theorem zero_isFractionalMatching [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.IsFractionalMatching 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ ?_⟩
  simp

/-- A vertex weight function `w : V → ℝ` is a *fractional transversal* (fractional vertex cover)
of `H` if it is nonnegative and sums to at least `1` on every hyperedge of `H`. -/
def IsFractionalTransversal (H : UniformHypergraph V r) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ ⦃e : Finset V⦄, e ∈ H.edges → 1 ≤ ∑ v ∈ e, w v

/-- Definitional unfolding of `IsFractionalTransversal`. -/
lemma isFractionalTransversal_def (H : UniformHypergraph V r) (w : V → ℝ) :
    H.IsFractionalTransversal w =
      ((∀ v, 0 ≤ w v) ∧ ∀ ⦃e : Finset V⦄, e ∈ H.edges → 1 ≤ ∑ v ∈ e, w v) := by rfl

@[simp, grind =]
theorem isFractionalTransversal_iff {H : UniformHypergraph V r} {w : V → ℝ} :
    H.IsFractionalTransversal w ↔
      (∀ v, 0 ≤ w v) ∧ ∀ ⦃e : Finset V⦄, e ∈ H.edges → 1 ≤ ∑ v ∈ e, w v := by rfl

/-- The constant-`1` function is a fractional transversal whenever `1 ≤ r`. -/
theorem one_isFractionalTransversal (H : UniformHypergraph V r) (hr : 1 ≤ r) :
    H.IsFractionalTransversal (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun e he ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, H.edge_card he]
  exact_mod_cast hr

/-- The fractional matching number `ν*(H)` of a uniform hypergraph on a finite vertex type `V`. -/
noncomputable def fractionalMatchingNumber [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] : ℝ :=
  sSup {c : ℝ | ∃ w : Finset V → ℝ, H.IsFractionalMatching w ∧ ∑ e ∈ H.edgeFinset, w e = c}

/-- Definitional unfolding of `fractionalMatchingNumber`. -/
lemma fractionalMatchingNumber_def [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.fractionalMatchingNumber =
      sSup {c : ℝ | ∃ w : Finset V → ℝ, H.IsFractionalMatching w ∧
        ∑ e ∈ H.edgeFinset, w e = c} := by rfl

/-- The fractional transversal number `τ*(H)` of a uniform hypergraph on a finite vertex type
`V`. -/
noncomputable def fractionalTransversalNumber [Fintype V] (H : UniformHypergraph V r) : ℝ :=
  sInf {c : ℝ | ∃ w : V → ℝ, H.IsFractionalTransversal w ∧ ∑ v : V, w v = c}

/-- Definitional unfolding of `fractionalTransversalNumber`. -/
lemma fractionalTransversalNumber_def [Fintype V] (H : UniformHypergraph V r) :
    H.fractionalTransversalNumber =
      sInf {c : ℝ | ∃ w : V → ℝ, H.IsFractionalTransversal w ∧ ∑ v : V, w v = c} := by rfl

/-- Weak LP duality: the total weight of any fractional matching is at most the total weight of any
fractional transversal. -/
theorem IsFractionalMatching.sum_le_sum_of_isFractionalTransversal [Fintype V] [DecidableEq V]
    {H : UniformHypergraph V r} [DecidablePred (· ∈ H.edges)]
    {w : Finset V → ℝ} {y : V → ℝ}
    (hw : H.IsFractionalMatching w) (hy : H.IsFractionalTransversal y) :
    ∑ e ∈ H.edgeFinset, w e ≤ ∑ v : V, y v := by
  calc ∑ e ∈ H.edgeFinset, w e
      ≤ ∑ e ∈ H.edgeFinset, w e * (∑ v ∈ e, y v) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have h1 : 1 ≤ ∑ v ∈ e, y v := hy.2 ((mem_edgeFinset_iff H).mp he)
        calc w e = w e * 1 := (mul_one _).symm
          _ ≤ w e * (∑ v ∈ e, y v) := mul_le_mul_of_nonneg_left h1 (hw.1 e)
    _ = ∑ e ∈ H.edgeFinset, ∑ v : V, if v ∈ e then w e * y v else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset V).filter (· ∈ e) = e := by
          ext v; simp
        rw [hfilt]
    _ = ∑ v : V, ∑ e ∈ H.edgeFinset, if v ∈ e then w e * y v else 0 := Finset.sum_comm
    _ = ∑ v : V, (∑ e ∈ H.edgeFinset.filter (v ∈ ·), w e) * y v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
    _ ≤ ∑ v : V, 1 * y v := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hw.2.2 v) (hy.1 v)
    _ = ∑ v : V, y v := by simp

/-- Every fractional matching has total weight at most `ν*(H)` (when `1 ≤ r`). -/
theorem IsFractionalMatching.sum_le_fractionalMatchingNumber [Fintype V] [DecidableEq V]
    {H : UniformHypergraph V r} [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r)
    {w : Finset V → ℝ} (hw : H.IsFractionalMatching w) :
    ∑ e ∈ H.edgeFinset, w e ≤ H.fractionalMatchingNumber := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  refine ⟨∑ _v : V, (1 : ℝ), ?_⟩
  rintro c ⟨w', hw', rfl⟩
  exact hw'.sum_le_sum_of_isFractionalTransversal (one_isFractionalTransversal H hr)

/-- Every fractional transversal has total weight at least `τ*(H)`. -/
theorem IsFractionalTransversal.fractionalTransversalNumber_le_sum [Fintype V]
    {H : UniformHypergraph V r} {y : V → ℝ} (hy : H.IsFractionalTransversal y) :
    H.fractionalTransversalNumber ≤ ∑ v : V, y v := by
  refine csInf_le ?_ ⟨y, hy, rfl⟩
  refine ⟨0, ?_⟩
  rintro c ⟨y', hy', rfl⟩
  exact Finset.sum_nonneg fun v _ ↦ hy'.1 v

/-- LP strong duality attainment for uniform hypergraphs (`1 ≤ r`): there exist an optimal
fractional matching `w` and an optimal fractional transversal `y` whose total weights both equal
`ν*(H) = τ*(H)`. -/
theorem exists_optimal_fractionalMatching_and_fractionalTransversal [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r) :
    ∃ (w : Finset V → ℝ) (y : V → ℝ),
      H.IsFractionalMatching w ∧
      H.IsFractionalTransversal y ∧
      ∑ e ∈ H.edgeFinset, w e = H.fractionalMatchingNumber ∧
      ∑ v : V, y v = H.fractionalTransversalNumber ∧
      H.fractionalMatchingNumber = H.fractionalTransversalNumber := by
  let A : Matrix H.edgeFinset V ℝ := Matrix.of fun e v ↦ if v ∈ e.1 then (1 : ℝ) else 0
  let b : H.edgeFinset → ℝ := fun _ ↦ 1
  let c : V → ℝ := fun _ ↦ 1
  have hmulVec_eq : ∀ (x : V → ℝ) (e : H.edgeFinset), A.mulVec x e = ∑ v ∈ e.1, x v := by
    intro x e
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  have htranspose_mulVec_eq :
      ∀ (z : H.edgeFinset → ℝ) (v : V),
        A.transpose.mulVec z v = ∑ e ∈ H.edgeFinset.filter (v ∈ ·),
          (if he : e ∈ H.edgeFinset then z ⟨e, he⟩ else 0) := by
    intro z v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_attach (s := H.edgeFinset.filter (v ∈ ·))]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun e he ↦ ⟨e.1, Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
      (fun e _ ↦ by
        have he := Finset.mem_filter.mp e.2
        exact ⟨⟨e.1, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩)
      (fun e _ ↦ by simp [e.2])
  have hP : ∃ x : V → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x := by
    refine ⟨fun _ ↦ 1, ?_, fun _ ↦ zero_le_one⟩
    intro e
    rw [hmulVec_eq]
    have hcard : e.1.card = r := H.edge_card ((mem_edgeFinset_iff H).mp e.2)
    simp only [b, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    exact_mod_cast hr
  have hD : ∃ z : H.edgeFinset → ℝ, LinearProgramming.IsIneqDualFeasible A c z := by
    refine ⟨fun _ ↦ 0, fun v ↦ ?_, fun _ ↦ le_rfl⟩
    simp [c, Matrix.mulVec, dotProduct]
  obtain ⟨y, z, hyOpt, hzOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  let w : Finset V → ℝ := fun e ↦ if he : e ∈ H.edgeFinset then z ⟨e, he⟩ else 0
  have hw_feas : H.IsFractionalMatching w := by
    refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun v ↦ ?_⟩
    · simp only [w]
      split_ifs with he
      · exact hzOpt.1.2 ⟨e, he⟩
      · exact le_rfl
    · simp only [w, mem_edgeFinset_iff, he, dite_false]
    · have hv := hzOpt.1.1 v
      rw [htranspose_mulVec_eq z v] at hv
      exact hv
  have hy_feas : H.IsFractionalTransversal y := by
    refine ⟨hyOpt.1.2, fun e he ↦ ?_⟩
    have he' : e ∈ H.edgeFinset := (mem_edgeFinset_iff H).mpr he
    have h1 := hyOpt.1.1 ⟨e, he'⟩
    rwa [hmulVec_eq] at h1
  have hsum_eq : ∑ e ∈ H.edgeFinset, w e = ∑ v : V, y v := by
    have hb : dotProduct b z = ∑ e ∈ H.edgeFinset, w e := by
      simp only [dotProduct, b, one_mul, w]
      rw [← Finset.sum_attach (s := H.edgeFinset)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [e.2]
    have hc : dotProduct c y = ∑ v : V, y v := by
      simp [dotProduct, c]
    rw [← hb, ← hEq, hc]
  have hle_nu : ∑ e ∈ H.edgeFinset, w e ≤ H.fractionalMatchingNumber :=
    hw_feas.sum_le_fractionalMatchingNumber hr
  have htau_le : H.fractionalTransversalNumber ≤ ∑ v : V, y v :=
    hy_feas.fractionalTransversalNumber_le_sum
  have hnu_le_tau : H.fractionalMatchingNumber ≤ H.fractionalTransversalNumber := by
    refine csSup_le ⟨0, 0, zero_isFractionalMatching H, by simp⟩ ?_
    rintro c ⟨w', hw', rfl⟩
    refine le_csInf ⟨∑ _v : V, (1 : ℝ), fun _ ↦ 1, one_isFractionalTransversal H hr, rfl⟩ ?_
    rintro d ⟨y', hy', rfl⟩
    exact hw'.sum_le_sum_of_isFractionalTransversal hy'
  refine ⟨w, y, hw_feas, hy_feas, ?_, ?_, ?_⟩ <;> linarith

/-- LP strong duality for uniform hypergraphs (`1 ≤ r`): `ν*(H) = τ*(H)`. -/
theorem fractionalMatchingNumber_eq_fractionalTransversalNumber [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r) :
    H.fractionalMatchingNumber = H.fractionalTransversalNumber := by
  obtain ⟨_, _, _, _, _, _, hEq⟩ :=
    exists_optimal_fractionalMatching_and_fractionalTransversal H hr
  exact hEq

/-- Every integral matching yields a `0`-`1` fractional matching, so `ν(H) ≤ ν*(H)`
(for `1 ≤ r`). -/
theorem matchingNumber_le_fractionalMatchingNumber [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r) :
    (H.matchingNumber : ℝ) ≤ H.fractionalMatchingNumber := by
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_card_eq_matchingNumber H
  let w : Finset V → ℝ := fun e ↦ if e ∈ M then 1 else 0
  have hw : H.IsFractionalMatching w := by
    refine ⟨fun e ↦ by simp only [w]; split_ifs <;> norm_num,
      fun e he ↦ by simp only [w, ite_eq_right_iff]; intro heM; exact absurd (hM.1 heM) he,
      fun v ↦ ?_⟩
    have hsum : ∑ e ∈ H.edgeFinset.filter (v ∈ ·), w e =
        ((H.edgeFinset.filter (v ∈ ·)).filter (· ∈ M)).card := by
      simp only [w, Finset.sum_boole]
    rw [hsum]
    have hle1 : ((H.edgeFinset.filter (v ∈ ·)).filter (· ∈ M)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      simp only [Finset.mem_filter] at he₁ he₂
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 he₁.2 he₂.2 hne) he₁.1.2 he₂.1.2
    exact_mod_cast hle1
  have hsumM : ∑ e ∈ H.edgeFinset, w e = (M.card : ℝ) := by
    simp only [w, Finset.sum_boole]
    have hfilt : H.edgeFinset.filter (· ∈ M) = M := by
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM.1 h, h⟩⟩
    rw [hfilt]
  rw [← hMcard, ← hsumM]
  exact hw.sum_le_fractionalMatchingNumber hr

/-- Every integral transversal yields a `0`-`1` fractional transversal, so `τ*(H) ≤ τ(H)`
(for `1 ≤ r`). -/
theorem fractionalTransversalNumber_le_transversalNumber [Fintype V]
    (H : UniformHypergraph V r) (hr : 1 ≤ r) :
    H.fractionalTransversalNumber ≤ (H.transversalNumber : ℝ) := by
  classical
  obtain ⟨T, hT, hTcard⟩ := exists_isTransversal_card_eq_transversalNumber H hr
  let y : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
  have hy : H.IsFractionalTransversal y := by
    refine ⟨fun v ↦ by simp only [y]; split_ifs <;> norm_num, fun e he ↦ ?_⟩
    obtain ⟨v, hve, hvT⟩ := isTransversal_iff.mp hT he
    calc (1 : ℝ) = y v := by simp [y, Finset.mem_coe.mp hvT]
      _ ≤ ∑ u ∈ e, y u := Finset.single_le_sum (fun u _ ↦ by simp only [y]; split_ifs <;> norm_num)
          hve
  have hsumT : ∑ v : V, y v = (T.card : ℝ) := by
    simp [y]
  rw [← hTcard, ← hsumT]
  exact hy.fractionalTransversalNumber_le_sum

/-- Threshold rounding bound for `r`-uniform hypergraphs (`1 ≤ r`): `τ(H) ≤ r * τ*(H)`. -/
theorem transversalNumber_le_mul_fractionalTransversalNumber [Fintype V]
    (H : UniformHypergraph V r) (hr : 1 ≤ r) :
    (H.transversalNumber : ℝ) ≤ (r : ℝ) * H.fractionalTransversalNumber := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_all :
      ∀ c ∈ {c : ℝ | ∃ w : V → ℝ, H.IsFractionalTransversal w ∧ ∑ v : V, w v = c},
        (H.transversalNumber : ℝ) / (r : ℝ) ≤ c := by
    rintro c ⟨w, hw, rfl⟩
    let T : Finset V := Finset.univ.filter fun v : V ↦ 1 / (r : ℝ) ≤ w v
    have hT : H.IsTransversal (T : Set V) := by
      rw [isTransversal_iff]
      intro e he
      by_contra hnone
      push Not at hnone
      have hlt : ∑ v ∈ e, w v < ∑ _v ∈ e, (1 / (r : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty ?_ fun v hv ↦ ?_
        · exact Finset.card_pos.mp (by rw [H.edge_card he]; omega)
        · have hvnot : v ∉ T := hnone v hv
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvnot
          exact hvnot
      have hrhs : ∑ _v ∈ e, (1 / (r : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, H.edge_card he, mul_one_div_cancel hr_pos.ne']
      have h1 := hw.2 he
      linarith
    have hTcard : (H.transversalNumber : ℝ) ≤ (T.card : ℝ) :=
      Nat.cast_le.mpr hT.transversalNumber_le
    have hsumT : (T.card : ℝ) * (1 / (r : ℝ)) ≤ ∑ v : V, w v := by
      calc (T.card : ℝ) * (1 / (r : ℝ))
          = ∑ _v ∈ T, (1 / (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T, w v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : V, w v :=
            Finset.sum_le_univ_sum_of_nonneg hw.1
    calc (H.transversalNumber : ℝ) / (r : ℝ)
        ≤ (T.card : ℝ) / (r : ℝ) := div_le_div_of_nonneg_right hTcard hr_pos.le
      _ = (T.card : ℝ) * (1 / (r : ℝ)) := by rw [mul_one_div]
      _ ≤ ∑ v : V, w v := hsumT
  have hdiv : (H.transversalNumber : ℝ) / (r : ℝ) ≤ H.fractionalTransversalNumber :=
    le_csInf ⟨∑ _v : V, (1 : ℝ), fun _ ↦ 1, one_isFractionalTransversal H hr, rfl⟩ hle_all
  exact (div_le_iff₀ hr_pos).mp hdiv |>.trans_eq (mul_comm _ _)

/-! ### Independent Sets and Gallai Identity -/

/-- A vertex set `I : Set V` is *independent* in `H` if it contains no hyperedge of `H`. -/
def IsIndependent (H : UniformHypergraph V r) (I : Set V) : Prop :=
  ∀ ⦃e : Finset V⦄, e ∈ H.edges → ¬ ((e : Set V) ⊆ I)

/-- Definitional unfolding of `IsIndependent`. -/
lemma isIndependent_def (H : UniformHypergraph V r) (I : Set V) :
    H.IsIndependent I = ∀ ⦃e : Finset V⦄, e ∈ H.edges → ¬ ((e : Set V) ⊆ I) := by rfl

@[simp, grind =]
theorem isIndependent_iff {H : UniformHypergraph V r} {I : Set V} :
    H.IsIndependent I ↔ ∀ ⦃e : Finset V⦄, e ∈ H.edges → ¬ ((e : Set V) ⊆ I) := by rfl

/-- Any subset of an independent set is independent. -/
theorem IsIndependent.subset {H : UniformHypergraph V r} {I₁ I₂ : Set V}
    (hsub : I₁ ⊆ I₂) (hI : H.IsIndependent I₂) : H.IsIndependent I₁ :=
  fun _ he hsub' ↦ hI he (hsub'.trans hsub)

/-- Complement duality: `I` is independent in `H` if and only if `Iᶜ` is a transversal of `H`. -/
theorem isIndependent_iff_isTransversal_compl {H : UniformHypergraph V r} {I : Set V} :
    H.IsIndependent I ↔ H.IsTransversal Iᶜ := by
  rw [isIndependent_iff, isTransversal_iff]
  constructor
  · intro h e he
    by_contra hnone
    push Not at hnone
    exact h he fun v hv ↦ by
      by_contra hvI
      exact hnone v hv hvI
  · intro h e he hsub
    obtain ⟨v, hve, hvC⟩ := h he
    exact hvC (hsub hve)

/-- The independence number `α(H)` of a uniform hypergraph: the supremum of cardinalities of
finite independent vertex sets of `H`. -/
noncomputable def independenceNumber (H : UniformHypergraph V r) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, H.IsIndependent (I : Set V) ∧ I.card = k}

/-- Definitional unfolding of `independenceNumber`. -/
lemma independenceNumber_def (H : UniformHypergraph V r) :
    H.independenceNumber =
      sSup {k : ℕ | ∃ I : Finset V, H.IsIndependent (I : Set V) ∧ I.card = k} := by rfl

private lemma indepCardSet_bddAbove [Finite V] (H : UniformHypergraph V r) :
    BddAbove {k : ℕ | ∃ I : Finset V, H.IsIndependent (I : Set V) ∧ I.card = k} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨I, _, rfl⟩
  exact I.card_le_univ

/-- Every finite independent set of `H` has cardinality at most `H.independenceNumber`
(for finite `V`). -/
theorem IsIndependent.card_le_independenceNumber [Finite V] {H : UniformHypergraph V r}
    {I : Finset V} (hI : H.IsIndependent (I : Set V)) :
    I.card ≤ H.independenceNumber :=
  le_csSup (indepCardSet_bddAbove H) ⟨I, hI, rfl⟩

/-- Whenever `1 ≤ r`, every uniform hypergraph on a finite vertex type admits an independent set
attaining `H.independenceNumber`. -/
theorem exists_isIndependent_card_eq_independenceNumber [Finite V] (H : UniformHypergraph V r)
    (hr : 1 ≤ r) :
    ∃ I : Finset V, H.IsIndependent (I : Set V) ∧ I.card = H.independenceNumber := by
  have hne : {k : ℕ | ∃ I : Finset V, H.IsIndependent (I : Set V) ∧ I.card = k}.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    intro e he hsub
    have hpos : 0 < e.card := by rw [H.edge_card he]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact Set.notMem_empty v (by simpa using hsub hv)
  exact Nat.sSup_mem hne (indepCardSet_bddAbove H)

/-- Gallai-type identity for uniform hypergraphs (`1 ≤ r`): `α(H) + τ(H) = |V|`. -/
theorem independenceNumber_add_transversalNumber [Fintype V] (H : UniformHypergraph V r)
    (hr : 1 ≤ r) :
    H.independenceNumber + H.transversalNumber = Fintype.card V := by
  classical
  obtain ⟨I, hI, hIcard⟩ := exists_isIndependent_card_eq_independenceNumber H hr
  obtain ⟨T, hT, hTcard⟩ := exists_isTransversal_card_eq_transversalNumber H hr
  have hI_compl_T : H.IsTransversal ((Iᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl]
    exact isIndependent_iff_isTransversal_compl.mp hI
  have hT_compl_I : H.IsIndependent ((Tᶜ : Finset V) : Set V) := by
    rw [isIndependent_iff_isTransversal_compl, Finset.coe_compl, compl_compl]
    exact hT
  have hle1 : H.transversalNumber ≤ Iᶜ.card := hI_compl_T.transversalNumber_le
  have hle2 : Tᶜ.card ≤ H.independenceNumber := hT_compl_I.card_le_independenceNumber
  have hI_sum : I.card + Iᶜ.card = Fintype.card V := by
    rw [Finset.card_compl]
    exact Nat.add_sub_of_le I.card_le_univ
  have hT_sum : T.card + Tᶜ.card = Fintype.card V := by
    rw [Finset.card_compl]
    exact Nat.add_sub_of_le T.card_le_univ
  omega

/-! ### 2-Colorability (Property B), Erdős (1963), and Symmetric Lovász Local Lemma -/

/-- A `2`-coloring `c : V → Bool` is *proper* for `H` if no hyperedge of `H` is monochromatic. -/
def IsProperTwoColoring (H : UniformHypergraph V r) (c : V → Bool) : Prop :=
  ∀ ⦃e : Finset V⦄, e ∈ H.edges → (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false)

/-- Definitional unfolding of `IsProperTwoColoring`. -/
lemma isProperTwoColoring_def (H : UniformHypergraph V r) (c : V → Bool) :
    H.IsProperTwoColoring c =
      ∀ ⦃e : Finset V⦄, e ∈ H.edges → (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by rfl

@[simp, grind =]
theorem isProperTwoColoring_iff {H : UniformHypergraph V r} {c : V → Bool} :
    H.IsProperTwoColoring c ↔
      ∀ ⦃e : Finset V⦄, e ∈ H.edges → (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false) := by rfl

/-- An `r`-uniform hypergraph has *Property B* (is `2`-colorable) if its vertices admit a
`2`-coloring with no monochromatic hyperedge. -/
def HasPropertyB (H : UniformHypergraph V r) : Prop :=
  ∃ c : V → Bool, H.IsProperTwoColoring c

/-- Definitional unfolding of `HasPropertyB`. -/
lemma hasPropertyB_def (H : UniformHypergraph V r) :
    H.HasPropertyB = ∃ c : V → Bool, H.IsProperTwoColoring c := by rfl

@[simp, grind =]
theorem hasPropertyB_iff {H : UniformHypergraph V r} :
    H.HasPropertyB ↔ ∃ c : V → Bool, H.IsProperTwoColoring c := by rfl

/-- `H.HasPropertyB` agrees with `Hypergraph.HasPropertyB` on `H.toHypergraph`. -/
theorem hasPropertyB_iff_toHypergraph (H : UniformHypergraph V r) :
    H.HasPropertyB ↔ H.toHypergraph.HasPropertyB := by
  rw [hasPropertyB_iff, Hypergraph.hasPropertyB_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s hs ↦ ?_⟩
    rw [toHypergraph_def] at hs
    rcases hs with ⟨e, he, rfl⟩
    exact hc he
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he ↦ hc (e : Set V) ((coe_mem_toHypergraph_edgeSet H).mpr he)⟩

/-- Property B is hereditary under taking subhypergraphs. -/
theorem HasPropertyB.anti {H₁ H₂ : UniformHypergraph V r} (h : H₁ ≤ H₂) (hB : H₂.HasPropertyB) :
    H₁.HasPropertyB := by
  obtain ⟨c, hc⟩ := hB
  exact ⟨c, fun _ he ↦ hc (h he)⟩

/-- The empty uniform hypergraph has Property B. -/
theorem hasPropertyB_bot : (⊥ : UniformHypergraph V r).HasPropertyB :=
  ⟨fun _ ↦ true, fun _ he ↦ he.elim⟩

/-- Property B is equivalent to partitioning the vertex set into two independent sets. -/
theorem hasPropertyB_iff_exists_independent_partition {H : UniformHypergraph V r} :
    H.HasPropertyB ↔ ∃ I : Set V, H.IsIndependent I ∧ H.IsIndependent Iᶜ := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨{v : V | c v = true}, ?_, ?_⟩
    · intro e he hsub
      obtain ⟨v, hve, hcv⟩ := (hc he).2
      have hct : c v = true := hsub hve
      exact Bool.noConfusion (hct.symm.trans hcv)
    · intro e he hsub
      obtain ⟨u, hue, hcu⟩ := (hc he).1
      have hcf : c u ≠ true := hsub hue
      exact hcf hcu
  · rintro ⟨I, hI, hIc⟩
    refine ⟨fun v ↦ decide (v ∈ I), fun e he ↦ ⟨?_, ?_⟩⟩
    · by_contra hnone
      push Not at hnone
      refine hIc he fun v hv ↦ ?_
      have hfalse := hnone v hv
      simpa using hfalse
    · by_contra hnone
      push Not at hnone
      refine hI he fun v hv ↦ ?_
      have htrue := hnone v hv
      simpa using htrue

/-- Every `r`-partite hypergraph with `2 ≤ r` has Property B. -/
theorem IsPartite.hasPropertyB {H : UniformHypergraph V r} (hr : 2 ≤ r) (hp : H.IsPartite) :
    H.HasPropertyB := by
  obtain ⟨f, hf⟩ := isPartite_iff.mp hp
  have huniq := isPartitePartition_iff_existsUnique.mp hf
  refine ⟨fun v ↦ decide (f v = ⟨0, by omega⟩), fun e he ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨u, ⟨hu, hfu⟩, _⟩ := huniq he ⟨0, by omega⟩
    exact ⟨u, hu, by simp [hfu]⟩
  · obtain ⟨v, ⟨hv, hfv⟩, _⟩ := huniq he ⟨1, by omega⟩
    refine ⟨v, hv, ?_⟩
    have hne : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    simp [hfv, hne]

/-- The number of hyperedges of `H` distinct from `e` that intersect `e`. -/
def edgeInterDegree [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (e : Finset V) : ℕ :=
  (H.edgeFinset.filter fun f ↦ f ≠ e ∧ ¬ Disjoint e f).card

/-- Definitional unfolding of `edgeInterDegree`. -/
lemma edgeInterDegree_def [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (e : Finset V) :
    H.edgeInterDegree e = (H.edgeFinset.filter fun f ↦ f ≠ e ∧ ¬ Disjoint e f).card := by rfl

/-- `edgeInterDegree` agrees with the out-degree of `e` in `Hypergraph.finsetInterDigraph V`. -/
theorem edgeInterDegree_eq_outNeighborFinsetIn_card [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (e : Finset V) :
    H.edgeInterDegree e =
      ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edgeFinset e).card := by
  rw [edgeInterDegree]
  congr 1
  ext f
  rw [Finset.mem_filter, Hypergraph.mem_outNeighborFinsetIn_finsetInterDigraph]

/-- **Erdős's (1963) First-Moment Property B Bound**: every `r`-uniform hypergraph with `1 ≤ r`
and fewer than `2 ^ (r - 1)` hyperedges has Property B. -/
theorem erdos_propertyB_edge_bound [Fintype V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r) (hcard : H.edgeFinset.card < 2 ^ (r - 1)) :
    H.HasPropertyB := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.sub_self, pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hcard
    refine ⟨fun _ ↦ true, fun e he ↦ ?_⟩
    have he' : e ∈ H.edgeFinset := (mem_edgeFinset_iff H).mpr he
    rw [hcard] at he'
    exact (Finset.notMem_empty e he').elim
  · have hr2 : 2 ≤ r := by omega
    have hsum : ∑ e ∈ H.edgeFinset, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1 := by
      have hterm :
          ∀ e ∈ H.edgeFinset,
            (2 : ℝ) ^ (1 - (e.card : ℤ)) = ((2 : ℝ) ^ (r - 1))⁻¹ := by
        intro e he
        rw [H.edge_card ((mem_edgeFinset_iff H).mp he)]
        have hexp : (1 : ℤ) - (r : ℤ) = -((r - 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_neg, zpow_natCast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have hcard_lt : (H.edgeFinset.card : ℝ) < (2 : ℝ) ^ (r - 1) := by exact_mod_cast hcard
      calc (H.edgeFinset.card : ℝ) * ((2 : ℝ) ^ (r - 1))⁻¹
          = (H.edgeFinset.card : ℝ) / (2 : ℝ) ^ (r - 1) := by rw [div_eq_mul_inv]
        _ < 1 := (div_lt_one hpow_pos).mpr hcard_lt
    obtain ⟨c, hc⟩ := Hypergraph.exists_coloring_of_sum_two_zpow_lt_one
      (fun e he ↦ by rw [H.edge_card ((mem_edgeFinset_iff H).mp he)]; exact hr2) hsum
    exact ⟨c, fun e he ↦ hc e ((mem_edgeFinset_iff H).mpr he)⟩

/-- **Symmetric Lovász Local Lemma Property B Bound**: every `r`-uniform hypergraph (`1 ≤ r`) on a
finite vertex type in which every hyperedge intersects at most `2 ^ (r - 1) / e - 1` other
hyperedges has Property B. -/
theorem lovasz_local_propertyB_deg_bound [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] (hr : 1 ≤ r)
    (hdeg : ∀ e ∈ H.edges, (H.edgeInterDegree e : ℝ) ≤ (2 : ℝ) ^ (r - 1) / Real.exp 1 - 1) :
    H.HasPropertyB := by
  by_cases hempty : H.edgeFinset = ∅
  · refine ⟨fun _ ↦ true, fun e he ↦ ?_⟩
    have he' : e ∈ H.edgeFinset := (mem_edgeFinset_iff H).mpr he
    rw [hempty] at he'
    exact (Finset.notMem_empty e he').elim
  · have hne : H.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hne' := hne
    obtain ⟨e₀, he₀⟩ := hne'
    have hdeg₀ := hdeg e₀ ((mem_edgeFinset_iff H).mp he₀)
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hnonneg₀ : (0 : ℝ) ≤ (H.edgeInterDegree e₀ : ℝ) := Nat.cast_nonneg _
    have hpow_ge_exp : Real.exp 1 ≤ (2 : ℝ) ^ (r - 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) / Real.exp 1 := by linarith
      exact (one_le_div hexp_pos).mp h1
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      have h1 : Real.exp 1 ≤ 1 := by simpa [hr1] using hpow_ge_exp
      linarith [Real.exp_one_gt_d9]
    let d : ℕ := H.edgeFinset.sup H.edgeInterDegree
    obtain ⟨eMax, heMax, hd_eq⟩ := Finset.exists_mem_eq_sup H.edgeFinset hne H.edgeInterDegree
    have hd_bound : (d : ℝ) ≤ (2 : ℝ) ^ (r - 1) / Real.exp 1 - 1 := by
      change ((H.edgeFinset.sup H.edgeInterDegree : ℕ) : ℝ) ≤ _
      rw [hd_eq]
      exact hdeg eMax ((mem_edgeFinset_iff H).mp heMax)
    have hcrit : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (r - 1) := by
      have h1 : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (r - 1) / Real.exp 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      rwa [mul_div_cancel₀ _ hexp_pos.ne'] at h2
    have hdeg_all :
        ∀ e ∈ H.edgeFinset,
          ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edgeFinset e).card ≤ d := by
      intro e he
      rw [← edgeInterDegree_eq_outNeighborFinsetIn_card]
      exact Finset.le_sup (f := H.edgeInterDegree) he
    obtain ⟨c, hc⟩ := Hypergraph.exists_coloring_of_local_intersection_le
      (E := H.edgeFinset) (k := r) (d := d) hr2
      (fun e he ↦ by rw [H.edge_card ((mem_edgeFinset_iff H).mp he)]) hdeg_all hcrit
    exact ⟨c, fun e he ↦ hc e ((mem_edgeFinset_iff H).mpr he)⟩

/-- Vertex-degree bound on `edgeInterDegree`: if every vertex in `H` has degree at most `Δ`, then
every hyperedge intersects at most `r * (Δ - 1)` other hyperedges. -/
theorem edgeInterDegree_le_mul_sub_one [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] {Δ : ℕ}
    (hΔ : ∀ v : V, H.vertexDegree v ≤ Δ) {e : Finset V} (he : e ∈ H.edges) :
    H.edgeInterDegree e ≤ r * (Δ - 1) := by
  rw [edgeInterDegree]
  have hsub :
      (H.edgeFinset.filter fun f ↦ f ≠ e ∧ ¬ Disjoint e f) ⊆
        e.biUnion fun v ↦ (H.edgeFinset.filter (v ∈ ·)).erase e := by
    intro f hf
    simp only [Finset.mem_filter, Finset.not_disjoint_iff] at hf
    rcases hf with ⟨hfE, hfne, v, hve, hvf⟩
    exact Finset.mem_biUnion.mpr ⟨v, hve, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr
      ⟨hfE, hvf⟩⟩⟩
  calc (H.edgeFinset.filter fun f ↦ f ≠ e ∧ ¬ Disjoint e f).card
      ≤ (e.biUnion fun v ↦ (H.edgeFinset.filter (v ∈ ·)).erase e).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e, ((H.edgeFinset.filter (v ∈ ·)).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ e, (Δ - 1) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hmem : e ∈ H.edgeFinset.filter (v ∈ ·) :=
          Finset.mem_filter.mpr ⟨(mem_edgeFinset_iff H).mpr he, hv⟩
        rw [Finset.card_erase_of_mem hmem]
        have hΔv := hΔ v
        rw [vertexDegree_def] at hΔv
        exact Nat.sub_le_sub_right hΔv 1
    _ = r * (Δ - 1) := by
        rw [Finset.sum_const, smul_eq_mul, H.edge_card he]

/-! ### Non-Degenerate Witnesses and Sharpness -/

/-- Every two hyperedges of the Fano plane intersect, so `ν(fanoHypergraph) = 1`. -/
theorem matchingNumber_fanoHypergraph : fanoHypergraph.matchingNumber = 1 := by
  have hle : fanoHypergraph.matchingNumber ≤ 1 := by
    obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber fanoHypergraph
    rw [← hcard]
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    by_contra hne
    have hdisj : Disjoint e₁ e₂ := hM.2 he₁ he₂ hne
    have h1 : e₁ ∈ fanoEdgeFinset := mem_edges_fanoHypergraph.mp (hM.1 he₁)
    have h2 : e₂ ∈ fanoEdgeFinset := mem_edges_fanoHypergraph.mp (hM.1 he₂)
    rw [fanoEdgeFinset_def] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd hdisj (by decide)
  have hge : 1 ≤ fanoHypergraph.matchingNumber := by
    have he : ({0, 1, 3} : Finset (Fin 7)) ∈ fanoHypergraph.edges := by
      rw [mem_edges_fanoHypergraph, fanoEdgeFinset_def]
      decide
    have hM : fanoHypergraph.IsMatching
        (({({0, 1, 3} : Finset (Fin 7))} : Finset (Finset (Fin 7))) : Set (Finset (Fin 7))) :=
      ⟨by simpa using he, by simp⟩
    simpa using hM.card_le_matchingNumber
  omega

/-- The fractional matching and transversal numbers of the Fano plane both equal `7 / 3`,
strictly separating `ν = 1 < ν* = τ* = 7 / 3 < τ = 3`. -/
theorem fractionalMatchingNumber_fanoHypergraph :
    fanoHypergraph.fractionalMatchingNumber = 7 / 3 ∧
      fanoHypergraph.fractionalTransversalNumber = 7 / 3 := by
  let w : Finset (Fin 7) → ℝ := fun e ↦ if e ∈ fanoEdgeFinset then 1 / 3 else 0
  let y : Fin 7 → ℝ := fun _ ↦ 1 / 3
  have hw : fanoHypergraph.IsFractionalMatching w := by
    refine ⟨fun e ↦ by simp only [w]; split_ifs <;> norm_num,
      fun e he ↦ by
        have hnot : e ∉ fanoEdgeFinset := fun h ↦ he (mem_edges_fanoHypergraph.mpr h)
        simp [w, hnot],
      fun v ↦ ?_⟩
    have hsum : ∑ e ∈ fanoHypergraph.edgeFinset.filter (v ∈ ·), w e =
        (fanoHypergraph.vertexDegree v : ℝ) * (1 / 3) := by
      rw [vertexDegree_def]
      have hterm : ∀ e ∈ fanoHypergraph.edgeFinset.filter (v ∈ ·), w e = 1 / 3 := by
        intro e he
        have heF : e ∈ fanoEdgeFinset := by
          have := (Finset.mem_filter.mp he).1
          rwa [edgeFinset_fanoHypergraph] at this
        simp [w, heF]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, vertexDegree_fanoHypergraph v]
    norm_num
  have hy : fanoHypergraph.IsFractionalTransversal y := by
    refine ⟨fun _ ↦ by norm_num, fun e he ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, fanoHypergraph.edge_card he]
    norm_num
  have hsum_w : ∑ e ∈ fanoHypergraph.edgeFinset, w e = 7 / 3 := by
    have hterm : ∀ e ∈ fanoHypergraph.edgeFinset, w e = 1 / 3 := by
      intro e he
      rw [edgeFinset_fanoHypergraph] at he
      simp [w, he]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_edgeFinset_fanoHypergraph]
    norm_num
  have hsum_y : ∑ v : Fin 7, y v = 7 / 3 := by
    simp [y]
    norm_num
  have hle_nu : 7 / 3 ≤ fanoHypergraph.fractionalMatchingNumber := by
    rw [← hsum_w]
    exact hw.sum_le_fractionalMatchingNumber (by omega)
  have htau_le : fanoHypergraph.fractionalTransversalNumber ≤ 7 / 3 := by
    rw [← hsum_y]
    exact hy.fractionalTransversalNumber_le_sum
  have hduality := fractionalMatchingNumber_eq_fractionalTransversalNumber fanoHypergraph (by omega)
  constructor <;> linarith

/-- The transversal number of the Fano plane is `3`, completing the strict separation
`ν = 1 < ν* = τ* = 7 / 3 < τ = 3`. -/
theorem transversalNumber_fanoHypergraph : fanoHypergraph.transversalNumber = 3 := by
  have hle : fanoHypergraph.transversalNumber ≤ 3 := by
    let T : Finset (Fin 7) := {0, 1, 3}
    have hT : fanoHypergraph.IsTransversal (T : Set (Fin 7)) := by
      rw [isTransversal_iff]
      intro e he
      have h1 : e ∈ fanoEdgeFinset := mem_edges_fanoHypergraph.mp he
      rw [fanoEdgeFinset_def] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by simp [T]⟩
      · exact ⟨1, by decide, by simp [T]⟩
      · exact ⟨3, by decide, by simp [T]⟩
      · exact ⟨3, by decide, by simp [T]⟩
      · exact ⟨0, by decide, by simp [T]⟩
      · exact ⟨1, by decide, by simp [T]⟩
      · exact ⟨0, by decide, by simp [T]⟩
    have hTcard : T.card = 3 := by decide
    simpa [hTcard] using hT.transversalNumber_le
  have hge : 3 ≤ fanoHypergraph.transversalNumber := by
    have hfrac := fractionalTransversalNumber_le_transversalNumber fanoHypergraph (by omega)
    rw [fractionalMatchingNumber_fanoHypergraph.2] at hfrac
    by_contra hlt
    have hle2 : (fanoHypergraph.transversalNumber : ℝ) ≤ 2 := by
      exact_mod_cast (show fanoHypergraph.transversalNumber ≤ 2 by omega)
    linarith
  omega

/-- The complete `2`-uniform hypergraph on `Fin 3` (the triangle `K_3`, with `3` edges) does not
have Property B, giving a minimal non-`2`-colorable `2`-uniform hypergraph witness. -/
theorem not_hasPropertyB_top_two_fin3 :
    ¬ (⊤ : UniformHypergraph (Fin 3) 2).HasPropertyB := by
  rintro ⟨c, hc⟩
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ (⊤ : UniformHypergraph (Fin 3) 2).edges := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ (⊤ : UniformHypergraph (Fin 3) 2).edges := by decide
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ (⊤ : UniformHypergraph (Fin 3) 2).edges := by decide
  have hc01 := hc h01
  have hc12 := hc h12
  have hc02 := hc h02
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2
  · obtain ⟨u, hu, hcu⟩ := hc01.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp_all
  · obtain ⟨u, hu, hcu⟩ := hc01.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp_all
  · obtain ⟨u, hu, hcu⟩ := hc02.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp_all
  · obtain ⟨v, hv, hcv⟩ := hc12.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp_all
  · obtain ⟨u, hu, hcu⟩ := hc12.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp_all
  · obtain ⟨v, hv, hcv⟩ := hc02.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp_all
  · obtain ⟨v, hv, hcv⟩ := hc01.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp_all
  · obtain ⟨v, hv, hcv⟩ := hc01.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp_all

/-- The `3`-uniform Fano plane does not have Property B (every `2`-coloring of its `7` vertices
leaves at least one line monochromatic). -/
theorem not_hasPropertyB_fanoHypergraph : ¬ fanoHypergraph.HasPropertyB := by
  rintro ⟨c, hc⟩
  let A : Finset (Fin 7) := Finset.univ.filter fun v ↦ c v = true
  let S : Finset (Fin 7) := if A.card ≤ 3 then A else Aᶜ
  have hScard : S.card ≤ 3 := by
    simp only [S]
    split_ifs with h
    · exact h
    · have hcompl : Aᶜ.card = 7 - A.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      omega
  have hinter_bounds : ∀ e ∈ fanoEdgeFinset, 1 ≤ (e ∩ S).card ∧ (e ∩ S).card ≤ 2 := by
    intro e he
    have he' : e ∈ fanoHypergraph.edges := mem_edges_fanoHypergraph.mpr he
    obtain ⟨⟨u, hue, hcu⟩, ⟨v, hve, hcv⟩⟩ := hc he'
    have huA : u ∈ A := by simp [A, hcu]
    have hvA : v ∉ A := by simp [A, hcv]
    have he3 : e.card = 3 := fanoHypergraph.edge_card he'
    have hmem_one : (e ∩ S).Nonempty := by
      simp only [S]
      split_ifs
      · exact ⟨u, Finset.mem_inter.mpr ⟨hue, huA⟩⟩
      · exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_compl.mpr hvA⟩⟩
    have hnot_all : ∃ w ∈ e, w ∉ S := by
      simp only [S]
      split_ifs
      · exact ⟨v, hve, hvA⟩
      · exact ⟨u, hue, fun h ↦ Finset.mem_compl.mp h huA⟩
    obtain ⟨w, hwe, hwS⟩ := hnot_all
    have hlt : (e ∩ S).card < e.card := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, ?_⟩
      intro hsub
      exact hwS (Finset.mem_inter.mp (hsub hwe)).2
    exact ⟨Finset.card_pos.mpr hmem_one, by omega⟩
  have hpair : ∀ u v : Fin 7, u ≠ v → ∃ e ∈ fanoEdgeFinset, u ∈ e ∧ v ∈ e := by
    rw [fanoEdgeFinset_def]
    decide
  have hsum1 : ∑ e ∈ fanoEdgeFinset, (e ∩ S).card = 3 * S.card := by
    calc ∑ e ∈ fanoEdgeFinset, (e ∩ S).card
        = ∑ e ∈ fanoEdgeFinset, ∑ v ∈ S, if v ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext v
            simp [and_comm]
      _ = ∑ v ∈ S, ∑ e ∈ fanoEdgeFinset, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ S, fanoHypergraph.vertexDegree v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [vertexDegree_def, edgeFinset_fanoHypergraph, Finset.sum_boole, Nat.cast_id]
      _ = ∑ _v ∈ S, 3 := Finset.sum_congr rfl fun v _ ↦ vertexDegree_fanoHypergraph v
      _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum2 : S.card.choose 2 ≤ ∑ e ∈ fanoEdgeFinset, ((e ∩ S).card).choose 2 := by
    calc S.card.choose 2
        = (S.powersetCard 2).card := (Finset.card_powersetCard 2 S).symm
      _ = ∑ _P ∈ S.powersetCard 2, 1 := by simp
      _ ≤ ∑ P ∈ S.powersetCard 2, (fanoEdgeFinset.filter (P ⊆ ·)).card := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            obtain ⟨_, hPcard⟩ := Finset.mem_powersetCard.mp hP
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
            obtain ⟨e, he, hu, hv⟩ := hpair u v huv
            refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
      _ = ∑ P ∈ S.powersetCard 2, ∑ e ∈ fanoEdgeFinset, if P ⊆ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ fanoEdgeFinset, ∑ P ∈ S.powersetCard 2, if P ⊆ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ fanoEdgeFinset, ((e ∩ S).card).choose 2 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_powersetCard]
            congr 1
            ext P
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            tauto
  have hstep :
      ∑ e ∈ fanoEdgeFinset, (((e ∩ S).card).choose 2 + 1) =
        ∑ e ∈ fanoEdgeFinset, (e ∩ S).card := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨hlo, hhi⟩ := hinter_bounds e he
    rcases (by omega : (e ∩ S).card = 1 ∨ (e ∩ S).card = 2) with h | h <;> rw [h] <;> rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum1] at hstep
  have hfano7 : fanoEdgeFinset.card = 7 := by
    rw [← edgeFinset_fanoHypergraph, card_edgeFinset_fanoHypergraph]
  have hbound : S.card.choose 2 + 7 ≤ 3 * S.card := by omega
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h | h <;>
    (rw [h] at hbound; norm_num [Nat.choose] at hbound)

/-- Non-degenerate witness separating the symmetric Lovász Local Lemma from Erdős's global edge
bound: there exists a `4`-uniform hypergraph on `Fin 28` with `8 = 2^(4 - 1)` hyperedges in which
each hyperedge intersects exactly `1` other hyperedge (so `edgeInterDegree = 1 ≤ 2^3 / e - 1`),
yielding Property B via `lovasz_local_propertyB_deg_bound`. -/
theorem exists_lll_propertyB_witness_four :
    ∃ (H : UniformHypergraph (Fin 28) 4) (_ : DecidablePred (· ∈ H.edges)),
      H.edgeFinset.card = 8 ∧
      (∀ e ∈ H.edges, H.edgeInterDegree e = 1) ∧
      H.HasPropertyB := by
  let mkEdge : Fin 4 × Bool → Finset (Fin 28) := fun p ↦
    if p.2 then
      {⟨7 * p.1.1 + 3, by omega⟩, ⟨7 * p.1.1 + 4, by omega⟩,
        ⟨7 * p.1.1 + 5, by omega⟩, ⟨7 * p.1.1 + 6, by omega⟩}
    else
      {⟨7 * p.1.1, by omega⟩, ⟨7 * p.1.1 + 1, by omega⟩,
        ⟨7 * p.1.1 + 2, by omega⟩, ⟨7 * p.1.1 + 3, by omega⟩}
  have hmk_card : ∀ p, (mkEdge p).card = 4 := by
    rintro ⟨k, b⟩
    cases b <;>
      simp [mkEdge, Finset.card_insert_of_notMem, Fin.ext_iff]
  have hmk_div : ∀ p (v : Fin 28), v ∈ mkEdge p → v.1 / 7 = p.1.1 := by
    rintro ⟨k, b⟩ v hv
    cases b <;>
      simp only [mkEdge, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      (dsimp only; omega)
  have hmk_shared : ∀ p, (⟨7 * p.1.1 + 3, by omega⟩ : Fin 28) ∈ mkEdge p := by
    rintro ⟨k, b⟩
    cases b <;> simp [mkEdge]
  have hmk_not_disj : ∀ p q, ¬ Disjoint (mkEdge p) (mkEdge q) ↔ p.1 = q.1 := by
    intro p q
    constructor
    · intro hnd
      obtain ⟨v, hvp, hvq⟩ := Finset.not_disjoint_iff.mp hnd
      have hp := hmk_div p v hvp
      have hq := hmk_div q v hvq
      exact Fin.ext (by omega)
    · intro hEq
      refine Finset.not_disjoint_iff.mpr ⟨⟨7 * p.1.1 + 3, by omega⟩, hmk_shared p, ?_⟩
      have hq := hmk_shared q
      simpa [hEq] using hq
  have hmk_inj : Function.Injective mkEdge := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
    have hnd : ¬ Disjoint (mkEdge (k₁, b₁)) (mkEdge (k₂, b₂)) := by
      rw [hEq]
      exact Finset.not_disjoint_iff.mpr ⟨⟨7 * k₂.1 + 3, by omega⟩, hmk_shared _, hmk_shared _⟩
    have hk : k₁ = k₂ := (hmk_not_disj _ _).mp hnd
    subst hk
    cases b₁ <;> cases b₂
    · rfl
    · have h0 : (⟨7 * k₁.1, by omega⟩ : Fin 28) ∈ mkEdge (k₁, true) := by
        rw [← hEq]; simp [mkEdge]
      simp only [mkEdge, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0
      omega
    · have h0 : (⟨7 * k₁.1, by omega⟩ : Fin 28) ∈ mkEdge (k₁, true) := by
        rw [hEq]; simp [mkEdge]
      simp only [mkEdge, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0
      omega
    · rfl
  let E : Finset (Finset (Fin 28)) := Finset.univ.image mkEdge
  let H : UniformHypergraph (Fin 28) 4 :=
    ⟨(E : Set (Finset (Fin 28))), by
      intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact hmk_card p⟩
  let instDec : DecidablePred (· ∈ H.edges) := fun e ↦ inferInstanceAs (Decidable (e ∈ E))
  have hEF : H.edgeFinset = E := by
    ext e
    rw [mem_edgeFinset_iff]
    rfl
  have hcard : H.edgeFinset.card = 8 := by
    rw [hEF, Finset.card_image_of_injective _ hmk_inj]
    simp
  have hdeg1 : ∀ e ∈ H.edges, H.edgeInterDegree e = 1 := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    rw [edgeInterDegree, hEF]
    have hfilt :
        (E.filter fun f ↦ f ≠ mkEdge p ∧ ¬ Disjoint (mkEdge p) f) = {mkEdge (p.1, !p.2)} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton, E, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨q, rfl⟩, hne, hnd⟩
        have hq1 : p.1 = q.1 := (hmk_not_disj p q).mp hnd
        have hq2 : q.2 = !p.2 := by
          cases hp2 : p.2 <;> cases hq2' : q.2
          · exact absurd (congrArg mkEdge (Prod.ext hq1.symm (hq2'.trans hp2.symm))) hne
          · rfl
          · rfl
          · exact absurd (congrArg mkEdge (Prod.ext hq1.symm (hq2'.trans hp2.symm))) hne
        exact congrArg mkEdge (Prod.ext hq1.symm hq2)
      · rintro rfl
        refine ⟨⟨(p.1, !p.2), rfl⟩, ?_, (hmk_not_disj p (p.1, !p.2)).mpr rfl⟩
        intro hEq
        have hpEq := hmk_inj hEq
        have hb : (!p.2) = p.2 := congrArg Prod.snd hpEq
        cases p.2 <;> simp at hb
    rw [hfilt, Finset.card_singleton]
  have hB : H.HasPropertyB := by
    refine lovasz_local_propertyB_deg_bound H (by omega) fun e he ↦ ?_
    rw [hdeg1 e he]
    have hexp_lt : Real.exp 1 < 3 := by
      linarith [Real.exp_one_lt_d9]
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hdiv : (2 : ℝ) ≤ (2 : ℝ) ^ (4 - 1) / Real.exp 1 := by
      rw [le_div_iff₀ hexp_pos]
      norm_num
      linarith
    norm_num
    linarith
  exact ⟨H, instDec, hcard, hdeg1, hB⟩

end UniformHypergraph

end Combinatorics

end
