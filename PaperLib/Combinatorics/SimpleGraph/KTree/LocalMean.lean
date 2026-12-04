module

public import PaperLib.Combinatorics.SimpleGraph.KTree.CharacteristicTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.JamisonBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global and Local Mean Sub-k-Tree Orders

This module develops sub-$k$-tree counts, total vertex orders, global and local mean sub-$k$-tree
orders, and complement counts/total orders on simple graphs and $k$-trees, together with the
Stephens–Oellermann characteristic-tree shift (`SO18`), inclusion monotonicity (`LX23`), and the
clique-branch recursive decomposition formulas.

## Main declarations

- `SimpleGraph.subKTreeCount`, `SimpleGraph.subKTreeTotalOrder`,
  `SimpleGraph.meanSubKTreeOrder`
- `SimpleGraph.subKTreeContainingCount`, `SimpleGraph.subKTreeContainingTotalOrder`,
  `SimpleGraph.localMeanSubKTreeOrder`, `SimpleGraph.localMeanSubKTreeExcess`
- `SimpleGraph.notSubKTreeContainingCount`, `SimpleGraph.notSubKTreeContainingTotalOrder`
- `SimpleGraph.IsInductiveKTree.one_le_subKTreeCount`,
  `SimpleGraph.IsInductiveKTree.one_le_subKTreeContainingCount`,
  `SimpleGraph.IsInductiveKTree.subKTreeCount_eq_add`,
  `SimpleGraph.IsInductiveKTree.subKTreeTotalOrder_eq_add`,
  `SimpleGraph.IsInductiveKTree.subKTreeContainingCount_le_two_pow`,
  `SimpleGraph.IsInductiveKTree.localMeanSubKTreeOrder_eq_characteristicTree`,
  `SimpleGraph.IsInductiveKTree.half_add_k_le_localMeanSubKTreeOrder`,
  `SimpleGraph.IsInductiveKTree.localMeanSubKTreeOrder_lt_insert_of_kCliqueNeighbors`
- `SimpleGraph.BranchSubKTree`, `SimpleGraph.IsInductiveKTree.subKTreeContainingEquivBranchChoice`,
  `SimpleGraph.IsInductiveKTree.subKTreeContainingCount_eq_prod_branches`,
  `SimpleGraph.IsInductiveKTree.localMeanSubKTreeExcess_eq_sum_branches`,
  `SimpleGraph.IsInductiveKTree.notSubKTreeContainingCount_eq_sum_branches`,
  `SimpleGraph.IsInductiveKTree.notSubKTreeContainingTotalOrder_eq_sum_branches`
-/

public section

namespace SimpleGraph

section SubKTreeMeanDefs

variable {k : ℕ} {V : Type*}

private theorem finite_subgraph_of_finite [Finite V] (G : SimpleGraph V) : Finite G.Subgraph :=
  Finite.of_injective (fun H : G.Subgraph ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; cases h; rfl

attribute [local instance] finite_subgraph_of_finite

private noncomputable def subKTreePredTotalOrder (G : SimpleGraph V)
    (P : G.Subgraph → Prop) : ℕ := by
  classical
  exact if h : Finite {H : G.Subgraph // P H} then
    let _ : Fintype {H : G.Subgraph // P H} := Fintype.ofFinite _
    ∑ H : {H : G.Subgraph // P H}, Nat.card H.1.verts
  else 0

private theorem subKTreePredTotalOrder_eq_sum [Finite V] (G : SimpleGraph V)
    (P : G.Subgraph → Prop) [Fintype {H : G.Subgraph // P H}] :
    subKTreePredTotalOrder G P = ∑ H : {H : G.Subgraph // P H}, Nat.card H.1.verts := by
  classical
  dsimp [subKTreePredTotalOrder]; split_ifs with h
  · rw [Subsingleton.elim (Fintype.ofFinite _) ‹_›]
  · exact (h inferInstance).elim

/-- The number of sub-$k$-trees of a simple graph `G`. -/
@[expose] noncomputable def subKTreeCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubKTree k}

/-- Definitional expansion of `SimpleGraph.subKTreeCount`. -/
theorem subKTreeCount_def (G : SimpleGraph V) (k : ℕ) :
    G.subKTreeCount k = Nat.card {H : G.Subgraph // H.IsSubKTree k} := rfl

/-- The total vertex cardinality summed over all sub-$k$-trees of `G`. -/
noncomputable def subKTreeTotalOrder (G : SimpleGraph V) (k : ℕ) : ℕ :=
  subKTreePredTotalOrder G (fun H ↦ H.IsSubKTree k)

/-- Sum formula for `SimpleGraph.subKTreeTotalOrder` on a finite graph. -/
theorem subKTreeTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (k : ℕ)
    [Fintype {H : G.Subgraph // H.IsSubKTree k}] :
    G.subKTreeTotalOrder k = ∑ H : {H : G.Subgraph // H.IsSubKTree k}, Nat.card H.1.verts :=
  subKTreePredTotalOrder_eq_sum G _

/-- The global mean sub-$k$-tree order $\mu(G) = R(G) / N(G)$. -/
@[expose] noncomputable def meanSubKTreeOrder (G : SimpleGraph V) (k : ℕ) : ℝ :=
  (G.subKTreeTotalOrder k : ℝ) / (G.subKTreeCount k : ℝ)

/-- Definitional expansion of `SimpleGraph.meanSubKTreeOrder`. -/
theorem meanSubKTreeOrder_def (G : SimpleGraph V) (k : ℕ) :
    G.meanSubKTreeOrder k = (G.subKTreeTotalOrder k : ℝ) / (G.subKTreeCount k : ℝ) := rfl

/-- The number of sub-$k$-trees of `G` containing a vertex subset `S`. -/
@[expose] noncomputable def subKTreeContainingCount (G : SimpleGraph V) (k : ℕ) (S : Set V) : ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts}

/-- Definitional expansion of `SimpleGraph.subKTreeContainingCount`. -/
theorem subKTreeContainingCount_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.subKTreeContainingCount k S =
      Nat.card {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts} := rfl

/-- The total vertex cardinality summed over all sub-$k$-trees of `G` containing `S`. -/
noncomputable def subKTreeContainingTotalOrder (G : SimpleGraph V) (k : ℕ) (S : Set V) : ℕ :=
  subKTreePredTotalOrder G (fun H ↦ H.IsSubKTree k ∧ S ⊆ H.verts)

/-- Sum formula for `SimpleGraph.subKTreeContainingTotalOrder` on a finite graph. -/
theorem subKTreeContainingTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V)
    [Fintype {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts}] :
    G.subKTreeContainingTotalOrder k S =
      ∑ H : {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts}, Nat.card H.1.verts :=
  subKTreePredTotalOrder_eq_sum G _

/-- The local mean sub-$k$-tree order $\mu(G; S) = R(G; S) / N(G; S)$. -/
@[expose] noncomputable def localMeanSubKTreeOrder (G : SimpleGraph V) (k : ℕ) (S : Set V) : ℝ :=
  (G.subKTreeContainingTotalOrder k S : ℝ) / (G.subKTreeContainingCount k S : ℝ)

/-- Definitional expansion of `SimpleGraph.localMeanSubKTreeOrder`. -/
theorem localMeanSubKTreeOrder_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.localMeanSubKTreeOrder k S =
      (G.subKTreeContainingTotalOrder k S : ℝ) / (G.subKTreeContainingCount k S : ℝ) := rfl

/-- The local mean sub-$k$-tree excess $\mu^\bullet(G; S) = \mu(G; S) - k$. -/
@[expose] noncomputable def localMeanSubKTreeExcess (G : SimpleGraph V) (k : ℕ) (S : Set V) : ℝ :=
  G.localMeanSubKTreeOrder k S - k

/-- Definitional expansion of `SimpleGraph.localMeanSubKTreeExcess`. -/
theorem localMeanSubKTreeExcess_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.localMeanSubKTreeExcess k S = G.localMeanSubKTreeOrder k S - k := rfl

/-- Adding `k` to `localMeanSubKTreeExcess` recovers `localMeanSubKTreeOrder`. -/
@[simp]
theorem IsInductiveKTree.localMeanSubKTreeExcess_add_k (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.localMeanSubKTreeExcess k S + k = G.localMeanSubKTreeOrder k S := by
  rw [localMeanSubKTreeExcess_def, sub_add_cancel]

/-- Adding `localMeanSubKTreeExcess` to `k` recovers `localMeanSubKTreeOrder`. -/
@[simp]
theorem IsInductiveKTree.k_add_localMeanSubKTreeExcess (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    (k : ℝ) + G.localMeanSubKTreeExcess k S = G.localMeanSubKTreeOrder k S := by
  rw [localMeanSubKTreeExcess_def, add_sub_cancel]

/-- The number of sub-$k$-trees of `G` not containing `S`. -/
@[expose] noncomputable def notSubKTreeContainingCount (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts}

/-- Definitional expansion of `SimpleGraph.notSubKTreeContainingCount`. -/
theorem notSubKTreeContainingCount_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.notSubKTreeContainingCount k S =
      Nat.card {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts} := rfl

/-- The total vertex cardinality summed over all sub-$k$-trees of `G` not containing `S`. -/
noncomputable def notSubKTreeContainingTotalOrder (G : SimpleGraph V) (k : ℕ) (S : Set V) : ℕ :=
  subKTreePredTotalOrder G (fun H ↦ H.IsSubKTree k ∧ ¬ S ⊆ H.verts)

/-- Sum formula for `SimpleGraph.notSubKTreeContainingTotalOrder` on a finite graph. -/
theorem notSubKTreeContainingTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V)
    [Fintype {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts}] :
    G.notSubKTreeContainingTotalOrder k S =
      ∑ H : {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts}, Nat.card H.1.verts :=
  subKTreePredTotalOrder_eq_sum G _

section BasicProps

variable {G : SimpleGraph V}

/-- Every $k$-tree has at least one sub-$k$-tree (itself). -/
theorem IsInductiveKTree.one_le_subKTreeCount (hG : G.IsInductiveKTree k) : 1 ≤
    G.subKTreeCount k := by
  have := hG.finite
  exact Nat.succ_le_of_lt (Nat.card_pos_iff.mpr
    ⟨⟨⊤, Subgraph.isSubKTree_top_iff.mpr hG⟩, inferInstance⟩)

/-- Every $k$-tree has at least one sub-$k$-tree containing any subset `S` (itself). -/
theorem IsInductiveKTree.one_le_subKTreeContainingCount (hG : G.IsInductiveKTree k) (S : Set V) :
    1 ≤ G.subKTreeContainingCount k S := by
  have := hG.finite
  exact Nat.succ_le_of_lt (Nat.card_pos_iff.mpr
    ⟨⟨⊤, Subgraph.isSubKTree_top_iff.mpr hG, fun _ _ ↦ trivial⟩, inferInstance⟩)

private noncomputable def subKTreePartitionEquiv (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    {H : G.Subgraph // H.IsSubKTree k} ≃
      {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts} ⊕
        {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts} := by
  classical
  exact
    { toFun := fun H ↦ if hS : S ⊆ H.1.verts then Sum.inl ⟨H.1, H.2, hS⟩
        else Sum.inr ⟨H.1, H.2, hS⟩
      invFun := Sum.elim (fun H ↦ ⟨H.1, H.2.1⟩) (fun H ↦ ⟨H.1, H.2.1⟩)
      left_inv := fun H ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by rcases x with H | H <;> simp [H.2.2] }

/-- Partition of sub-$k$-tree count into those containing `S` and those not containing `S`. -/
theorem IsInductiveKTree.subKTreeCount_eq_add (hG : G.IsInductiveKTree k) (S : Set V) :
    G.subKTreeCount k = G.subKTreeContainingCount k S + G.notSubKTreeContainingCount k S := by
  have := hG.finite
  rw [subKTreeCount_def, subKTreeContainingCount_def, notSubKTreeContainingCount_def,
    Nat.card_congr (subKTreePartitionEquiv G k S), Nat.card_sum]

/-- Partition of total sub-$k$-tree order into those containing `S` and not containing `S`. -/
theorem IsInductiveKTree.subKTreeTotalOrder_eq_add (hG : G.IsInductiveKTree k) (S : Set V) :
    G.subKTreeTotalOrder k =
      G.subKTreeContainingTotalOrder k S + G.notSubKTreeContainingTotalOrder k S := by
  classical
  have := hG.finite
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k} := Fintype.ofFinite _
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ S ⊆ H.verts} := Fintype.ofFinite _
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ ¬ S ⊆ H.verts} := Fintype.ofFinite _
  rw [subKTreeTotalOrder_eq_sum, subKTreeContainingTotalOrder_eq_sum,
    notSubKTreeContainingTotalOrder_eq_sum,
    Fintype.sum_equiv (subKTreePartitionEquiv G k S) _
      (fun x ↦ match x with | Sum.inl H => Nat.card H.1.verts | Sum.inr H => Nat.card H.1.verts)
      (fun H ↦ by dsimp only [subKTreePartitionEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl),
    Fintype.sum_sum_type]

private theorem subKTreePred_mean_bounds [Finite V] (G : SimpleGraph V) (P : G.Subgraph → Prop)
    (hk : ∀ H : G.Subgraph, P H → k ≤ Nat.card H.verts)
    (hpos : 1 ≤ Nat.card {H : G.Subgraph // P H}) :
    (k : ℝ) ≤ (subKTreePredTotalOrder G P : ℝ) / (Nat.card {H : G.Subgraph // P H} : ℝ) ∧
    (subKTreePredTotalOrder G P : ℝ) / (Nat.card {H : G.Subgraph // P H} : ℝ) ≤ Nat.card V := by
  classical
  let _ : Fintype {H : G.Subgraph // P H} := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite V
  rw [subKTreePredTotalOrder_eq_sum]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hpos)]; norm_cast
    rw [Nat.card_eq_fintype_card (α := {H : G.Subgraph // P H}), ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const (s := Finset.univ) (b := k)]
    exact Finset.sum_le_sum fun H _ ↦ hk H.1 H.2
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]; norm_cast
    rw [Nat.card_eq_fintype_card (α := {H : G.Subgraph // P H}), ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const (s := Finset.univ) (b := Nat.card V)]
    exact Finset.sum_le_sum fun H _ ↦
      (Nat.card_mono (Set.toFinite (Set.univ : Set V)) (Set.subset_univ H.1.verts)).trans_eq
        (by simp)

/-- Lower bound `k ≤ G.meanSubKTreeOrder k` for any $k$-tree `G`. -/
theorem IsInductiveKTree.k_le_meanSubKTreeOrder (hG : G.IsInductiveKTree k) :
    (k : ℝ) ≤ G.meanSubKTreeOrder k := by
  have := hG.finite
  rw [meanSubKTreeOrder_def, subKTreeCount_def, subKTreeTotalOrder]
  exact (subKTreePred_mean_bounds G _ (fun _ h ↦ h.le_card) hG.one_le_subKTreeCount).1

/-- Upper bound `G.meanSubKTreeOrder k ≤ Nat.card V` for any $k$-tree `G`. -/
theorem IsInductiveKTree.meanSubKTreeOrder_le_card (hG : G.IsInductiveKTree k) :
    G.meanSubKTreeOrder k ≤ Nat.card V := by
  have := hG.finite
  rw [meanSubKTreeOrder_def, subKTreeCount_def, subKTreeTotalOrder]
  exact (subKTreePred_mean_bounds G _ (fun _ h ↦ h.le_card) hG.one_le_subKTreeCount).2

/-- Lower bound `k ≤ G.localMeanSubKTreeOrder k S` for any $k$-tree `G`. -/
theorem IsInductiveKTree.k_le_localMeanSubKTreeOrder (hG : G.IsInductiveKTree k) (S : Set V) :
    (k : ℝ) ≤ G.localMeanSubKTreeOrder k S := by
  have := hG.finite
  rw [localMeanSubKTreeOrder_def, subKTreeContainingCount_def, subKTreeContainingTotalOrder]
  exact (subKTreePred_mean_bounds G _ (fun _ h ↦ h.1.le_card)
    (hG.one_le_subKTreeContainingCount S)).1

/-- Nonnegativity `0 ≤ G.localMeanSubKTreeExcess k S` for any $k$-tree `G`. -/
theorem IsInductiveKTree.zero_le_localMeanSubKTreeExcess (hG : G.IsInductiveKTree k) (S : Set V) :
    0 ≤ G.localMeanSubKTreeExcess k S := by
  rw [localMeanSubKTreeExcess_def]; linarith [hG.k_le_localMeanSubKTreeOrder S]

/-- Upper bound `G.localMeanSubKTreeOrder k S ≤ Nat.card V` for any $k$-tree `G`. -/
theorem IsInductiveKTree.localMeanSubKTreeOrder_le_card (hG : G.IsInductiveKTree k) (S : Set V) :
    G.localMeanSubKTreeOrder k S ≤ Nat.card V := by
  have := hG.finite
  rw [localMeanSubKTreeOrder_def, subKTreeContainingCount_def, subKTreeContainingTotalOrder]
  exact (subKTreePred_mean_bounds G _ (fun _ h ↦ h.1.le_card)
    (hG.one_le_subKTreeContainingCount S)).2

/-- Every $k$-tree has at most $2^{|V| - k}$ sub-$k$-trees containing a $k$-clique `C`. -/
theorem IsInductiveKTree.subKTreeContainingCount_le_two_pow (hG : G.IsInductiveKTree k)
    {C : Set V} (hCcard : C.ncard = k) :
    G.subKTreeContainingCount k C ≤ 2 ^ (Nat.card V - k) := by
  classical
  have := hG.finite
  let _ : Fintype {v : V // v ∉ C} := Fintype.ofFinite _
  let f : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} → Set {v : V // v ∉ C} :=
    fun H ↦ {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts}
  have hf_inj : Function.Injective f := fun H₁ H₂ heq ↦ Subtype.ext <|
    H₁.2.1.eq_of_verts_eq hG H₂.2.1 <| Set.ext fun x ↦
      if hxC : x ∈ C then ⟨fun _ ↦ H₂.2.2 hxC, fun _ ↦ H₁.2.2 hxC⟩
      else by
        have hx := Set.ext_iff.mp heq ⟨x, hxC⟩
        simpa [f] using hx
  have hle := Nat.card_le_card_of_injective f hf_inj
  have hdiff_card : Nat.card {v : V // v ∉ C} = Nat.card (Set.univ \ C : Set V) :=
    Nat.card_congr
      (Equiv.subtypeEquivRight fun x ↦ ⟨fun hx ↦ ⟨Set.mem_univ x, hx⟩, fun hx ↦ hx.2⟩)
  rw [subKTreeContainingCount_def]; refine hle.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, hdiff_card,
    Nat.card_coe_set_eq, Set.ncard_sdiff' (Set.subset_univ C), Set.ncard_univ, hCcard]

/-- In the base $k$-tree $K_k$ (`Nat.card V = k`), the unique sub-$k$-tree containing `C` is `⊤`,
so `N = 1`, `R = k`, `μ = k`, `N̄ = 0`, and `R̄ = 0`. -/
theorem IsInductiveKTree.subKTreeContaining_base_eq (hG : G.IsInductiveKTree k)
    (hcard : Nat.card V = k)
    {C : Set V} (hCcard : C.ncard = k) :
    G.subKTreeContainingCount k C = 1 ∧ G.subKTreeContainingTotalOrder k C = k ∧
      G.localMeanSubKTreeOrder k C = k ∧ G.notSubKTreeContainingCount k C = 0 ∧
      G.notSubKTreeContainingTotalOrder k C = 0 := by
  classical
  have := hG.finite
  have hCuniv : C = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ C)
    (by rw [hCcard, ← hcard, Set.ncard_univ]) Set.finite_univ
  have huniq : ∀ H : G.Subgraph, H.IsSubKTree k → H = ⊤ := fun H hH ↦
    hH.eq_of_verts_eq hG (Subgraph.isSubKTree_top_iff.mpr hG) <|
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [Subgraph.verts_top, Set.ncard_univ, ← Nat.card_coe_set_eq, hcard]; exact hH.le_card)
        Set.finite_univ
  let topSub : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} :=
    ⟨⊤, Subgraph.isSubKTree_top_iff.mpr hG, fun _ _ ↦ trivial⟩
  let _ : Unique {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} :=
    ⟨⟨topSub⟩, fun H ↦ Subtype.ext (huniq H.1 H.2.1)⟩
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} := Fintype.ofFinite _
  have h1 : G.subKTreeContainingCount k C = 1 := by
    rw [subKTreeContainingCount_def, Nat.card_eq_fintype_card, Fintype.card_unique]
  have h2 : G.subKTreeContainingTotalOrder k C = k := by
    rw [subKTreeContainingTotalOrder_eq_sum, Fintype.sum_unique]
    change Nat.card topSub.1.verts = k
    simp [topSub, hcard]
  have h3 : G.localMeanSubKTreeOrder k C = k := by
    rw [localMeanSubKTreeOrder_def, h1, h2]; norm_num
  let _ : IsEmpty {H : G.Subgraph // H.IsSubKTree k ∧ ¬ C ⊆ H.verts} :=
    ⟨fun H ↦ H.2.2 (by rw [huniq H.1 H.2.1]; exact fun _ _ ↦ trivial)⟩
  have h4 : G.notSubKTreeContainingCount k C = 0 := by
    rw [notSubKTreeContainingCount_def, Nat.card_of_isEmpty]
  have h5 : G.notSubKTreeContainingTotalOrder k C = 0 := by
    let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ ¬ C ⊆ H.verts} := Fintype.ofFinite _
    rw [notSubKTreeContainingTotalOrder_eq_sum]; simp
  exact ⟨h1, h2, h3, h4, h5⟩

end BasicProps

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def kIsoSubgraphEquiv (e : G ≃g H) : G.Subgraph ≃ H.Subgraph where
  toFun K :=
    { verts := e '' K.verts, Adj := fun a b ↦ K.Adj (e.symm a) (e.symm b)
      adj_sub := fun hab ↦ by have h := K.adj_sub hab; rw [← e.map_rel_iff] at h; simpa using h
      edge_vert := fun hab ↦ ⟨e.symm _, K.edge_vert hab, e.apply_symm_apply _⟩
      symm := ⟨fun _ _ hab ↦ K.adj_symm hab⟩ }
  invFun K' :=
    { verts := e.symm '' K'.verts, Adj := fun a b ↦ K'.Adj (e a) (e b)
      adj_sub := fun hab ↦ e.map_rel_iff.mp (K'.adj_sub hab)
      edge_vert := fun hab ↦ ⟨e _, K'.edge_vert hab, e.symm_apply_apply _⟩
      symm := ⟨fun _ _ hab ↦ K'.adj_symm hab⟩ }
  left_inv K := by ext x <;> simp
  right_inv K' := by ext y <;> simp

private def kIsoSubgraphCoeIso (e : G ≃g H) (K : G.Subgraph) :
    K.coe ≃g (kIsoSubgraphEquiv e K).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy]; simpa using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  map_rel_iff' := fun {a b} ↦ by
    change K.Adj (e.symm (e a.1)) (e.symm (e b.1)) ↔ K.Adj a.1 b.1; simp

private theorem kIsoSubgraphEquiv_isSubKTree_iff (e : G ≃g H) (k : ℕ) (K : G.Subgraph) :
    (kIsoSubgraphEquiv e K).IsSubKTree k ↔ K.IsSubKTree k := by
  rw [Subgraph.isSubKTree_iff, Subgraph.isSubKTree_iff]
  exact ((kIsoSubgraphCoeIso e K).isInductiveKTree_iff k).symm

private theorem subKTreePredTotalOrder_iso_eq (e : G ≃g H)
    {P : G.Subgraph → Prop} {Q : H.Subgraph → Prop}
    (hPQ : ∀ K : G.Subgraph, Q (kIsoSubgraphEquiv e K) ↔ P K) :
    subKTreePredTotalOrder G P = subKTreePredTotalOrder H Q := by
  let eSub : {K : G.Subgraph // P K} ≃ {K' : H.Subgraph // Q K'} :=
    Equiv.subtypeEquiv (kIsoSubgraphEquiv e) fun K ↦ (hPQ K).symm
  classical
  dsimp [subKTreePredTotalOrder]; split_ifs with hG hH hH
  · let _ : Fintype {K : G.Subgraph // P K} := Fintype.ofFinite _
    let _ : Fintype {K' : H.Subgraph // Q K'} := Fintype.ofFinite _
    exact Fintype.sum_equiv eSub _ _ fun K ↦
      (Nat.card_image_of_injective e.injective K.1.verts).symm
  · exact (hH (Finite.of_equiv _ eSub)).elim
  · exact (hG (Finite.of_equiv _ eSub.symm)).elim
  · rfl

/-- Graph isomorphisms preserve the total number of sub-$k$-trees. -/
theorem Iso.subKTreeCount_eq (e : G ≃g H) (k : ℕ) :
    G.subKTreeCount k = H.subKTreeCount k :=
  Nat.card_congr (Equiv.subtypeEquiv (kIsoSubgraphEquiv e)
    fun K ↦ (kIsoSubgraphEquiv_isSubKTree_iff e k K).symm)

/-- Graph isomorphisms preserve total sub-$k$-tree vertex order. -/
theorem Iso.subKTreeTotalOrder_eq (e : G ≃g H) (k : ℕ) :
    G.subKTreeTotalOrder k = H.subKTreeTotalOrder k :=
  subKTreePredTotalOrder_iso_eq e (kIsoSubgraphEquiv_isSubKTree_iff e k)

/-- Graph isomorphisms preserve the global mean sub-$k$-tree order. -/
theorem Iso.meanSubKTreeOrder_eq (e : G ≃g H) (k : ℕ) :
    G.meanSubKTreeOrder k = H.meanSubKTreeOrder k := by
  rw [meanSubKTreeOrder_def, meanSubKTreeOrder_def, e.subKTreeTotalOrder_eq, e.subKTreeCount_eq]

private theorem image_subset_kIso_iff (e : G ≃g H) (S : Set V) (K : G.Subgraph) :
    e '' S ⊆ (kIsoSubgraphEquiv e K).verts ↔ S ⊆ K.verts :=
  ⟨fun h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
    exact (e.injective hyx) ▸ hy,
   fun h y ⟨x, hx, hy⟩ ↦ ⟨x, h hx, hy⟩⟩

/-- Graph isomorphisms preserve the number of sub-$k$-trees containing `S`. -/
theorem Iso.subKTreeContainingCount_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.subKTreeContainingCount k S = H.subKTreeContainingCount k (e '' S) :=
  Nat.card_congr (Equiv.subtypeEquiv (kIsoSubgraphEquiv e) fun K ↦
    (and_congr (kIsoSubgraphEquiv_isSubKTree_iff e k K) (image_subset_kIso_iff e S K)).symm)

/-- Graph isomorphisms preserve total order over sub-$k$-trees containing `S`. -/
theorem Iso.subKTreeContainingTotalOrder_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.subKTreeContainingTotalOrder k S = H.subKTreeContainingTotalOrder k (e '' S) :=
  subKTreePredTotalOrder_iso_eq e fun K ↦
    and_congr (kIsoSubgraphEquiv_isSubKTree_iff e k K) (image_subset_kIso_iff e S K)

/-- Graph isomorphisms preserve the local mean sub-$k$-tree order at `S`. -/
theorem Iso.localMeanSubKTreeOrder_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.localMeanSubKTreeOrder k S = H.localMeanSubKTreeOrder k (e '' S) := by
  rw [localMeanSubKTreeOrder_def, localMeanSubKTreeOrder_def,
    e.subKTreeContainingTotalOrder_eq k S, e.subKTreeContainingCount_eq k S]

/-- Graph isomorphisms preserve the local mean sub-$k$-tree excess at `S`. -/
theorem Iso.localMeanSubKTreeExcess_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.localMeanSubKTreeExcess k S = H.localMeanSubKTreeExcess k (e '' S) := by
  rw [localMeanSubKTreeExcess_def, localMeanSubKTreeExcess_def, e.localMeanSubKTreeOrder_eq k S]

/-- Graph isomorphisms preserve `notSubKTreeContainingCount`. -/
theorem Iso.notSubKTreeContainingCount_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.notSubKTreeContainingCount k S = H.notSubKTreeContainingCount k (e '' S) :=
  Nat.card_congr (Equiv.subtypeEquiv (kIsoSubgraphEquiv e) fun K ↦
    (and_congr (kIsoSubgraphEquiv_isSubKTree_iff e k K)
      (not_congr (image_subset_kIso_iff e S K))).symm)

/-- Graph isomorphisms preserve `notSubKTreeContainingTotalOrder`. -/
theorem Iso.notSubKTreeContainingTotalOrder_eq (e : G ≃g H) (k : ℕ) (S : Set V) :
    G.notSubKTreeContainingTotalOrder k S = H.notSubKTreeContainingTotalOrder k (e '' S) :=
  subKTreePredTotalOrder_iso_eq e fun K ↦
    and_congr (kIsoSubgraphEquiv_isSubKTree_iff e k K) (not_congr (image_subset_kIso_iff e S K))

end IsoInvariance

end SubKTreeMeanDefs

section CharacteristicShift

variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- The number of sub-$k$-trees of `G` containing a $k$-clique `C` equals the number of rooted
subtrees of `G.characteristicTree C` at `none`. -/
theorem IsInductiveKTree.subKTreeContainingCount_eq_characteristicTree (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.subKTreeContainingCount k C = (G.characteristicTree C).rootedSubtreeCount none :=
  Nat.card_congr (hG.subKTreeContainingEquiv hC hCcard)

/-- The total vertex order of sub-$k$-trees of `G` containing a $k$-clique `C` shifts by
`(k - 1) * N(G; C)` under `G.characteristicTree C`. -/
theorem IsInductiveKTree.subKTreeContainingTotalOrder_eq_characteristicTree
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.subKTreeContainingTotalOrder k C =
      (G.characteristicTree C).rootedSubtreeTotalOrder none +
        (k - 1) * G.subKTreeContainingCount k C := by
  classical
  have := hG.finite
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} := Fintype.ofFinite _
  let _ : Fintype {H' : (G.characteristicTree C).Subgraph // H'.IsSubtree ∧ none ∈ H'.verts} :=
    Fintype.ofFinite _
  rw [subKTreeContainingTotalOrder_eq_sum, rootedSubtreeTotalOrder_eq_sum,
    subKTreeContainingCount_def, Nat.card_eq_fintype_card,
    Fintype.sum_equiv (hG.subKTreeContainingEquiv hC hCcard) _
      (fun H' ↦ Nat.card H'.1.verts + (k - 1))
      (fun H ↦ hG.card_subKTreeContainingEquiv hC hCcard H),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Fintype.card_congr (hG.subKTreeContainingEquiv hC hCcard)]

/-- **Stephens–Oellermann Lemma 11 (`SO18`)**:
`G.localMeanSubKTreeOrder k C = (G.characteristicTree C).localMeanSubtreeOrder none + (k - 1)`. -/
theorem IsInductiveKTree.localMeanSubKTreeOrder_eq_characteristicTree (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.localMeanSubKTreeOrder k C =
      (G.characteristicTree C).localMeanSubtreeOrder none + ((k : ℝ) - 1) := by
  have hk1 := hG.one_le
  have hN : (G.subKTreeContainingCount k C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hG.one_le_subKTreeContainingCount C))
  rw [localMeanSubKTreeOrder_def, localMeanSubtreeOrder_def,
    hG.subKTreeContainingTotalOrder_eq_characteristicTree hC hCcard,
    hG.subKTreeContainingCount_eq_characteristicTree hC hCcard]
  push_cast [hk1]
  rw [add_div, mul_div_cancel_right₀ _ (by rwa [← hG.subKTreeContainingCount_eq_characteristicTree
    hC hCcard])]

/-- **Stephens–Oellermann Theorem 12 (`SO18`)**: for any $k$-tree `G` and $k$-clique `C`,
`(Nat.card V + k) / 2 ≤ G.localMeanSubKTreeOrder k C`. -/
theorem IsInductiveKTree.half_add_k_le_localMeanSubKTreeOrder (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    ((Nat.card V : ℝ) + k) / 2 ≤ G.localMeanSubKTreeOrder k C := by
  classical
  have := hG.finite
  have hk1 := hG.one_le
  have hkle := hG.le_card
  have hT := hG.isTree_characteristicTree hC hCcard
  have hjam := hT.jamison_average_1983 none
  let _ : Fintype {v : V // v ∉ C} := Fintype.ofFinite _
  have hdiff_card : Nat.card {v : V // v ∉ C} = Nat.card (Set.univ \ C : Set V) :=
    Nat.card_congr
      (Equiv.subtypeEquivRight fun x ↦ ⟨fun hx ↦ ⟨Set.mem_univ x, hx⟩, fun hx ↦ hx.2⟩)
  have hcard : Nat.card (CharacteristicVertex C) = Nat.card V - k + 1 := by
    change Nat.card (Option {v : V // v ∉ C}) = Nat.card V - k + 1
    rw [Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, hdiff_card,
      Nat.card_coe_set_eq, Set.ncard_sdiff' (Set.subset_univ C), Set.ncard_univ, hCcard]
  rw [hcard] at hjam
  rw [hG.localMeanSubKTreeOrder_eq_characteristicTree hC hCcard]
  have h1 : ((Nat.card V - k + 1 : ℕ) : ℝ) = (Nat.card V : ℝ) - k + 1 := by
    push_cast [hkle]; rfl
  rw [h1] at hjam
  linarith

private lemma characteristicTree_adj_none_some (hG : G.IsInductiveKTree k) (C : Set V)
    (v : {v : V // v ∉ C}) :
    (G.characteristicTree C).Adj none (some v) ↔ v.1 ∈ G.kCliqueNeighbors C := by
  have := hG.finite
  have hpos := Nat.card_pos_iff.mpr ⟨hG.nonempty, hG.finite⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [characteristicTree_def, hn]; rfl

/-- **Luo–Xu Theorem 33 (`LX23` inclusion monotonicity)**: if `v ∈ G.kCliqueNeighbors C`, then
`G.localMeanSubKTreeOrder k C < G.localMeanSubKTreeOrder k (insert v C)`. -/
theorem IsInductiveKTree.localMeanSubKTreeOrder_lt_insert_of_kCliqueNeighbors
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {v : V} (hv : v ∈ G.kCliqueNeighbors C) :
    G.localMeanSubKTreeOrder k C < G.localMeanSubKTreeOrder k (insert v C) := by
  classical
  have := hG.finite
  have hk1 := hG.one_le
  have hT := hG.isTree_characteristicTree hC hCcard
  let u : CharacteristicVertex C := some ⟨v, hv.1⟩
  have hadj : (G.characteristicTree C).Adj none u :=
    (characteristicTree_adj_none_some hG C ⟨v, hv.1⟩).mpr hv
  let eIns : {H : G.Subgraph // H.IsSubKTree k ∧ insert v C ⊆ H.verts} ≃
      {H' : (G.characteristicTree C).Subgraph // H'.IsSubtree ∧ none ∈ H'.verts ∧ u ∈ H'.verts} :=
    { toFun := fun H ↦
        let H₀ : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} :=
          ⟨H.1, H.2.1, (Set.subset_insert v C).trans H.2.2⟩
        let H' := hG.subKTreeContainingEquiv hC hCcard H₀
        ⟨H'.1, H'.2.1, H'.2.2,
          Or.inr ⟨⟨v, hv.1⟩, H.2.2 (Set.mem_insert v C), rfl⟩⟩
      invFun := fun H' ↦
        let H := (hG.subKTreeContainingEquiv hC hCcard).symm ⟨H'.1, H'.2.1, H'.2.2.1⟩
        ⟨H.1, H.2.1, Set.insert_subset (Or.inr ⟨hv.1, H'.2.2.2⟩) H.2.2⟩
      left_inv := fun H ↦ Subtype.ext <| by
        dsimp only
        have hinv := (hG.subKTreeContainingEquiv hC hCcard).left_inv
          ⟨H.1, H.2.1, (Set.subset_insert v C).trans H.2.2⟩
        exact congrArg (fun x : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} ↦ x.1) hinv
      right_inv := fun H' ↦ Subtype.ext <| by
        dsimp only
        have hinv := (hG.subKTreeContainingEquiv hC hCcard).right_inv
          ⟨H'.1, H'.2.1, H'.2.2.1⟩
        exact congrArg
          (fun x : {H' : (G.characteristicTree C).Subgraph // H'.IsSubtree ∧ none ∈ H'.verts} ↦
            x.1) hinv }
  have hcard_ins : ∀ H : {H : G.Subgraph // H.IsSubKTree k ∧ insert v C ⊆ H.verts},
      Nat.card H.1.verts = Nat.card (eIns H).1.verts + (k - 1) := fun H ↦
    hG.card_subKTreeContainingEquiv hC hCcard ⟨H.1, H.2.1, (Set.subset_insert v C).trans H.2.2⟩
  have hcnt : G.subKTreeContainingCount k (insert v C) =
      (G.characteristicTree C).edgeRootedSubtreeCount none u :=
    Nat.card_congr eIns
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ insert v C ⊆ H.verts} := Fintype.ofFinite _
  let _ : Fintype {H' : (G.characteristicTree C).Subgraph //
      H'.IsSubtree ∧ none ∈ H'.verts ∧ u ∈ H'.verts} := Fintype.ofFinite _
  have htot : G.subKTreeContainingTotalOrder k (insert v C) =
      (G.characteristicTree C).edgeRootedSubtreeTotalOrder none u +
        (k - 1) * (G.characteristicTree C).edgeRootedSubtreeCount none u := by
    rw [subKTreeContainingTotalOrder_eq_sum, edgeRootedSubtreeTotalOrder_eq_sum,
      edgeRootedSubtreeCount_def, Nat.card_eq_fintype_card,
      Fintype.sum_equiv eIns _ (fun H' ↦ Nat.card H'.1.verts + (k - 1)) hcard_ins,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hNpos : (0 : ℝ) < (G.characteristicTree C).edgeRootedSubtreeCount none u := by
    rw [← hcnt]; exact Nat.cast_pos.mpr (hG.one_le_subKTreeContainingCount _)
  have hmu_ins : G.localMeanSubKTreeOrder k (insert v C) =
      (G.characteristicTree C).edgeLocalMeanSubtreeOrder none u + ((k : ℝ) - 1) := by
    rw [localMeanSubKTreeOrder_def, edgeLocalMeanSubtreeOrder_def, htot, hcnt]
    push_cast [hk1]
    rw [add_div, mul_div_cancel_right₀ _ hNpos.ne']
  rw [hG.localMeanSubKTreeOrder_eq_characteristicTree hC hCcard, hmu_ins]
  linarith [hT.localMeanSubtreeOrder_lt_edgeLocalMeanSubtreeOrder hadj]

end CharacteristicShift

section BranchDecomposition

variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- Type of sub-$k$-trees of a clique branch `G.kCliqueBranch C v c` containing the adjacent
$k$-clique `Subtype.val ⁻¹' adjKClique C v c`. -/
abbrev BranchSubKTree (G : SimpleGraph V) (k : ℕ) (C : Set V) (v c : V) :=
  {H' : (G.kCliqueBranch C v c).coe.Subgraph //
    H'.IsSubKTree k ∧ Subtype.val ⁻¹' adjKClique C v c ⊆ H'.verts}

private lemma isSubKTree_induce_image_coe {U : Type*} {G₀ : SimpleGraph U} {k : ℕ}
    (H : G₀.Subgraph) (hHind : H.IsInduced)
    (S : Set H.verts) (hS : ((⊤ : H.coe.Subgraph).induce S).IsSubKTree k) :
    ((⊤ : G₀.Subgraph).induce (Subtype.val '' S)).IsSubKTree k := by
  have h := (subgraph_induce_coe_isSubKTree (k := k) H
    (fun _ _ ha hb hadj ↦ (hHind.adj (a := ⟨_, ha⟩) (b := ⟨_, hb⟩)).mpr hadj)
    (Subtype.val '' S) (Subtype.coe_image_subset _ _)).mp
  rw [Set.preimage_image_eq _ Subtype.val_injective] at h
  exact h hS

private lemma isSubKTree_induce_preimage_coe {U : Type*} {G₀ : SimpleGraph U} {k : ℕ}
    (hG₀ : G₀.IsInductiveKTree k) (H : G₀.Subgraph) (hHind : H.IsInduced)
    {K : G₀.Subgraph} (hK : K.IsSubKTree k) (hKH : K.verts ⊆ H.verts) :
    ((⊤ : H.coe.Subgraph).induce (Subtype.val ⁻¹' K.verts)).IsSubKTree k := by
  refine (subgraph_induce_coe_isSubKTree H
    (fun _ _ ha hb hadj ↦ (hHind.adj (a := ⟨_, ha⟩) (b := ⟨_, hb⟩)).mpr hadj)
    K.verts hKH).mpr ?_
  rwa [top_induce_eq_of_isInduced hG₀ hK]

private lemma isSubKTree_induce_biUnion_loc {U : Type*} {G₀ : SimpleGraph U} {k : ℕ}
    (hG₀ : G₀.IsInductiveKTree k) {I : Set U} (hIfin : I.Finite) {A₀ : Set U} (F K : U → Set U)
    (hA₀ : ((⊤ : G₀.Subgraph).induce A₀).IsSubKTree k)
    (hK : ∀ i ∈ I, G₀.IsClique (K i) ∧ (K i).ncard = k ∧ K i ⊆ A₀)
    (hF : ∀ i ∈ I, ((⊤ : G₀.Subgraph).induce (K i ∪ F i)).IsSubKTree k)
    (hcl : ∀ i ∈ I, ∀ x ∈ F i \ K i, ∀ y ∈ A₀ ∪ ⋃ j ∈ I \ {i}, F j, G₀.Adj x y → y ∈ K i) :
    ((⊤ : G₀.Subgraph).induce (A₀ ∪ ⋃ i ∈ I, F i)).IsSubKTree k := by
  classical
  suffices h : ∀ (m : ℕ) (J : Set U), J ⊆ I → J.ncard ≤ m →
      ((⊤ : G₀.Subgraph).induce (A₀ ∪ ⋃ i ∈ J, F i)).IsSubKTree k from
    h I.ncard I Set.Subset.rfl le_rfl
  intro m; induction m with
  | zero =>
    intro J hJI hlen
    have hJ : J = ∅ := (Set.ncard_eq_zero (hs := hIfin.subset hJI)).mp (by omega)
    subst hJ; simpa using hA₀
  | succ m ih =>
    intro J hJI hlen; by_cases hJ : J = ∅; · subst hJ; simpa using hA₀
    obtain ⟨i, hiJ⟩ := Set.nonempty_iff_ne_empty.mpr hJ
    obtain ⟨hKi, hKicard, hKiA⟩ := hK i (hJI hiJ)
    have hlen' : (J \ {i}).ncard ≤ m := by
      have := Set.ncard_sdiff_singleton_add_one hiJ (hIfin.subset hJI); omega
    have hunion : A₀ ∪ ⋃ j ∈ J, F j = (A₀ ∪ ⋃ j ∈ J \ {i}, F j) ∪ (K i ∪ F i) := by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hx.elim (Or.inl ∘ Or.inl) fun ⟨j, hj, hxF⟩ ↦
          if hji : j = i then Or.inr (Or.inr (hji ▸ hxF)) else Or.inl (Or.inr ⟨j, ⟨hj, hji⟩, hxF⟩),
        fun hx ↦ hx.elim (fun hx ↦ hx.elim Or.inl fun ⟨j, hj, hxF⟩ ↦ Or.inr ⟨j, hj.1, hxF⟩)
          fun hx ↦ hx.elim (fun hxK ↦ Or.inl (hKiA hxK)) fun hxF ↦ Or.inr ⟨i, hiJ, hxF⟩⟩
    rw [hunion]; refine isSubKTree_induce_union_of_closed hG₀ hKi hKicard
      (hKiA.trans Set.subset_union_left) Set.subset_union_left
      (ih (J \ {i}) (Set.sdiff_subset.trans hJI) hlen') (hF i (hJI hiJ))
      fun x hx y hy hadj ↦ hcl i (hJI hiJ) x ⟨hx.1.resolve_left hx.2, hx.2⟩ y (by
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hy ⊢
        exact hy.elim Or.inl fun ⟨j, ⟨hjJ, hji⟩, hyF⟩ ↦ Or.inr ⟨j, ⟨hJI hjJ, hji⟩, hyF⟩) hadj

private noncomputable def branchChoiceVerts {k : ℕ} (G : SimpleGraph V) (C : Set V)
    (f : ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1)) :
    Set V :=
  C ∪ ⋃ (v : G.kCliqueNeighbors C), match f v with
    | none => ∅
    | some g => insert v.1 (⋃ c : C, Subtype.val '' (g c).1.verts \ adjKClique C v.1 c.1)

private lemma mem_branchChoiceVerts_kCliqueNeighbor_iff {k : ℕ} (hG : G.IsInductiveKTree k)
    {C : Set V} (hCcard : C.ncard = k)
    (f : ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1))
    (v : G.kCliqueNeighbors C) :
    v.1 ∈ branchChoiceVerts G C f ↔ (f v).isSome := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rcases hv with hvC | hvu
    · exact absurd hvC v.2.1
    · simp only [Set.mem_iUnion] at hvu; obtain ⟨w, hw⟩ := hvu
      cases hfw : f w with
      | none => rw [hfw] at hw; exact hw.elim
      | some g =>
        rw [hfw] at hw
        simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_image] at hw
        have hvw_arm : v.1 ∈ G.kCliqueArm C w.1 := by
          rcases hw with hvw | ⟨c, ⟨y, _, hy⟩, hxK⟩
          · exact hvw ▸ Or.inl rfl
          · exact mem_kCliqueArm_of_mem_sdiff c.2 ⟨hy ▸ y.2, hxK⟩
        have hvw : v = w := Subtype.ext <| by_contra fun hne ↦ by
          have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard v.2 w.2 hne
          rw [Function.onFun, Set.disjoint_left] at hdisj
          exact hdisj (G.mem_kCliqueArm_self C v.1) hvw_arm
        rw [hvw, hfw]; rfl
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hv
    exact Or.inr (Set.mem_iUnion.mpr ⟨v, by rw [hg]; exact Set.mem_insert _ _⟩)

private lemma branchChoiceVerts_inter_branch {k : ℕ} (hG : G.IsInductiveKTree k)
    {C : Set V} (hCcard : C.ncard = k)
    (f : ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1))
    (v : G.kCliqueNeighbors C) (g : ∀ c : C, BranchSubKTree G k C v.1 c.1)
    (hfv : f v = some g) (c : C) :
    branchChoiceVerts G C f ∩ (G.kCliqueBranch C v.1 c.1).verts = Subtype.val '' (g c).1.verts := by
  ext x; simp only [branchChoiceVerts, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_image]
  refine ⟨?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rintro ⟨hxC | ⟨w, hw⟩, hxB⟩
    · have hKx : x ∈ adjKClique C v.1 c.1 := by
        by_contra hnot
        exact notMem_insert_of_mem_kCliqueBranch_sdiff ⟨hxB, hnot⟩ (Set.mem_insert_of_mem _ hxC)
      exact ⟨⟨x, hxB⟩, (g c).2.2 hKx, rfl⟩
    · cases hfw : f w with
      | none => rw [hfw] at hw; exact hw.elim
      | some g' =>
        rw [hfw] at hw
        simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_image] at hw
        have hx_arm : x ∈ G.kCliqueArm C w.1 := by
          rcases hw with hxw | ⟨d, ⟨y, _, hy⟩, hxK⟩
          · exact hxw ▸ Or.inl rfl
          · exact mem_kCliqueArm_of_mem_sdiff d.2 ⟨hy ▸ y.2, hxK⟩
        by_cases hxK : x ∈ adjKClique C v.1 c.1
        · exact ⟨⟨x, hxB⟩, (g c).2.2 hxK, rfl⟩
        · have hwv : w = v := Subtype.ext <| by_contra fun hne ↦ by
            have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard w.2 v.2 hne
            rw [Function.onFun, Set.disjoint_left] at hdisj
            exact hdisj hx_arm (mem_kCliqueArm_of_mem_sdiff c.2 ⟨hxB, hxK⟩)
          subst hwv
          rcases hw with hxw | ⟨d, ⟨y, hy, rfl⟩, hyK⟩
          · exact absurd (hxw ▸ Or.inl rfl) hxK
          · have hdc : d = c := Subtype.ext <|
              hG.eq_of_mem_kCliqueBranch_sdiff hCcard w.2 d.2 c.2 ⟨y.2, hyK⟩ ⟨hxB, hxK⟩
            subst hdc; rw [hfv] at hfw; injection hfw with hgg; subst hgg
            exact ⟨y, hy, rfl⟩
  · subst hyx
    by_cases hyK : y.1 ∈ adjKClique C v.1 c.1
    · rcases hyK with hyK | ⟨hyC, _⟩
      · refine ⟨Or.inr ⟨v, ?_⟩, y.2⟩
        simp only [hfv, Set.mem_insert_iff]; exact Or.inl hyK
      · exact ⟨Or.inl hyC, y.2⟩
    · refine ⟨Or.inr ⟨v, ?_⟩, y.2⟩
      simp only [hfv, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_image]
      exact Or.inr ⟨c, ⟨y, hy, rfl⟩, hyK⟩

private lemma isSubKTree_branchChoiceVerts {k : ℕ} (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (f : ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1)) :
    ((⊤ : G.Subgraph).induce (branchChoiceVerts G C f)).IsSubKTree k := by
  classical
  have := hG.finite
  let I : Set V := {v : V | ∃ hv : v ∈ G.kCliqueNeighbors C, (f ⟨v, hv⟩).isSome}
  let armH : V → Set V := fun v ↦
    if hv : v ∈ G.kCliqueNeighbors C then match f ⟨v, hv⟩ with
      | none => ∅
      | some g => insert v (⋃ c : C, Subtype.val '' (g c).1.verts \ adjKClique C v c.1)
    else ∅
  have harm_some : ∀ (v : G.kCliqueNeighbors C) {g}, f v = some g →
      armH v.1 = insert v.1 (⋃ c : C, Subtype.val '' (g c).1.verts \ adjKClique C v.1 c.1) := by
    intro v g hfg
    dsimp only [armH]
    simp only [v.2, ↓reduceDIte, show f ⟨v.1, v.2⟩ = some g from hfg]
  have hverts_eq : branchChoiceVerts G C f = C ∪ ⋃ v ∈ I, armH v := by
    ext x
    simp only [branchChoiceVerts, Set.mem_union, Set.mem_iUnion]
    refine ⟨fun h ↦ h.elim Or.inl fun ⟨v, hv⟩ ↦ ?_,
      fun h ↦ h.elim Or.inl fun ⟨v, hvI⟩ ↦ ?_⟩
    · cases hfv : f v with
      | none => rw [hfv] at hv; exact hv.elim
      | some g =>
        right; refine ⟨v.1, ⟨⟨v.2, by rw [hfv]; rfl⟩, ?_⟩⟩
        rw [harm_some v hfv]
        rw [hfv] at hv; exact hv
    · obtain ⟨⟨hv_nb, hsome⟩, hxv⟩ := hvI
      right; refine ⟨⟨v, hv_nb⟩, ?_⟩
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsome
      rw [harm_some ⟨v, hv_nb⟩ hg] at hxv
      rw [hg]; exact hxv
  have harm_tree : ∀ v ∈ I, ((⊤ : G.Subgraph).induce (C ∪ armH v)).IsSubKTree k := by
    rintro v ⟨hv_nb, hsome⟩
    obtain ⟨g, hfv⟩ := Option.isSome_iff_exists.mp hsome
    let B : V → Set V := fun c ↦
      if hc : c ∈ C then Subtype.val '' (g ⟨c, hc⟩).1.verts else ∅
    have harm_eq : armH v =
        insert v (⋃ c : C, Subtype.val '' (g c).1.verts \ adjKClique C v c.1) :=
      harm_some ⟨v, hv_nb⟩ hfv
    have hunion_v : C ∪ armH v = insert v C ∪ ⋃ c ∈ C, B c := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with hxC | hxarm
        · exact Or.inl (Or.inr hxC)
        · rw [harm_eq] at hxarm
          rcases hxarm with rfl | hxu
          · exact Or.inl (Or.inl rfl)
          · simp only [Set.mem_iUnion, Set.mem_sdiff] at hxu
            obtain ⟨c, hximg, _⟩ := hxu
            exact Or.inr ⟨c.1, c.2, by simp only [B, c.2, ↓reduceDIte]; exact hximg⟩
      · rcases h with (rfl | hxC) | ⟨c, hcC, hxB⟩
        · exact Or.inr (harm_eq ▸ Set.mem_insert _ _)
        · exact Or.inl hxC
        · simp only [B, hcC, ↓reduceDIte] at hxB
          by_cases hxK : x ∈ adjKClique C v c
          · exact hxK.elim (fun h ↦ Or.inr (by rw [h, harm_eq]; exact Set.mem_insert _ _))
              (fun h ↦ Or.inl h.1)
          · exact Or.inr (harm_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨⟨c, hcC⟩, hxB, hxK⟩))
    rw [hunion_v]
    refine isSubKTree_induce_biUnion_loc hG (Set.toFinite C) B (adjKClique C v)
      (isSubKTree_induce_insert_of_clique_nb hv_nb.1 hC (Set.toFinite C) hCcard Set.Subset.rfl
        (fun a ha ↦ ⟨fun _ ↦ ha, fun haC ↦ hv_nb.2 (Set.mem_insert v C)
          (Set.mem_insert_of_mem v haC) (fun hva ↦ hv_nb.1 (hva ▸ haC))⟩)
        (isSubKTree_top_induce_clique hG.one_le hC hCcard))
      (fun c hc ↦ ⟨isClique_adjKClique hv_nb c, ncard_adjKClique (Set.toFinite C) hCcard hv_nb hc,
        Set.insert_subset_insert Set.sdiff_subset⟩)
      (fun c hc ↦ ?_) (fun c hc x hx y hy hadj ↦ ?_)
    · have hun : adjKClique C v c ∪ B c = Subtype.val '' (g ⟨c, hc⟩).1.verts := by
        simp only [B, hc, ↓reduceDIte]; rw [Set.union_eq_right]
        exact fun x hxK ↦ ⟨⟨x, adjKClique_subset_verts_kCliqueBranch G C v c hxK⟩,
          (g ⟨c, hc⟩).2.2 hxK, rfl⟩
      rw [hun]
      exact isSubKTree_induce_image_coe (G.kCliqueBranch C v c)
        ((hG.isSubKTree_kCliqueBranch hC hCcard hv_nb hc).isInduced hG) _ <| by
          rw [top_induce_eq_of_isInduced
            (hG.isSubKTree_kCliqueBranch hC hCcard hv_nb hc) (g ⟨c, hc⟩).2.1]
          exact (g ⟨c, hc⟩).2.1
    · have hxB : x ∈ (G.kCliqueBranch C v c).verts := by
        have hx' := hx.1; simp only [B, hc, ↓reduceDIte] at hx'
        obtain ⟨y, _, rfl⟩ := hx'; exact y.2
      have hyB := ((hG.kCliqueBranch_sdiff_spec hCcard hv_nb hc).2 x ⟨hxB, hx.2⟩).2 hadj
      rcases hy with (rfl | hyC) | hyU
      · exact Or.inl rfl
      · exact Or.inr ⟨hyC, fun hyc ↦
          (hG.kCliqueBranch_sdiff_spec hCcard hv_nb hc).1 (hyc ▸ hyB)⟩
      · simp only [Set.mem_iUnion] at hyU; obtain ⟨d, hd, hyBd⟩ := hyU
        simp only [B, hd.1, ↓reduceDIte] at hyBd
        obtain ⟨yd, _, rfl⟩ := hyBd
        by_cases hyd_adj : yd.1 ∈ adjKClique C v d
        · exact hyd_adj.elim Or.inl fun h ↦ Or.inr ⟨h.1, fun hyc ↦
            (hG.kCliqueBranch_sdiff_spec hCcard hv_nb hc).1 (hyc ▸ hyB)⟩
        · by_cases hyK_c : yd.1 ∈ adjKClique C v c; · exact hyK_c
          · exact False.elim (hd.2 (Set.mem_singleton_iff.mpr
              (hG.eq_of_mem_kCliqueBranch_sdiff hCcard hv_nb hd.1 hc
                ⟨yd.2, hyd_adj⟩ ⟨hyB, hyK_c⟩)))
  have harm_sub : ∀ {v z : V}, v ∈ I → z ∈ armH v → z ∈ G.kCliqueArm C v := by
    rintro v z ⟨hv_nb, hsome⟩ hz
    obtain ⟨g, hfv⟩ := Option.isSome_iff_exists.mp hsome
    rw [harm_some ⟨v, hv_nb⟩ hfv] at hz
    simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_image] at hz
    rcases hz with rfl | ⟨c, ⟨y, _, rfl⟩, hyK⟩; · exact Or.inl rfl
    · exact mem_kCliqueArm_of_mem_sdiff c.2 ⟨y.2, hyK⟩
  rw [hverts_eq]; refine isSubKTree_induce_biUnion_loc hG (Set.toFinite I) armH (fun _ ↦ C)
    (isSubKTree_top_induce_clique hG.one_le hC hCcard) (fun _ _ ↦ ⟨hC, hCcard, Set.Subset.rfl⟩)
    harm_tree fun v hv x hx y hy hadj ↦ ?_
  rcases hy with hyC | hyU; · exact hyC
  · simp only [Set.mem_iUnion] at hyU; obtain ⟨w, hw, hy_arm'⟩ := hyU
    exact False.elim (hG.not_adj_kCliqueArm hCcard hv.1 hw.1.1 (Ne.symm hw.2)
      (harm_sub hv hx.1) (harm_sub hw.1 hy_arm') hadj)

/-- **Branch-choice bijection for sub-$k$-trees containing `C`**:
sub-$k$-trees of `G` containing `C` biject with independent choices for each
`v ∈ G.kCliqueNeighbors C` of either `none` or `some g` choosing a sub-$k$-tree `g c` inside
each branch `G.kCliqueBranch C v c` (`c ∈ C`) containing `adjKClique C v c`. -/
noncomputable def IsInductiveKTree.subKTreeContainingEquivBranchChoice (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} ≃
      ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1) where
  toFun H v := by
    classical
    exact if hv : v.1 ∈ H.1.verts then
      some fun c ↦
        have hInf := hG.isSubKTree_inf_kCliqueBranch hC hCcard H.2.1 H.2.2 ⟨hv, v.2⟩ c.2
        ⟨(⊤ : (G.kCliqueBranch C v.1 c.1).coe.Subgraph).induce
            (Subtype.val ⁻¹' (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts),
          isSubKTree_induce_preimage_coe hG (G.kCliqueBranch C v.1 c.1)
            ((hG.isSubKTree_kCliqueBranch hC hCcard v.2 c.2).isInduced hG)
            hInf.1 Set.inter_subset_right,
          fun x hx ↦ hInf.2 hx⟩
    else none
  invFun f :=
    ⟨(⊤ : G.Subgraph).induce (branchChoiceVerts G C f),
      isSubKTree_branchChoiceVerts hG hC hCcard f, fun _ hx ↦ Or.inl hx⟩
  left_inv H := by
    classical
    apply Subtype.ext
    have hverts : branchChoiceVerts G C (fun v ↦ if hv : v.1 ∈ H.1.verts then
        some fun c ↦ ⟨(⊤ : (G.kCliqueBranch C v.1 c.1).coe.Subgraph).induce
          (Subtype.val ⁻¹' (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts),
          isSubKTree_induce_preimage_coe hG (G.kCliqueBranch C v.1 c.1)
            ((hG.isSubKTree_kCliqueBranch hC hCcard v.2 c.2).isInduced hG)
            (hG.isSubKTree_inf_kCliqueBranch hC hCcard H.2.1 H.2.2 ⟨hv, v.2⟩ c.2).1
            Set.inter_subset_right,
          fun x hx ↦ (hG.isSubKTree_inf_kCliqueBranch hC hCcard H.2.1 H.2.2 ⟨hv, v.2⟩ c.2).2 hx⟩
        else none) = H.1.verts := by
      ext x; simp only [branchChoiceVerts, Set.mem_union, Set.mem_iUnion]
      refine ⟨?_, fun hxH ↦ ?_⟩
      · rintro (hxC | ⟨v, hv⟩)
        · exact H.2.2 hxC
        · split_ifs at hv with hvH
          · rcases hv with rfl | hxu; · exact hvH
            · simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_image] at hxu
              obtain ⟨c, ⟨y, hy, rfl⟩, _⟩ := hxu; exact hy.1
          · exact hv.elim
      · by_cases hxC : x ∈ C; · exact Or.inl hxC
        · right; obtain ⟨v, hv_nb, c, hcC, hxv | hx_tail⟩ :=
            hG.exists_kCliqueBranch_of_notMem hC hCcard hxC
          · refine ⟨⟨v, hv_nb⟩, ?_⟩
            split_ifs with h; · exact Or.inl hxv
            · exact absurd (hxv ▸ hxH) h
          · have hvH : v ∈ H.1.verts := hG.mem_kCliqueNeighbors_of_mem_kCliqueBranch_sdiff
              hC hCcard H.2.1 H.2.2 hv_nb hcC hx_tail hxH
            refine ⟨⟨v, hv_nb⟩, ?_⟩
            split_ifs with h
            · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨c, hcC⟩,
                ⟨⟨⟨x, hx_tail.1⟩, ⟨hxH, hx_tail.1⟩, rfl⟩, hx_tail.2⟩⟩)
            · exact absurd hvH h
    exact (isSubKTree_branchChoiceVerts hG hC hCcard _).eq_of_verts_eq hG H.2.1 hverts
  right_inv f := by
    classical
    funext v; dsimp only
    have hmem := mem_branchChoiceVerts_kCliqueNeighbor_iff hG hCcard f v
    cases hfv : f v with
    | none =>
      have hv_not : v.1 ∉ branchChoiceVerts G C f := fun h ↦ by simp [hmem, hfv] at h
      split_ifs with h; · exact absurd h hv_not
      · rfl
    | some g =>
      have hv_in : v.1 ∈ branchChoiceVerts G C f := hmem.mpr (by simp [hfv])
      split_ifs with h; swap; · exact absurd hv_in h
      congr 1; funext c; apply Subtype.ext
      let hg_sub := g c
      have heq_verts : Subtype.val ⁻¹' (((⊤ : G.Subgraph).induce (branchChoiceVerts G C f) ⊓
          G.kCliqueBranch C v.1 c.1).verts) = hg_sub.1.verts := by
        ext y
        change y.1 ∈ branchChoiceVerts G C f ∩ (G.kCliqueBranch C v.1 c.1).verts ↔
          y ∈ hg_sub.1.verts
        rw [branchChoiceVerts_inter_branch hG hCcard f v g hfv c]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ (Subtype.ext hzy) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hGBr := hG.isSubKTree_kCliqueBranch hC hCcard v.2 c.2
      have hB_ind := isSubKTree_induce_preimage_coe hG (G.kCliqueBranch C v.1 c.1)
        (hGBr.isInduced hG) (hG.isSubKTree_inf_kCliqueBranch hC hCcard
          (isSubKTree_branchChoiceVerts hG hC hCcard f) (fun _ hx ↦ Or.inl hx) ⟨hv_in, v.2⟩ c.2).1
        Set.inter_subset_right
      exact hB_ind.eq_of_verts_eq hGBr hg_sub.2.1 heq_verts

/-- Membership of `v` in `H.verts` corresponds to `isSome` under
`IsInductiveKTree.subKTreeContainingEquivBranchChoice`. -/
theorem IsInductiveKTree.subKTreeContainingEquivBranchChoice_isSome (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (H : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts}) (v : G.kCliqueNeighbors C) :
    (hG.subKTreeContainingEquivBranchChoice hC hCcard H v).isSome ↔ v.1 ∈ H.1.verts := by
  classical
  simp only [subKTreeContainingEquivBranchChoice, Equiv.coe_fn_mk]
  split_ifs with hv <;> simp [hv]

/-- Additive vertex-cardinality decomposition under
`IsInductiveKTree.subKTreeContainingEquivBranchChoice`. -/
theorem IsInductiveKTree.subKTreeContainingEquivBranchChoice_card_verts (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    [Fintype (G.kCliqueNeighbors C)] [Fintype C]
    (H : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts}) :
    Nat.card H.1.verts = k + ∑ v : G.kCliqueNeighbors C,
      match hG.subKTreeContainingEquivBranchChoice hC hCcard H v with
      | none => 0
      | some g => 1 + ∑ c : C, (Nat.card (g c).1.verts - k) := by
  classical
  have := hG.finite
  rw [hG.ncard_verts_eq_of_clique_subset hC hCcard H.2.1 H.2.2]
  congr 1
  have hrhs1 : (∑ v : G.kCliqueNeighbors C,
      match hG.subKTreeContainingEquivBranchChoice hC hCcard H v with
      | none => 0
      | some g => 1 + ∑ c : C, (Nat.card (g c).1.verts - k)) =
      ∑ v : G.kCliqueNeighbors C,
        if v.1 ∈ H.1.verts then 1 + ∑ c : C,
          (Nat.card (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts - k) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [subKTreeContainingEquivBranchChoice, Equiv.coe_fn_mk]
    split_ifs with hv
    · dsimp only; congr 1; refine Finset.sum_congr rfl fun c _ ↦ congrArg (· - k) ?_
      have hsub : (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts ⊆ (G.kCliqueBranch C v.1 c.1).verts :=
        Set.inter_subset_right
      conv_lhs =>
        rw [Subgraph.induce_verts, Nat.card_coe_set_eq,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
      conv_rhs => rw [Nat.card_coe_set_eq]
      exact congrArg Set.ncard (Set.image_preimage_eq_of_subset
        fun (x : V) (hx : x ∈ (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts) ↦ ⟨⟨x, hsub hx⟩, rfl⟩)
    · rfl
  have hrhs2 : (∑ v : G.kCliqueNeighbors C,
      if v.1 ∈ H.1.verts then 1 + ∑ c : C,
        (Nat.card (H.1 ⊓ G.kCliqueBranch C v.1 c.1).verts - k) else 0) =
      ∑ v ∈ (Set.toFinite (G.kCliqueNeighbors C)).toFinset,
        if v ∈ H.1.verts then 1 + ∑ c : C,
          (Nat.card (H.1 ⊓ G.kCliqueBranch C v c.1).verts - k) else 0 :=
    (Finset.sum_subtype (Set.toFinite (G.kCliqueNeighbors C)).toFinset
      (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun v ↦ if v ∈ H.1.verts then 1 + ∑ c : C,
        (Nat.card (H.1 ⊓ G.kCliqueBranch C v c.1).verts - k) else 0)).symm
  rw [hrhs1, hrhs2, finsum_mem_eq_finite_toFinset_sum (hs := Set.toFinite _)]
  let s₁ := (Set.toFinite (H.1.verts ∩ G.kCliqueNeighbors C)).toFinset
  let s₂ := (Set.toFinite (G.kCliqueNeighbors C)).toFinset
  have hsub12 : s₁ ⊆ s₂ := fun v hv ↦ by
    dsimp [s₁, s₂] at hv ⊢
    rw [Set.Finite.mem_toFinset] at hv ⊢; exact hv.2
  rw [← Finset.sum_subset (s₁ := s₁) (s₂ := s₂) hsub12 fun v hv hv_not ↦ by
    dsimp [s₁, s₂] at hv hv_not
    rw [Set.Finite.mem_toFinset] at hv hv_not
    split_ifs with hvH
    · exact False.elim (hv_not ⟨hvH, hv⟩)
    · rfl]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  dsimp [s₁] at hv
  rw [Set.Finite.mem_toFinset] at hv
  split_ifs with hvH
  · congr 1
    rw [finsum_mem_eq_finite_toFinset_sum (hs := Set.toFinite _)]
    exact Finset.sum_subtype (Set.toFinite C).toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ Nat.card (H.1 ⊓ G.kCliqueBranch C v c).verts - k)
  · exact False.elim (hvH hv.1)

/-- **Recursive product formula (`rec:number-of-sub-$k$-trees`)**:
`G.subKTreeContainingCount k C = ∏ v ∈ N(C), (1 + ∏ c ∈ C, N(B_{v,c}; K_{v,c}))`. -/
theorem IsInductiveKTree.subKTreeContainingCount_eq_prod_branches [Finite V]
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.subKTreeContainingCount k C =
      ∏ v ∈ (Set.toFinite (G.kCliqueNeighbors C)).toFinset,
        (1 + ∏ c ∈ (Set.toFinite C).toFinset,
          (G.kCliqueBranch C v c).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v c)) := by
  classical
  have := hG.finite
  let _ : Fintype (G.kCliqueNeighbors C) := (Set.toFinite _).fintype
  let _ : Fintype C := (Set.toFinite C).fintype
  have hopt : ∀ v : G.kCliqueNeighbors C,
      Nat.card (Option (∀ c : C, BranchSubKTree G k C v.1 c.1)) =
        1 + ∏ c ∈ (Set.toFinite C).toFinset,
          (G.kCliqueBranch C v.1 c).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v.1 c) := fun v ↦ by
    let _ : ∀ c : C, Fintype (BranchSubKTree G k C v.1 c.1) := fun c ↦ by
      let _ : Fintype (G.kCliqueBranch C v.1 c.1).verts := (Set.toFinite _).fintype
      exact Fintype.ofFinite _
    let _ : Fintype (∀ c : C, BranchSubKTree G k C v.1 c.1) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, add_comm 1, ← Nat.card_eq_fintype_card,
      Nat.card_pi]
    congr 1
    exact (Finset.prod_subtype (Set.toFinite C).toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ (G.kCliqueBranch C v.1 c).coe.subKTreeContainingCount k
        (Subtype.val ⁻¹' adjKClique C v.1 c))).symm
  let _ : ∀ v : G.kCliqueNeighbors C,
      Fintype (Option (∀ c : C, BranchSubKTree G k C v.1 c.1)) := fun v ↦ by
    let _ : ∀ c : C, Fintype (BranchSubKTree G k C v.1 c.1) := fun c ↦ by
      let _ : Fintype (G.kCliqueBranch C v.1 c.1).verts := (Set.toFinite _).fintype
      exact Fintype.ofFinite _
    exact Fintype.ofFinite _
  let _ : Fintype (∀ v : G.kCliqueNeighbors C,
      Option (∀ c : C, BranchSubKTree G k C v.1 c.1)) := Fintype.ofFinite _
  have hprod : (∏ v : G.kCliqueNeighbors C,
      Nat.card (Option (∀ c : C, BranchSubKTree G k C v.1 c.1))) =
      ∏ v : G.kCliqueNeighbors C,
        (1 + ∏ c ∈ (Set.toFinite C).toFinset,
          (G.kCliqueBranch C v.1 c).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v.1 c)) :=
    Finset.prod_congr rfl fun v _ ↦ hopt v
  rw [subKTreeContainingCount_def,
    Nat.card_congr (hG.subKTreeContainingEquivBranchChoice hC hCcard),
    Nat.card_pi, hprod]
  exact (Finset.prod_subtype (Set.toFinite (G.kCliqueNeighbors C)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)
    (fun v ↦ 1 + ∏ c ∈ (Set.toFinite C).toFinset,
      (G.kCliqueBranch C v c).coe.subKTreeContainingCount k
        (Subtype.val ⁻¹' adjKClique C v c))).symm

/-- **Recursive excess sum formula (`eq:mu_bullet(TC)`)**:
`G.localMeanSubKTreeExcess k C` decomposes as a sum over `v ∈ G.kCliqueNeighbors C` of
`(∏ N_{v,c}) / (1 + ∏ N_{v,c}) * (1 + ∑ μ^\bullet_{v,c})`. -/
theorem IsInductiveKTree.localMeanSubKTreeExcess_eq_sum_branches [Finite V]
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.localMeanSubKTreeExcess k C =
      ∑ v ∈ (Set.toFinite (G.kCliqueNeighbors C)).toFinset,
        ((∏ c ∈ (Set.toFinite C).toFinset,
            ((G.kCliqueBranch C v c).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v c) : ℝ)) /
          (1 + ∏ c ∈ (Set.toFinite C).toFinset,
            ((G.kCliqueBranch C v c).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v c) : ℝ))) *
          (1 + ∑ c ∈ (Set.toFinite C).toFinset,
            (G.kCliqueBranch C v c).coe.localMeanSubKTreeExcess k
              (Subtype.val ⁻¹' adjKClique C v c)) := by
  classical
  have := hG.finite
  let _ : Fintype (G.kCliqueNeighbors C) := (Set.toFinite _).fintype
  let _ : Fintype C := (Set.toFinite C).fintype
  let _ : ∀ v : G.kCliqueNeighbors C, ∀ c : C, Fintype (BranchSubKTree G k C v.1 c.1) :=
    fun v c ↦ by
      let _ : Fintype (G.kCliqueBranch C v.1 c.1).verts := (Set.toFinite _).fintype
      exact Fintype.ofFinite _
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} := Fintype.ofFinite _
  let F := ∀ v : G.kCliqueNeighbors C, Option (∀ c : C, BranchSubKTree G k C v.1 c.1)
  let _ : Fintype F := Fintype.ofFinite _
  let e := hG.subKTreeContainingEquivBranchChoice hC hCcard
  let optVerts : ∀ v : G.kCliqueNeighbors C,
      Option (∀ c : C, BranchSubKTree G k C v.1 c.1) → ℕ
    | _, none => 0
    | _, some g => 1 + ∑ c : C, (Nat.card (g c).1.verts - k)
  have htot : G.subKTreeContainingTotalOrder k C = k * G.subKTreeContainingCount k C +
      ∑ v : G.kCliqueNeighbors C, ∑ f : F, optVerts v (f v) := by
    rw [subKTreeContainingTotalOrder_eq_sum,
      Finset.sum_congr rfl fun H _ ↦
        hG.subKTreeContainingEquivBranchChoice_card_verts hC hCcard H,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, ← subKTreeContainingCount_def, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ Fintype.sum_equiv e _ _
      fun H ↦ by dsimp only [e]; cases hG.subKTreeContainingEquivBranchChoice hC hCcard H v <;> rfl
  have hterm : ∀ v₀ : G.kCliqueNeighbors C,
      ((∑ f : F, optVerts v₀ (f v₀) : ℕ) : ℝ) / (G.subKTreeContainingCount k C : ℝ) =
        ((∏ c : C, ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ)) /
          (1 + ∏ c : C, ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ))) *
          (1 + ∑ c : C, (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1)) := fun v₀ ↦ by
    let split := Equiv.piSplitAt v₀
      (fun v : G.kCliqueNeighbors C ↦ Option (∀ c : C, BranchSubKTree G k C v.1 c.1))
    let Rest := ∀ v : {v : G.kCliqueNeighbors C // v ≠ v₀},
      Option (∀ c : C, BranchSubKTree G k C v.1.1 c.1)
    let _ : Fintype Rest := Fintype.ofFinite _
    let G0 := ∀ c : C, BranchSubKTree G k C v₀.1 c.1
    let _ : Fintype G0 := Fintype.ofFinite _
    have hsplit_sum : (∑ f : F, optVerts v₀ (f v₀)) =
        (Nat.card G0 + ∑ c : C,
          ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingTotalOrder k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) -
            k * (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1)) *
          (Nat.card G0 / (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1))) * Nat.card Rest := by
      rw [Fintype.sum_equiv split (fun f ↦ optVerts v₀ (f v₀))
          (fun p ↦ optVerts v₀ p.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [← Finset.mul_sum, mul_comm (Nat.card Rest)]; congr 1
      rw [Fintype.sum_option]; dsimp only [optVerts]; rw [zero_add]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      let splitC := Equiv.piSplitAt c₀ (fun c : C ↦ BranchSubKTree G k C v₀.1 c.1)
      let RestC := ∀ c : {c : C // c ≠ c₀}, BranchSubKTree G k C v₀.1 c.1.1
      let _ : Fintype RestC := Fintype.ofFinite _
      have hG0_prod : Nat.card G0 =
          (G.kCliqueBranch C v₀.1 c₀.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c₀.1) * Nat.card RestC := by
        rw [Nat.card_congr splitC, Nat.card_prod, subKTreeContainingCount_def]
      have hsum_c₀ : (∑ g : G0, (Nat.card (g c₀).1.verts - k)) =
          ((G.kCliqueBranch C v₀.1 c₀.1).coe.subKTreeContainingTotalOrder k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c₀.1) -
            k * (G.kCliqueBranch C v₀.1 c₀.1).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c₀.1)) * Nat.card RestC := by
        rw [Fintype.sum_equiv splitC (fun g ↦ Nat.card (g c₀).1.verts - k)
            (fun p ↦ Nat.card p.1.1.verts - k) (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
        rw [← Finset.mul_sum, mul_comm (Nat.card RestC)]; congr 1
        have hge : ∀ H' : BranchSubKTree G k C v₀.1 c₀.1, k ≤ Nat.card H'.1.verts :=
          fun H' ↦ H'.2.1.le_card
        have h1 := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun H' : BranchSubKTree G k C v₀.1 c₀.1 ↦ Nat.card H'.1.verts - k)
          (g := fun _ : BranchSubKTree G k C v₀.1 c₀.1 ↦ k)
        simp_rw [Nat.sub_add_cancel (hge _)] at h1
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ k,
          ← Nat.card_eq_fintype_card, ← subKTreeContainingCount_def] at h1
        let _ : Fintype (G.kCliqueBranch C v₀.1 c₀.1).verts := (Set.toFinite _).fintype
        rw [← subKTreeContainingTotalOrder_eq_sum] at h1
        exact Nat.eq_sub_of_add_eq h1.symm
      have hNc₀_pos : 0 < (G.kCliqueBranch C v₀.1 c₀.1).coe.subKTreeContainingCount k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c₀.1) :=
        (hG.isSubKTree_kCliqueBranch hC hCcard v₀.2 c₀.2).one_le_subKTreeContainingCount _
      rw [hsum_c₀, hG0_prod, Nat.mul_div_cancel_left _ hNc₀_pos]
    have hsplit_card : G.subKTreeContainingCount k C = (1 + Nat.card G0) * Nat.card Rest := by
      rw [subKTreeContainingCount_def, Nat.card_congr e, Nat.card_congr split, Nat.card_prod]
      congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_option, add_comm 1,
        ← Nat.card_eq_fintype_card]
    have hG0_eq : Nat.card G0 = ∏ c : C, (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
        (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := by
      rw [Nat.card_pi]; rfl
    have hRest_pos : (0 : ℝ) < Nat.card Rest := by
      rw [Nat.cast_pos, Nat.card_pos_iff]; exact ⟨⟨fun _ ↦ none⟩, inferInstance⟩
    have hNc_pos : ∀ c : C, (0 : ℝ) < (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
        (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := fun c ↦
      Nat.cast_pos.mpr
        ((hG.isSubKTree_kCliqueBranch hC hCcard v₀.2 c.2).one_le_subKTreeContainingCount _)
    have hsub_cast : ∀ c : C,
        (((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingTotalOrder k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) -
          k * (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ) =
        ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ) *
          (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := fun c ↦ by
      have hge : k * (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) ≤
          (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingTotalOrder k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := by
        have hkm := (hG.isSubKTree_kCliqueBranch hC hCcard v₀.2 c.2).k_le_localMeanSubKTreeOrder
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1)
        rw [localMeanSubKTreeOrder_def, le_div_iff₀ (hNc_pos c)] at hkm
        exact_mod_cast hkm
      rw [Nat.cast_sub hge, Nat.cast_mul, localMeanSubKTreeExcess_def, localMeanSubKTreeOrder_def]
      have hc0 := (hNc_pos c).ne'
      field_simp [hc0]
    have hdiv_cast : ∀ c : C,
        ((Nat.card G0 / (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ) *
          ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ) = (Nat.card G0 : ℝ) := fun c ↦ by
      have hdvd : (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) ∣ Nat.card G0 := by
        rw [hG0_eq]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [hsplit_sum, hsplit_card]; push_cast
    rw [mul_div_mul_right _ _ hRest_pos.ne']
    have hsum_eq : (∑ c : C, (((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingTotalOrder k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) -
        k * (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ) *
        ((Nat.card G0 / (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
          (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ)) =
      (Nat.card G0 : ℝ) * ∑ c : C, (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
        (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hsub_cast c]
      calc
        ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
            (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ) *
            (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) *
            ((Nat.card G0 / (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ)
        _ = ((Nat.card G0 / (G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℕ) : ℝ) *
            ((G.kCliqueBranch C v₀.1 c.1).coe.subKTreeContainingCount k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) : ℝ) *
            (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := by ring
        _ = (Nat.card G0 : ℝ) *
            (G.kCliqueBranch C v₀.1 c.1).coe.localMeanSubKTreeExcess k
              (Subtype.val ⁻¹' adjKClique C v₀.1 c.1) := by rw [hdiv_cast c]
    rw [hsum_eq, hG0_eq, Nat.cast_prod]
    ring
  have hN_pos : (0 : ℝ) < G.subKTreeContainingCount k C :=
    Nat.cast_pos.mpr (hG.one_le_subKTreeContainingCount C)
  rw [localMeanSubKTreeExcess_def, localMeanSubKTreeOrder_def, htot]; push_cast
  rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne', add_sub_cancel_left, div_eq_mul_inv,
    Finset.sum_mul]
  simp_rw [← Nat.cast_sum, ← div_eq_mul_inv, hterm]
  symm
  rw [Finset.sum_subtype (Set.toFinite (G.kCliqueNeighbors C)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_subtype (Set.toFinite C).toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ ((G.kCliqueBranch C v.1 c).coe.subKTreeContainingCount k
        (Subtype.val ⁻¹' adjKClique C v.1 c) : ℝ)),
    Finset.sum_subtype (Set.toFinite C).toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ (G.kCliqueBranch C v.1 c).coe.localMeanSubKTreeExcess k
        (Subtype.val ⁻¹' adjKClique C v.1 c))]

private lemma notContaining_sigma_eq {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInductiveKTree k) {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (p q : G.kCliqueNeighbors C × C) (hpq : p = q)
    {H₁ : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph}
    {H₂ : (G.kCliqueBranch C q.1.1 q.2.1).coe.Subgraph}
    (hH₁ : H₁.IsSubKTree k) (hH₂ : H₂.IsSubKTree k)
    (hverts : Subtype.val '' H₁.verts = Subtype.val '' H₂.verts) :
    (⟨p, ⟨H₁, hH₁⟩⟩ : Σ x : G.kCliqueNeighbors C × C,
      {H' : (G.kCliqueBranch C x.1.1 x.2.1).coe.Subgraph // H'.IsSubKTree k}) =
      ⟨q, ⟨H₂, hH₂⟩⟩ := by
  subst hpq
  have hGBr := hG.isSubKTree_kCliqueBranch hC hCcard p.1.2 p.2.2
  have hv : H₁.verts = H₂.verts := Set.image_injective.mpr Subtype.val_injective hverts
  exact congrArg (Sigma.mk p) (Subtype.ext (hH₁.eq_of_verts_eq hGBr hH₂ hv))

private noncomputable def notContainingEquivBranches (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    {H : G.Subgraph // H.IsSubKTree k ∧ ¬ C ⊆ H.verts} ≃
      Σ p : G.kCliqueNeighbors C × C,
        {H' : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph // H'.IsSubKTree k} where
  toFun H :=
    let hex := hG.existsUnique_isSubKTree_kCliqueBranch_of_not_subset hC hCcard H.2.1 H.2.2
    let p := Classical.choose hex.exists
    have hp := Classical.choose_spec hex.exists
    ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩),
      ⟨(⊤ : (G.kCliqueBranch C p.1 p.2).coe.Subgraph).induce (Subtype.val ⁻¹' H.1.verts),
        isSubKTree_induce_preimage_coe hG (G.kCliqueBranch C p.1 p.2)
          ((hG.isSubKTree_kCliqueBranch hC hCcard hp.1 hp.2.1).isInduced hG) H.2.1 hp.2.2.1⟩⟩
  invFun x :=
    ⟨(⊤ : G.Subgraph).induce (Subtype.val '' x.2.1.verts),
      isSubKTree_induce_image_coe (G.kCliqueBranch C x.1.1.1 x.1.2.1)
        ((hG.isSubKTree_kCliqueBranch hC hCcard x.1.1.2 x.1.2.2).isInduced hG) x.2.1.verts <| by
          rw [top_induce_eq_of_isInduced
            (hG.isSubKTree_kCliqueBranch hC hCcard x.1.1.2 x.1.2.2) x.2.2]
          exact x.2.2,
      fun hsub ↦ (hG.kCliqueBranch_sdiff_spec hCcard x.1.1.2 x.1.2.2).1
        (Subtype.coe_image_subset _ _ (hsub x.1.2.2))⟩
  left_inv H := Subtype.ext <| by
    dsimp only
    let hex := hG.existsUnique_isSubKTree_kCliqueBranch_of_not_subset hC hCcard H.2.1 H.2.2
    let p := Classical.choose hex.exists
    have hp := Classical.choose_spec hex.exists
    have hsub1 : ((⊤ : (G.kCliqueBranch C p.1 p.2).coe.Subgraph).induce
        (Subtype.val ⁻¹' H.1.verts)).IsSubKTree k :=
      isSubKTree_induce_preimage_coe hG (G.kCliqueBranch C p.1 p.2)
        ((hG.isSubKTree_kCliqueBranch hC hCcard hp.1 hp.2.1).isInduced hG) H.2.1 hp.2.2.1
    have hsub2 : ((⊤ : G.Subgraph).induce (Subtype.val ''
        ((⊤ : (G.kCliqueBranch C p.1 p.2).coe.Subgraph).induce
          (Subtype.val ⁻¹' H.1.verts)).verts)).IsSubKTree k := by
      refine isSubKTree_induce_image_coe (G.kCliqueBranch C p.1 p.2)
        ((hG.isSubKTree_kCliqueBranch hC hCcard hp.1 hp.2.1).isInduced hG) _ ?_
      rw [top_induce_eq_of_isInduced (hG.isSubKTree_kCliqueBranch hC hCcard hp.1 hp.2.1) hsub1]
      exact hsub1
    exact hsub2.eq_of_verts_eq hG H.2.1 <| by
      rw [Subgraph.induce_verts, Subgraph.induce_verts,
        Set.image_preimage_eq_of_subset fun _ hx ↦ ⟨⟨_, hp.2.2.1 hx⟩, rfl⟩]
  right_inv x := by
    rcases x with ⟨⟨v, c⟩, H'⟩; dsimp only
    let H₀ : G.Subgraph := (⊤ : G.Subgraph).induce (Subtype.val '' H'.1.verts)
    have hH₀ : H₀.IsSubKTree k :=
      isSubKTree_induce_image_coe (G.kCliqueBranch C v.1 c.1)
        ((hG.isSubKTree_kCliqueBranch hC hCcard v.2 c.2).isInduced hG) H'.1.verts <| by
          rw [top_induce_eq_of_isInduced (hG.isSubKTree_kCliqueBranch hC hCcard v.2 c.2) H'.2]
          exact H'.2
    have hnot : ¬ C ⊆ H₀.verts := fun hsub ↦
      (hG.kCliqueBranch_sdiff_spec hCcard v.2 c.2).1
        (Subtype.coe_image_subset _ _ (hsub c.2))
    have hle : H₀ ≤ G.kCliqueBranch C v.1 c.1 :=
      ⟨Subtype.coe_image_subset _ _, fun {a b} hadj ↦
        ⟨Subtype.coe_image_subset _ _ (H₀.edge_vert hadj),
         Subtype.coe_image_subset _ _ (H₀.edge_vert ((H₀.adj_comm _ _).mp hadj)),
         H₀.adj_sub hadj⟩⟩
    let hex := hG.existsUnique_isSubKTree_kCliqueBranch_of_not_subset hC hCcard hH₀ hnot
    have hp := Classical.choose_spec hex.exists
    have hpeq : Classical.choose hex.exists = (v.1, c.1) :=
      hex.unique hp ⟨v.2, c.2, hle⟩
    have hpq : (⟨(Classical.choose hex.exists).1, hp.1⟩,
        ⟨(Classical.choose hex.exists).2, hp.2.1⟩) = (v, c) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst hpeq)) (Subtype.ext (congrArg Prod.snd hpeq))
    refine notContaining_sigma_eq hG hC hCcard _ (v, c) hpq _ H'.2 ?_
    rw [Subgraph.induce_verts,
      Set.image_preimage_eq_of_subset fun _ hx ↦ ⟨⟨_, hp.2.2.1 hx⟩, rfl⟩]
    rfl

/-- **Recursive complement count (`overline N`)**:
`G.notSubKTreeContainingCount k C = ∑ v ∈ N(C), ∑ c ∈ C, (B_{v,c}).subKTreeCount k`. -/
theorem IsInductiveKTree.notSubKTreeContainingCount_eq_sum_branches [Finite V]
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.notSubKTreeContainingCount k C =
      ∑ v ∈ (Set.toFinite (G.kCliqueNeighbors C)).toFinset,
        ∑ c ∈ (Set.toFinite C).toFinset, (G.kCliqueBranch C v c).coe.subKTreeCount k := by
  classical
  have := hG.finite
  let _ : Fintype (G.kCliqueNeighbors C) := (Set.toFinite _).fintype
  let _ : Fintype C := (Set.toFinite C).fintype
  let _ : ∀ p : G.kCliqueNeighbors C × C,
      Fintype {H' : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph // H'.IsSubKTree k} :=
    fun p ↦ by
      let _ : Fintype (G.kCliqueBranch C p.1.1 p.2.1).verts := (Set.toFinite _).fintype
      exact Fintype.ofFinite _
  let _ : Fintype (Σ p : G.kCliqueNeighbors C × C,
      {H' : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph // H'.IsSubKTree k}) := Fintype.ofFinite _
  rw [notSubKTreeContainingCount_def, Nat.card_congr (notContainingEquivBranches hG hC hCcard),
    Nat.card_sigma, Fintype.sum_prod_type]
  simp_rw [← subKTreeCount_def]
  have hinner : ∀ v : G.kCliqueNeighbors C,
      (∑ c : C, (G.kCliqueBranch C v.1 c.1).coe.subKTreeCount k) =
        ∑ c ∈ (Set.toFinite C).toFinset, (G.kCliqueBranch C v.1 c).coe.subKTreeCount k :=
    fun v ↦ (Finset.sum_subtype (Set.toFinite C).toFinset
      (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ (G.kCliqueBranch C v.1 c).coe.subKTreeCount k)).symm
  simp_rw [hinner]
  exact (Finset.sum_subtype (Set.toFinite (G.kCliqueNeighbors C)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)
    (fun v ↦ ∑ c ∈ (Set.toFinite C).toFinset,
      (G.kCliqueBranch C v c).coe.subKTreeCount k)).symm

/-- **Recursive complement total order (`overline R`)**:
`G.notSubKTreeContainingTotalOrder k C = ∑ v ∈ N(C), ∑ c ∈ C, (B_{v,c}).subKTreeTotalOrder k`. -/
theorem IsInductiveKTree.notSubKTreeContainingTotalOrder_eq_sum_branches [Finite V]
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    G.notSubKTreeContainingTotalOrder k C =
      ∑ v ∈ (Set.toFinite (G.kCliqueNeighbors C)).toFinset,
        ∑ c ∈ (Set.toFinite C).toFinset, (G.kCliqueBranch C v c).coe.subKTreeTotalOrder k := by
  classical
  have := hG.finite
  let _ : Fintype (G.kCliqueNeighbors C) := (Set.toFinite _).fintype
  let _ : Fintype C := (Set.toFinite C).fintype
  let _ : Fintype {H : G.Subgraph // H.IsSubKTree k ∧ ¬ C ⊆ H.verts} := Fintype.ofFinite _
  let _ : ∀ p : G.kCliqueNeighbors C × C,
      Fintype {H' : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph // H'.IsSubKTree k} :=
    fun p ↦ by
      let _ : Fintype (G.kCliqueBranch C p.1.1 p.2.1).verts := (Set.toFinite _).fintype
      exact Fintype.ofFinite _
  let eNot := notContainingEquivBranches hG hC hCcard
  rw [notSubKTreeContainingTotalOrder_eq_sum]
  rw [Fintype.sum_equiv eNot _ (fun s ↦ Nat.card s.2.1.verts) fun H ↦ by
    dsimp [eNot, notContainingEquivBranches, Equiv.coe_fn_mk]
    let hex := hG.existsUnique_isSubKTree_kCliqueBranch_of_not_subset hC hCcard H.2.1 H.2.2
    let p := Classical.choose hex.exists
    have hp := Classical.choose_spec hex.exists
    have hverts : Subtype.val '' ((⊤ : (G.kCliqueBranch C p.1 p.2).coe.Subgraph).induce
        (Subtype.val ⁻¹' H.1.verts)).verts = H.1.verts := by
      rw [Subgraph.induce_verts]
      exact Set.image_preimage_eq_of_subset fun _ hx ↦ ⟨⟨_, hp.2.2.1 hx⟩, rfl⟩
    conv_lhs => rw [← hverts, Set.ncard_image_of_injective _ Subtype.val_injective]]
  rw [Fintype.sum_sigma]
  have hsum_sub : ∀ p : G.kCliqueNeighbors C × C,
      (∑ x : {H' : (G.kCliqueBranch C p.1.1 p.2.1).coe.Subgraph // H'.IsSubKTree k},
        Nat.card x.1.verts) = (G.kCliqueBranch C p.1.1 p.2.1).coe.subKTreeTotalOrder k := by
    intro p
    let _ : Fintype (G.kCliqueBranch C p.1.1 p.2.1).verts := (Set.toFinite _).fintype
    rw [subKTreeTotalOrder_eq_sum]
  simp_rw [hsum_sub]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : G.kCliqueNeighbors C,
      (∑ c : C, (G.kCliqueBranch C v.1 c.1).coe.subKTreeTotalOrder k) =
        ∑ c ∈ (Set.toFinite C).toFinset, (G.kCliqueBranch C v.1 c).coe.subKTreeTotalOrder k :=
    fun v ↦ (Finset.sum_subtype (Set.toFinite C).toFinset
      (fun _ ↦ Set.Finite.mem_toFinset _)
      (fun c ↦ (G.kCliqueBranch C v.1 c).coe.subKTreeTotalOrder k)).symm
  simp_rw [hinner]
  exact (Finset.sum_subtype (Set.toFinite (G.kCliqueNeighbors C)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)
    (fun v ↦ ∑ c ∈ (Set.toFinite C).toFinset,
      (G.kCliqueBranch C v c).coe.subKTreeTotalOrder k)).symm

end BranchDecomposition

end SimpleGraph
