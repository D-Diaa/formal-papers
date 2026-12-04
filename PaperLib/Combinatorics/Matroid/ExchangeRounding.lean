/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Matroid Base Indicators, Basis Exchange Graphs, and Symmetric Exchange Rounding

This module develops greedy linear optimization, basis exchange graphs, tangent spaces, and
deterministic symmetric basis-exchange rounding on `Matroid.basePolytope` (building on
`Matroid.baseIndicator` from `PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart`):
additional indicator bounds and greedy linear optimization over `Matroid.basePolytope`, the basis
exchange graph `Matroid.basisExchangeGraph` and tangent subspace `Matroid.baseDiffSpan` (with
component zero-sum characterization and rational rooted-star basis matrix
`Matroid.baseDiffBasisMatrix`), and deterministic symmetric basis-exchange rounding
(`Matroid.exists_base_exchange_rounding`) with explicit `Fin 2` (`U_{1, 2}`) witnesses.

## Main declarations

* `Matroid.baseIndicator_mem_Icc`, `Matroid.sum_baseIndicator_eq_card`,
  `Matroid.sum_mul_baseIndicator_coe`,
  `Matroid.basePolytope_subset_pi_Icc`, `Matroid.mem_Icc_of_mem_basePolytope`,
  `Matroid.basePolytope_subset_basePolyhedron`,
  `Matroid.sum_mul_le_sum_greedyFinsetOn_of_mem_basePolytope`,
  `Matroid.sum_greedyFinsetOn_le_sum_mul_of_mem_basePolytope`,
  `Matroid.exists_isBase_isGreatest_sum_mul_basePolytope`,
  `Matroid.exists_isBase_isLeast_sum_mul_basePolytope`.
* `Matroid.basisExchangeGraph`, `Matroid.isBase_insert_sdiff_iff_mem_fundCircuit`,
  `Matroid.card_basisExchangeCandidates`, `Matroid.supp_subset_closure_inter_of_isBase`,
  `Matroid.rk_supp_eq_ncard_inter_of_isBase`, `Matroid.ncard_inter_supp_eq_of_isBase`,
  `Matroid.baseDiffSpan`, `Matroid.sub_mem_baseDiffSpan_of_mem_basePolytope`,
  `Matroid.mem_baseDiffSpan_iff_forall_component_sum_eq_zero`, `Matroid.NonRoot`,
  `Matroid.baseDiffBasisMatrix`, `Matroid.injective_mulVec_map_baseDiffBasisMatrix`,
  `Matroid.range_mulVecLin_map_baseDiffBasisMatrix`, `Matroid.card_nonRoot_eq_finrank_baseDiffSpan`,
  `Matroid.finrank_baseDiffSpan_eq_card_sub_card_connectedComponent`.
* `Matroid.IsBaseMixture`, `Matroid.baseMixturePoint`, `Matroid.baseMixturePoint_mem_basePolytope`,
  `Matroid.exists_isBaseMixture_of_mem_basePolytope`, `Matroid.IsExchangeSegmentConvex`,
  `Matroid.exists_base_exchange_rounding`, `Matroid.exists_isBase_le_of_mem_basePolytope`,
  `Matroid.unif_one_two_basePolytope_nonempty`, `Matroid.zero_notMem_unif_one_two_basePolytope`,
  `Matroid.connected_basisExchangeGraph_unif_one_two`,
  `Matroid.vecOneNegOne_mem_baseDiffSpan_unif_one_two`,
  `Matroid.vecOneOne_notMem_baseDiffSpan_unif_one_two`.
-/

@[expose] public section

open scoped BigOperators

namespace Matroid

/-! ### 1. Base Indicator Vectors and Greedy Linear Optimization on `Matroid.basePolytope` -/

section BasePolytopeGreedy

variable {V : Type*}

/-- Every coordinate of `baseIndicator B` lies in `Set.Icc 0 1`. -/
theorem baseIndicator_mem_Icc (B : Set V) (i : V) : baseIndicator B i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨baseIndicator_nonneg B i, baseIndicator_le_one B i⟩

/-- Summing `baseIndicator (B : Set V)` over `[Fintype V]` yields `(B.card : ℝ)`. -/
theorem sum_baseIndicator_eq_card [Fintype V] (B : Finset V) :
    ∑ i : V, baseIndicator (B : Set V) i = (B.card : ℝ) := by
  classical simp [fun i : V ↦ show baseIndicator (B : Set V) i = if i ∈ B then (1 : ℝ) else 0 by
    by_cases hi : i ∈ B <;> simp [hi]]

/-- Weighted sum against `baseIndicator (B : Set V)` over `[Fintype V]` equals `∑ i ∈ B, w i`. -/
@[simp]
theorem sum_mul_baseIndicator_coe [Fintype V] (w : V → ℝ) (B : Finset V) :
    ∑ i : V, w i * baseIndicator (B : Set V) i = ∑ i ∈ B, w i := by
  classical simp [fun i : V ↦ show w i * baseIndicator (B : Set V) i = if i ∈ B then w i else 0 by
    by_cases hi : i ∈ B <;> simp [hi]]

private lemma baseIndicator_insert_sdiff_singleton {B : Set V} {i j : V} [DecidableEq V]
    (hi : i ∈ B) (hj : j ∉ B) :
    baseIndicator (insert j (B \ {i})) = baseIndicator B -
      (Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1) := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  ext k; simp only [Pi.sub_apply]
  by_cases hki : k = i
  · subst hki; rw [baseIndicator_apply_of_notMem (by simp [hij]), baseIndicator_apply_of_mem hi,
      Pi.single_eq_same, Pi.single_eq_of_ne hij]; ring
  · by_cases hkj : k = j
    · subst hkj; rw [baseIndicator_apply_of_mem (Set.mem_insert k _),
        baseIndicator_apply_of_notMem hj, Pi.single_eq_of_ne hki, Pi.single_eq_same]; ring
    · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, sub_zero, sub_zero]
      by_cases hkB : k ∈ B
      · rw [baseIndicator_apply_of_mem (Or.inr ⟨hkB, hki⟩), baseIndicator_apply_of_mem hkB]
      · have hnot : k ∉ insert j (B \ {i}) := fun h ↦ h.elim hkj fun h' ↦ hkB h'.1
        rw [baseIndicator_apply_of_notMem hnot, baseIndicator_apply_of_notMem hkB]

/-- Every point of `M.basePolytope` lies in `Set.pi Set.univ (fun _ ↦ [0, 1])`. -/
theorem basePolytope_subset_pi_Icc (M : Matroid V) :
    M.basePolytope ⊆ Set.pi Set.univ (fun _ : V ↦ Set.Icc (0 : ℝ) 1) :=
  fun _ hx i _ ↦ (mem_basePolytope_bounds hx).1 i

/-- Every coordinate `x i` of `x ∈ M.basePolytope` lies in `Set.Icc 0 1`. -/
theorem mem_Icc_of_mem_basePolytope {M : Matroid V} {x : V → ℝ}
    (hx : x ∈ M.basePolytope) (i : V) : x i ∈ Set.Icc (0 : ℝ) 1 :=
  M.basePolytope_subset_pi_Icc hx i trivial

/-- On `[Fintype V]` with `M.E = Set.univ`, `M.basePolytope` is contained in
`basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`. -/
theorem basePolytope_subset_basePolyhedron [Fintype V] {M : Matroid V} (hE : M.E = Set.univ) :
    M.basePolytope ⊆ basePolyhedron (fun S : Finset V ↦ (M.finsetRk S : ℝ)) := fun x hx ↦ by
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  refine ⟨fun S ↦ by simpa [finsetRk_def, rk_def] using sum_subset_le_rk_of_mem_basePolytope S hx,
    ?_⟩
  rw [show M.finsetRk Finset.univ = M.rank by
    rw [finsetRk_def, Finset.coe_univ, ← hE, ← rk_def, rk_ground]]
  exact sum_eq_rank_of_mem_basePolytope hx

/-- Antitone ordering `σ` gives the greedy upper bound on `∑ i, w i * x i` over `M.basePolytope`. -/
theorem sum_mul_le_sum_greedyFinsetOn_of_mem_basePolytope [Fintype V] {M : Matroid V}
    (hE : M.E = Set.univ) {w : V → ℝ} {n : ℕ} {σ : Fin n ≃ ↥(Finset.univ : Finset V)}
    (hwσ : Antitone (fun k ↦ w (σ k))) {x : V → ℝ} (hx : x ∈ M.basePolytope) :
    ∑ i : V, w i * x i ≤ ∑ i ∈ M.greedyFinsetOn Finset.univ σ, w i := by
  let f : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i : V, w i * y i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ by simp [Finset.mul_sum, mul_left_comm] }
  exact basePolytope_linear_le f (∑ i ∈ M.greedyFinsetOn Finset.univ σ, w i) (fun B hB ↦ by
    classical
    have hBfin : B.Finite := Set.toFinite B
    change ∑ i : V, w i * baseIndicator B i ≤ _
    rw [← hBfin.coe_toFinset, sum_mul_baseIndicator_coe]
    exact M.sum_le_sum_greedyFinsetOn_of_isBase (by rw [hE, Finset.coe_univ]) hwσ
      (by rwa [hBfin.coe_toFinset])) hx

/-- Monotone ordering `τ` gives the greedy lower bound on `∑ i, w i * x i` over `M.basePolytope`. -/
theorem sum_greedyFinsetOn_le_sum_mul_of_mem_basePolytope [Fintype V] {M : Matroid V}
    (hE : M.E = Set.univ) {w : V → ℝ} {n : ℕ} {τ : Fin n ≃ ↥(Finset.univ : Finset V)}
    (hwτ : Monotone (fun k ↦ w (τ k))) {x : V → ℝ} (hx : x ∈ M.basePolytope) :
    ∑ i ∈ M.greedyFinsetOn Finset.univ τ, w i ≤ ∑ i : V, w i * x i := by
  have hneg := sum_mul_le_sum_greedyFinsetOn_of_mem_basePolytope hE (w := fun i ↦ -w i)
    (fun _ _ hkl ↦ neg_le_neg (hwτ hkl)) hx
  simp only [neg_mul, Finset.sum_neg_distrib] at hneg; exact neg_le_neg_iff.mp hneg

/-- **Greedy Linear Maximization on `M.basePolytope`**: on `[Fintype V]` with `M.E = Set.univ`, for
every `w : V → ℝ` some finite base `B` maximizes `x ↦ ∑ i, w i * x i` on `M.basePolytope`. -/
theorem exists_isBase_isGreatest_sum_mul_basePolytope [Fintype V] {M : Matroid V}
    (hE : M.E = Set.univ) (w : V → ℝ) : ∃ B : Finset V, M.IsBase (B : Set V) ∧
      IsGreatest ((fun x : V → ℝ ↦ ∑ i : V, w i * x i) '' M.basePolytope) (∑ i ∈ B, w i) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone w
  let σ := σ₀.trans ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB : M.IsBase ((M.greedyFinsetOn Finset.univ σ : Finset V) : Set V) :=
    M.isBase_greedyFinsetOn (by rw [hE, Finset.coe_univ]) σ
  exact ⟨_, hB, ⟨_, baseIndicator_mem_basePolytope hB, sum_mul_baseIndicator_coe w _⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact sum_mul_le_sum_greedyFinsetOn_of_mem_basePolytope hE hσ₀ hx⟩

/-- **Greedy Linear Minimization on `M.basePolytope`**: on `[Fintype V]` with `M.E = Set.univ`, for
every `w : V → ℝ` some finite base `B` minimizes `x ↦ ∑ i, w i * x i` on `M.basePolytope`. -/
theorem exists_isBase_isLeast_sum_mul_basePolytope [Fintype V] {M : Matroid V}
    (hE : M.E = Set.univ) (w : V → ℝ) : ∃ B : Finset V, M.IsBase (B : Set V) ∧
      IsLeast ((fun x : V → ℝ ↦ ∑ i : V, w i * x i) '' M.basePolytope) (∑ i ∈ B, w i) := by
  obtain ⟨τ₀, hτ₀⟩ := exists_equiv_monotone w
  let τ := τ₀.trans ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB : M.IsBase ((M.greedyFinsetOn Finset.univ τ : Finset V) : Set V) :=
    M.isBase_greedyFinsetOn (by rw [hE, Finset.coe_univ]) τ
  exact ⟨_, hB, ⟨_, baseIndicator_mem_basePolytope hB, sum_mul_baseIndicator_coe w _⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact sum_greedyFinsetOn_le_sum_mul_of_mem_basePolytope hE hτ₀ hx⟩

end BasePolytopeGreedy

/-! ### 2. Basis Exchange Graph and Feasible-Direction (Tangent) Space -/

section BasisExchangeGraph

variable {V : Type*}

/-- The *basis exchange graph* of `M : Matroid V` at `B : Set V`: vertices `i` and `j` are adjacent
iff one lies in `B`, the other outside `B`, and exchanging them yields a base of `M`. -/
def basisExchangeGraph (M : Matroid V) (B : Set V) : SimpleGraph V where
  Adj i j := (i ∈ B ∧ j ∉ B ∧ M.IsBase (insert j (B \ {i}))) ∨
    (j ∈ B ∧ i ∉ B ∧ M.IsBase (insert i (B \ {j})))
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2.1 h1.1) (fun h2 ↦ h2.2.1 h2.1)⟩

@[simp, grind =]
theorem basisExchangeGraph_adj {M : Matroid V} {B : Set V} {i j : V} :
    (M.basisExchangeGraph B).Adj i j ↔ (i ∈ B ∧ j ∉ B ∧ M.IsBase (insert j (B \ {i}))) ∨
      (j ∈ B ∧ i ∉ B ∧ M.IsBase (insert i (B \ {j}))) := Iff.rfl

/-- **Fundamental-Circuit Exchange Characterization**: for `M.E = Set.univ`, `hB : M.IsBase B`,
`i ∈ B`, and `j ∉ B`, `M.IsBase (insert j (B \ {i})) ↔ i ∈ M.fundCircuit j B`. -/
theorem isBase_insert_sdiff_iff_mem_fundCircuit {M : Matroid V} {B : Set V} (hE : M.E = Set.univ)
    (hB : M.IsBase B) {i j : V} (hi : i ∈ B) (hj : j ∉ B) :
    M.IsBase (insert j (B \ {i})) ↔ i ∈ M.fundCircuit j B := by
  have hjcl : j ∈ M.closure B := by rw [hB.closure_eq, hE]; trivial
  rw [hB.indep.mem_fundCircuit_iff hjcl hj,
    ← Set.insert_sdiff_singleton_comm (fun h : j = i ↦ hj (h ▸ hi))]
  exact ⟨IsBase.indep, hB.exchange_isBase_of_indep hj⟩

/-- For `i ∈ B` and `j ∉ B` with `M.E = Set.univ` and `hB : M.IsBase B`, adjacency in
`M.basisExchangeGraph B` holds iff `i ∈ M.fundCircuit j B`. -/
theorem basisExchangeGraph_adj_of_mem_of_notMem {M : Matroid V} {B : Set V} (hE : M.E = Set.univ)
    (hB : M.IsBase B) {i j : V} (hi : i ∈ B) (hj : j ∉ B) :
    (M.basisExchangeGraph B).Adj i j ↔ i ∈ M.fundCircuit j B :=
  ⟨fun h ↦ h.elim (fun h1 ↦ (isBase_insert_sdiff_iff_mem_fundCircuit hE hB hi hj).mp h1.2.2)
    (fun h2 ↦ (hj h2.1).elim),
    fun h ↦ Or.inl ⟨hi, hj, (isBase_insert_sdiff_iff_mem_fundCircuit hE hB hi hj).mpr h⟩⟩

/-- Candidate pair count `Fintype.card (B × ↑(M.E \ B)) = M.rank * (Fintype.card V - M.rank)` for
constructing `M.basisExchangeGraph B` on `[Fintype V]` with `M.E = Set.univ`. -/
theorem card_basisExchangeCandidates [Fintype V] {M : Matroid V} (hE : M.E = Set.univ)
    {B : Set V} (hB : M.IsBase B) [Fintype B] [Fintype ↑(M.E \ B)] :
    Fintype.card (B × ↑(M.E \ B)) = M.rank * (Fintype.card V - M.rank) := by
  have hBcard : Fintype.card B = M.rank :=
    ((Set.ncard_eq_toFinset_card' B).trans (Set.toFinset_card B)).symm.trans hB.ncard_eq_rank
  have hc : (M.E \ B).ncard = Fintype.card ↑(M.E \ B) :=
    (Set.ncard_eq_toFinset_card' (M.E \ B)).trans (Set.toFinset_card (M.E \ B))
  have hsum : B.ncard + (M.E \ B).ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite B) (Set.toFinite (M.E \ B)),
      show B ∪ (M.E \ B) = Set.univ from Set.eq_univ_of_forall fun x ↦
        (em (x ∈ B)).imp_right fun h ↦ ⟨hE ▸ trivial, h⟩,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hB.ncard_eq_rank, hc] at hsum
  rw [Fintype.card_prod, hBcard, show Fintype.card ↑(M.E \ B) = Fintype.card V - M.rank by omega]

/-- Every connected component `C` of `M.basisExchangeGraph B` (for `M.E = Set.univ` and
`hB : M.IsBase B`) satisfies `C.supp ⊆ M.closure (B ∩ C.supp)`. -/
theorem supp_subset_closure_inter_of_isBase {M : Matroid V} (hE : M.E = Set.univ) {B : Set V}
    (hB : M.IsBase B) (C : (M.basisExchangeGraph B).ConnectedComponent) :
    C.supp ⊆ M.closure (B ∩ C.supp) := fun j hjC ↦ by
  have hjE : j ∈ M.E := by rw [hE]; trivial
  by_cases hjB : j ∈ B
  · exact M.mem_closure_of_mem' ⟨hjB, hjC⟩ hjE
  · refine M.closure_subset_closure (fun i hi ↦ ?_) <|
      (hB.fundCircuit_isCircuit hjE hjB).mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit j B)
    have hiB : i ∈ B := (M.fundCircuit_subset_insert j B hi.1).elim (fun h ↦ (hi.2 h).elim) id
    exact ⟨hiB, (C.mem_supp_congr_adj
      ((basisExchangeGraph_adj_of_mem_of_notMem hE hB hiB hjB).mpr hi.1)).mpr hjC⟩

/-- For every component `C` of `M.basisExchangeGraph B` on `[Finite V]` with `M.E = Set.univ` and
`hB : M.IsBase B`, `M.rk C.supp = (B ∩ C.supp).ncard`. -/
theorem rk_supp_eq_ncard_inter_of_isBase [Finite V] {M : Matroid V} (hE : M.E = Set.univ)
    {B : Set V} (hB : M.IsBase B) (C : (M.basisExchangeGraph B).ConnectedComponent) :
    M.rk C.supp = (B ∩ C.supp).ncard := by
  refine (le_antisymm ?_ ?_).trans (hB.indep.inter_right C.supp).rk_eq_ncard
  · exact (M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite (Set.toFinite _))
      (supp_subset_closure_inter_of_isBase hE hB C)).trans_eq (M.rk_closure_eq _)
  · exact M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite (Set.toFinite _)) Set.inter_subset_right

/-- **Component Basis-Intersection Invariance**: for `[Finite V]`, `M.E = Set.univ`, and bases `B`,
`B'` of `M`, every component `C` of `M.basisExchangeGraph B` has
`(B' ∩ C.supp).ncard = (B ∩ C.supp).ncard`. -/
theorem ncard_inter_supp_eq_of_isBase [Finite V] {M : Matroid V} (hE : M.E = Set.univ)
    {B B' : Set V} (hB : M.IsBase B) (hB' : M.IsBase B')
    (C : (M.basisExchangeGraph B).ConnectedComponent) :
    (B' ∩ C.supp).ncard = (B ∩ C.supp).ncard := by
  classical
  cases nonempty_fintype V
  let G := M.basisExchangeGraph B
  have hle : ∀ D : G.ConnectedComponent, (B' ∩ D.supp).ncard ≤ (B ∩ D.supp).ncard := fun D ↦ by
    rw [← rk_supp_eq_ncard_inter_of_isBase hE hB D, ← (hB'.indep.inter_right D.supp).rk_eq_ncard]
    exact M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite (Set.toFinite _)) Set.inter_subset_right
  have hpart : ∀ S : Set V, ∑ D : G.ConnectedComponent, (S ∩ D.supp).ncard = S.ncard := fun S ↦ by
    have hdisj : Pairwise fun D₁ D₂ : G.ConnectedComponent ↦
        Disjoint (S ∩ D₁.supp).toFinset (S ∩ D₂.supp).toFinset := fun _ _ hne ↦
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
          (Set.mem_toFinset.mp hx1).2 (Set.mem_toFinset.mp hx2).2
    rw [Finset.sum_congr rfl fun D _ ↦ Set.ncard_eq_toFinset_card' (S ∩ D.supp),
      ← Finset.card_biUnion fun _ _ _ _ hne ↦ hdisj hne,
      show Finset.univ.biUnion (fun D : G.ConnectedComponent ↦ (S ∩ D.supp).toFinset) =
          S.toFinset by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
          Set.mem_inter_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hx ↦ ⟨G.connectedComponentMk x, hx, rfl⟩⟩,
      ← Set.ncard_eq_toFinset_card' S]
  by_contra hne
  exact (Finset.sum_lt_sum (fun D _ ↦ hle D)
    ⟨C, Finset.mem_univ C, lt_of_le_of_ne (hle C) hne⟩).ne
    (by rw [hpart B', hpart B, hB'.ncard_eq_rank, hB.ncard_eq_rank])

/-- Summing `baseIndicator B'` over `C.supp.toFinset` equals `((B ∩ C.supp).ncard : ℝ)` for every
base `B'` of `M`. -/
theorem sum_baseIndicator_supp_eq_of_isBase [Finite V] {M : Matroid V} (hE : M.E = Set.univ)
    {B B' : Set V} (hB : M.IsBase B) (hB' : M.IsBase B')
    (C : (M.basisExchangeGraph B).ConnectedComponent) [Fintype ↑C.supp] :
    ∑ i ∈ C.supp.toFinset, baseIndicator B' i = ((B ∩ C.supp).ncard : ℝ) := by
  rw [sum_baseIndicator_finset, Set.coe_toFinset, ncard_inter_supp_eq_of_isBase hE hB hB' C]

/-- The *base-difference span* (feasible-direction / tangent subspace) of `M.basePolytope`,
spanned over `ℝ` by differences of characteristic vectors of bases of `M`. -/
noncomputable def baseDiffSpan (M : Matroid V) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {v : V → ℝ | ∃ B B' : Set V, M.IsBase B ∧ M.IsBase B' ∧
    v = baseIndicator B - baseIndicator B'}

/-- Definitional formula for `Matroid.baseDiffSpan`. -/
theorem baseDiffSpan_def (M : Matroid V) :
    M.baseDiffSpan = Submodule.span ℝ {v : V → ℝ | ∃ B B' : Set V, M.IsBase B ∧ M.IsBase B' ∧
      v = baseIndicator B - baseIndicator B'} := rfl

/-- For any two bases `B` and `B'` of `M`, `baseIndicator B - baseIndicator B' ∈ M.baseDiffSpan`. -/
theorem baseIndicator_sub_mem_baseDiffSpan {M : Matroid V} {B B' : Set V}
    (hB : M.IsBase B) (hB' : M.IsBase B') :
    baseIndicator B - baseIndicator B' ∈ M.baseDiffSpan :=
  Submodule.subset_span ⟨B, B', hB, hB', rfl⟩

/-- For any two points `x, y ∈ M.basePolytope`, `x - y ∈ M.baseDiffSpan`. -/
theorem sub_mem_baseDiffSpan_of_mem_basePolytope {M : Matroid V} {x y : V → ℝ}
    (hx : x ∈ M.basePolytope) (hy : y ∈ M.basePolytope) : x - y ∈ M.baseDiffSpan := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hshift : ∀ z ∈ M.basePolytope, z - baseIndicator B₀ ∈ M.baseDiffSpan := fun z hz ↦ by
    refine basePolytope_mem_of_convex (fun w : V → ℝ ↦ w - baseIndicator B₀ ∈ M.baseDiffSpan)
      (fun B hB ↦ baseIndicator_sub_mem_baseDiffSpan hB hB₀) ?_ hz
    rw [convex_iff_add_mem]; intro u hu v hv a b _ _ hab
    change (a • u + b • v) - baseIndicator B₀ ∈ M.baseDiffSpan
    rw [show (a • u + b • v) - baseIndicator B₀ =
        a • (u - baseIndicator B₀) + b • (v - baseIndicator B₀) by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination baseIndicator B₀ i * hab]
    exact M.baseDiffSpan.add_mem (M.baseDiffSpan.smul_mem a hu) (M.baseDiffSpan.smul_mem b hv)
  rw [show x - y = (x - baseIndicator B₀) - (y - baseIndicator B₀) by abel]
  exact M.baseDiffSpan.sub_mem (hshift x hx) (hshift y hy)

private lemma single_sub_single_mem_baseDiffSpan_of_adj [DecidableEq V] {M : Matroid V}
    {B : Set V} (hB : M.IsBase B) {u w : V} (hadj : (M.basisExchangeGraph B).Adj u w) :
    Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single (M := fun _ : V ↦ ℝ) w 1 ∈ M.baseDiffSpan := by
  rcases hadj with ⟨huB, hwB, hbase⟩ | ⟨hwB, huB, hbase⟩
  · rw [show Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single (M := fun _ : V ↦ ℝ) w 1 =
        baseIndicator B - baseIndicator (insert w (B \ {u})) by
      rw [baseIndicator_insert_sdiff_singleton huB hwB]; abel]
    exact baseIndicator_sub_mem_baseDiffSpan hB hbase
  · rw [show Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single (M := fun _ : V ↦ ℝ) w 1 =
        baseIndicator (insert u (B \ {w})) - baseIndicator B by
      rw [baseIndicator_insert_sdiff_singleton hwB huB]; abel]
    exact baseIndicator_sub_mem_baseDiffSpan hbase hB

/-- Whenever `u` and `w` lie in the same connected component of `M.basisExchangeGraph B` for a base
`B` of `M`, `Pi.single u 1 - Pi.single w 1 ∈ M.baseDiffSpan`. -/
theorem single_sub_single_mem_baseDiffSpan_of_reachable [DecidableEq V] {M : Matroid V}
    {B : Set V} (hB : M.IsBase B) {u w : V} (hreach : (M.basisExchangeGraph B).Reachable u w) :
    Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single (M := fun _ : V ↦ ℝ) w 1 ∈ M.baseDiffSpan := by
  obtain ⟨p⟩ := hreach; induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    rw [show Pi.single (M := fun _ : V ↦ ℝ) a 1 - Pi.single (M := fun _ : V ↦ ℝ) c 1 =
        (Pi.single (M := fun _ : V ↦ ℝ) a 1 - Pi.single (M := fun _ : V ↦ ℝ) b 1) +
          (Pi.single (M := fun _ : V ↦ ℝ) b 1 - Pi.single (M := fun _ : V ↦ ℝ) c 1) by abel]
    exact M.baseDiffSpan.add_mem (single_sub_single_mem_baseDiffSpan_of_adj hB hadj) ih

/-- **Component Zero-Sum Characterization of `M.baseDiffSpan`**: on `[Finite V]` with
`M.E = Set.univ` and `hB : M.IsBase B`, `v ∈ M.baseDiffSpan` iff `v` sums to `0` over every
connected component `C` of `M.basisExchangeGraph B`. -/
theorem mem_baseDiffSpan_iff_forall_component_sum_eq_zero [Finite V] {M : Matroid V}
    (hE : M.E = Set.univ) {B : Set V} (hB : M.IsBase B) {v : V → ℝ}
    [∀ C : (M.basisExchangeGraph B).ConnectedComponent, Fintype ↑C.supp] :
    v ∈ M.baseDiffSpan ↔
      ∀ C : (M.basisExchangeGraph B).ConnectedComponent, ∑ i ∈ C.supp.toFinset, v i = 0 := by
  classical
  cases nonempty_fintype V
  let G := M.basisExchangeGraph B
  refine ⟨fun hv C ↦ ?_, fun hsum ↦ ?_⟩
  · refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [Finset.sum_add_distrib, hx, hy])
      (fun _ _ _ hx ↦ by simp [← Finset.mul_sum, hx]) hv
    rintro _ ⟨B₁, B₂, hB₁, hB₂, rfl⟩; simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [show ∀ (inst2 : Fintype ↑C.supp), @Set.toFinset V C.supp inst2 = C.supp.toFinset from
        fun _ ↦ by ext; simp, sum_baseIndicator_supp_eq_of_isBase hE hB hB₁ C,
      sum_baseIndicator_supp_eq_of_isBase hE hB hB₂ C, sub_self]
  · let r : G.ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
    have hr : ∀ C : G.ConnectedComponent, r C ∈ C.supp := fun C ↦ C.nonempty_supp.some_mem
    have hsum_r :
        ∑ i : V, v i • Pi.single (M := fun _ : V ↦ ℝ) (r (G.connectedComponentMk i)) 1 = 0 := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset G.ConnectedComponent) : Set _)
          (fun C : G.ConnectedComponent ↦ C.supp.toFinset) := fun _ _ _ _ hne ↦
        Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
          Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
            (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
      conv_lhs => rw [show (Finset.univ : Finset V) =
          Finset.univ.biUnion (fun C : G.ConnectedComponent ↦ C.supp.toFinset) by
        ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Set.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff, true_iff]
        exact ⟨G.connectedComponentMk x, rfl⟩, Finset.sum_biUnion hdisj]
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      rw [Finset.sum_congr rfl fun i hi ↦ show v i • Pi.single (M := fun _ : V ↦ ℝ)
            (r (G.connectedComponentMk i)) 1 = v i • Pi.single (M := fun _ : V ↦ ℝ) (r C) 1 by
          rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C i).mp (Set.mem_toFinset.mp hi)],
        ← Finset.sum_smul, show @Set.toFinset V C.supp _ = C.supp.toFinset by ext; simp,
        hsum C, zero_smul]
    rw [show v = ∑ i : V, v i • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
        Pi.single (M := fun _ : V ↦ ℝ) (r (G.connectedComponentMk i)) 1) by
      conv_lhs => rw [show v = ∑ i : V, v i • Pi.single (M := fun _ : V ↦ ℝ) i 1 by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, hsum_r, sub_zero]]
    exact M.baseDiffSpan.sum_mem fun i _ ↦ M.baseDiffSpan.smul_mem (v i) <|
      single_sub_single_mem_baseDiffSpan_of_reachable hB <|
        (G.connectedComponentMk i).reachable_of_mem_supp
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem (hr _)

/-- Non-root vertices of `V` for `root : (M.basisExchangeGraph B).ConnectedComponent → V`. -/
abbrev NonRoot (M : Matroid V) (B : Set V)
    (root : (M.basisExchangeGraph B).ConnectedComponent → V) : Type _ :=
  {i : V // i ≠ root ((M.basisExchangeGraph B).connectedComponentMk i)}

/-- Rational rooted-star basis matrix `Z ∈ Matrix V (NonRoot M B root) ℚ` with column `i` equal to
`Pi.single i.1 1 - Pi.single (root (connectedComponentMk i.1)) 1`. -/
def baseDiffBasisMatrix [DecidableEq V] (M : Matroid V) (B : Set V)
    (root : (M.basisExchangeGraph B).ConnectedComponent → V) : Matrix V (NonRoot M B root) ℚ :=
  Matrix.of fun k (i : NonRoot M B root) ↦ Pi.single (M := fun _ : V ↦ ℚ) i.1 1 k -
    Pi.single (M := fun _ : V ↦ ℚ) (root ((M.basisExchangeGraph B).connectedComponentMk i.1)) 1 k

/-- Definitional formula for `Matroid.baseDiffBasisMatrix`. -/
theorem baseDiffBasisMatrix_def [DecidableEq V] (M : Matroid V) (B : Set V)
    (root : (M.basisExchangeGraph B).ConnectedComponent → V) :
    baseDiffBasisMatrix M B root = Matrix.of fun k (i : NonRoot M B root) ↦
      Pi.single (M := fun _ : V ↦ ℚ) i.1 1 k - Pi.single (M := fun _ : V ↦ ℚ)
        (root ((M.basisExchangeGraph B).connectedComponentMk i.1)) 1 k := rfl

@[simp]
theorem baseDiffBasisMatrix_col [DecidableEq V] (M : Matroid V) (B : Set V)
    (root : (M.basisExchangeGraph B).ConnectedComponent → V) (i : NonRoot M B root) :
    (baseDiffBasisMatrix M B root).col i = Pi.single (M := fun _ : V ↦ ℚ) i.1 1 -
      Pi.single (M := fun _ : V ↦ ℚ)
        (root ((M.basisExchangeGraph B).connectedComponentMk i.1)) 1 := by
  ext k; simp [baseDiffBasisMatrix_def]

private lemma map_real_baseDiffBasisMatrix_apply [DecidableEq V] (M : Matroid V) (B : Set V)
    (root : (M.basisExchangeGraph B).ConnectedComponent → V) (k : V) (i : NonRoot M B root) :
    (baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ) k i =
      Pi.single (M := fun _ : V ↦ ℝ) i.1 1 k - Pi.single (M := fun _ : V ↦ ℝ)
        (root ((M.basisExchangeGraph B).connectedComponentMk i.1)) 1 k := by
  simp only [Matrix.map_apply, baseDiffBasisMatrix_def, Matrix.of_apply, map_sub]; congr 1
  · by_cases h : k = i.1 <;> [subst h; skip] <;> simp [*]
  · by_cases h : k = root ((M.basisExchangeGraph B).connectedComponentMk i.1) <;>
      [subst h; skip] <;> simp [*]

private lemma mulVec_map_baseDiffBasisMatrix_apply_nonRoot [Fintype V] [DecidableEq V]
    (M : Matroid V) (B : Set V) {root : (M.basisExchangeGraph B).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ C.supp) (u : NonRoot M B root → ℝ) (j : NonRoot M B root) :
    ((baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ)).mulVec u j.1 = u j := by
  rw [Matrix.mulVec, dotProduct, show (∑ i : NonRoot M B root,
      (baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ) j.1 i * u i) =
      (∑ i : NonRoot M B root, if i = j then u j else 0) from Finset.sum_congr rfl fun i _ ↦ by
    have hnot_root : j.1 ≠ root ((M.basisExchangeGraph B).connectedComponentMk i.1) := fun heq ↦
      j.2 (by rwa [show (M.basisExchangeGraph B).connectedComponentMk j.1 =
        (M.basisExchangeGraph B).connectedComponentMk i.1 from
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (heq ▸ hroot _)])
    rw [map_real_baseDiffBasisMatrix_apply, Pi.single_eq_of_ne hnot_root 1, sub_zero]
    by_cases hij : i = j <;> [subst hij; skip] <;>
      [simp; simp [hij, Pi.single_eq_of_ne (fun h : j.1 = i.1 ↦ hij (Subtype.ext h.symm))]]]
  simp

/-- **Linear Independence of the Rooted-Star Columns**: whenever `∀ C, root C ∈ C.supp`,
multiplication by `(baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ)` is injective. -/
theorem injective_mulVec_map_baseDiffBasisMatrix [Fintype V] [DecidableEq V] (M : Matroid V)
    (B : Set V) {root : (M.basisExchangeGraph B).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ C.supp) :
    Function.Injective ((baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ)).mulVec :=
  fun u₁ u₂ hu ↦ funext fun j ↦
    (mulVec_map_baseDiffBasisMatrix_apply_nonRoot M B hroot u₁ j).symm.trans
      ((congr_fun hu j.1).trans (mulVec_map_baseDiffBasisMatrix_apply_nonRoot M B hroot u₂ j))

/-- **Column Space Equals `M.baseDiffSpan`**: on `[Fintype V]` with `M.E = Set.univ`,
`hB : M.IsBase B`, and `∀ C, root C ∈ C.supp`, the real column space of
`baseDiffBasisMatrix M B root` equals `M.baseDiffSpan`. -/
theorem range_mulVecLin_map_baseDiffBasisMatrix [Fintype V] [DecidableEq V] {M : Matroid V}
    (hE : M.E = Set.univ) {B : Set V} (hB : M.IsBase B)
    {root : (M.basisExchangeGraph B).ConnectedComponent → V} (hroot : ∀ C, root C ∈ C.supp) :
    LinearMap.range ((baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ)).mulVecLin =
      M.baseDiffSpan := by
  classical
  let G := M.basisExchangeGraph B
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rw [Matrix.range_mulVecLin, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [show ((baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ)).col i =
        Pi.single (M := fun _ : V ↦ ℝ) i.1 1 -
          Pi.single (M := fun _ : V ↦ ℝ) (root (G.connectedComponentMk i.1)) 1 from
      funext fun k ↦ map_real_baseDiffBasisMatrix_apply M B root k i]
    exact single_sub_single_mem_baseDiffSpan_of_reachable hB <|
      (G.connectedComponentMk i.1).reachable_of_mem_supp
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem (hroot _)
  · have hsum := (mem_baseDiffSpan_iff_forall_component_sum_eq_zero hE hB).mp hv
    refine ⟨fun i ↦ v i.1, funext fun k ↦ ?_⟩; rw [Matrix.mulVecLin_apply]
    by_cases hk : k = root (G.connectedComponentMk k)
    · rw [Matrix.mulVec, dotProduct]
      set C := G.connectedComponentMk k; have hk_root : k = root C := hk
      have hsum_nr :
          (∑ i : NonRoot M B root, if G.connectedComponentMk i.1 = C then -v i.1 else 0) =
            -(∑ x ∈ C.supp.toFinset.erase (root C), v x) := by
        rw [← Finset.sum_filter, Finset.sum_neg_distrib]
        refine congrArg Neg.neg <| Finset.sum_bij (fun (i : NonRoot M B root) _ ↦ i.1)
          (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_erase.mpr ⟨by rw [← hi]; exact i.2,
            Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C i.1).mpr hi)⟩
        · obtain ⟨_, hxC⟩ := Finset.mem_erase.mp hx
          have hmk := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp (Set.mem_toFinset.mp hxC)
          exact ⟨⟨x, by rwa [hmk]⟩, by simp [hmk], rfl⟩
      rw [show (∑ i : NonRoot M B root,
            (baseDiffBasisMatrix M B root).map (algebraMap ℚ ℝ) k i * v i.1) =
          (∑ i : NonRoot M B root, if G.connectedComponentMk i.1 = C then -v i.1 else 0) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_real_baseDiffBasisMatrix_apply,
            Pi.single_eq_of_ne (fun h : k = i.1 ↦ i.2 (by rw [← h, ← hk_root])), zero_sub]
          by_cases hC : G.connectedComponentMk i.1 = C
          · rw [ite_eq_left hC, hC, ← hk_root, Pi.single_eq_same, neg_one_mul]
          · have hkr : k ≠ root (G.connectedComponentMk i.1) := fun heq ↦ hC <| by
              have hmem : k ∈ (G.connectedComponentMk i.1).supp :=
                heq ▸ hroot (G.connectedComponentMk i.1)
              exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ k).mp hmem).symm
            rw [ite_eq_right hC, Pi.single_eq_of_ne hkr, neg_zero, zero_mul], hsum_nr]
      have htot := Finset.add_sum_erase C.supp.toFinset v (Set.mem_toFinset.mpr (hroot C))
      rw [hsum C] at htot; rw [hk_root]; linarith
    · exact mulVec_map_baseDiffBasisMatrix_apply_nonRoot M B hroot (fun i ↦ v i.1) ⟨k, hk⟩

/-- `Fintype.card (NonRoot M B root)` equals
`Fintype.card V - Fintype.card (M.basisExchangeGraph B).ConnectedComponent`. -/
theorem card_nonRoot_eq_card_sub_card_connectedComponent [Fintype V] [DecidableEq V]
    (M : Matroid V) (B : Set V) {root : (M.basisExchangeGraph B).ConnectedComponent → V}
    (hroot : ∀ C, root C ∈ C.supp)
    [Fintype (M.basisExchangeGraph B).ConnectedComponent] :
    Fintype.card (NonRoot M B root) =
      Fintype.card V - Fintype.card (M.basisExchangeGraph B).ConnectedComponent := by
  let G := M.basisExchangeGraph B
  have hinj : Function.Injective root := fun C₁ C₂ h ↦ by
    rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mp (hroot C₁), h,
      (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ _).mp (hroot C₂)]
  have hroot_iff : ∀ v : V, v = root (G.connectedComponentMk v) ↔ v ∈ Finset.univ.image root :=
    fun v ↦ ⟨fun hv ↦ Finset.mem_image.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _, hv.symm⟩,
      fun h ↦ let ⟨C, _, hC⟩ := Finset.mem_image.mp h
        hC ▸ by rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp (hroot C)]⟩
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun v : V ↦ v ≠ root (G.connectedComponentMk v)) =
      Finset.univ \ Finset.univ.image root by ext v; simp [hroot_iff v],
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- `Fintype.card (NonRoot M B root)` equals `Module.finrank ℝ M.baseDiffSpan`. -/
theorem card_nonRoot_eq_finrank_baseDiffSpan [Fintype V] [DecidableEq V] {M : Matroid V}
    (hE : M.E = Set.univ) {B : Set V} (hB : M.IsBase B)
    {root : (M.basisExchangeGraph B).ConnectedComponent → V} (hroot : ∀ C, root C ∈ C.supp) :
    Fintype.card (NonRoot M B root) = Module.finrank ℝ M.baseDiffSpan := by
  rw [← range_mulVecLin_map_baseDiffBasisMatrix hE hB hroot,
    LinearMap.finrank_range_of_inj (injective_mulVec_map_baseDiffBasisMatrix M B hroot),
    Module.finrank_pi]

/-- **Dimension Formula for `M.baseDiffSpan`**: on `[Fintype V]` with `M.E = Set.univ` and
`hB : M.IsBase B`, `Module.finrank ℝ M.baseDiffSpan` equals
`Fintype.card V - Fintype.card (M.basisExchangeGraph B).ConnectedComponent`. -/
theorem finrank_baseDiffSpan_eq_card_sub_card_connectedComponent [Fintype V]
    {M : Matroid V} (hE : M.E = Set.univ) {B : Set V} (hB : M.IsBase B)
    [Fintype (M.basisExchangeGraph B).ConnectedComponent] : Module.finrank ℝ M.baseDiffSpan =
      Fintype.card V - Fintype.card (M.basisExchangeGraph B).ConnectedComponent := by
  classical
  have hroot : ∀ C : (M.basisExchangeGraph B).ConnectedComponent, C.nonempty_supp.some ∈ C.supp :=
    fun C ↦ C.nonempty_supp.some_mem
  rw [← card_nonRoot_eq_finrank_baseDiffSpan hE hB hroot,
    card_nonRoot_eq_card_sub_card_connectedComponent M B hroot]

end BasisExchangeGraph

/-! ### 3. Deterministic Symmetric Basis-Exchange Rounding -/

section Rounding

variable {V : Type*}

/-- A finite list `μ : List (ℝ × Finset V)` is a *base mixture* of `M` if all weights are
nonnegative, all sets are bases of `M`, and the weights sum to `1`. -/
def IsBaseMixture (M : Matroid V) (μ : List (ℝ × Finset V)) : Prop :=
  (∀ p ∈ μ, 0 ≤ p.1 ∧ M.IsBase (p.2 : Set V)) ∧ (μ.map Prod.fst).sum = 1

/-- Definitional formula for `Matroid.IsBaseMixture`. -/
theorem isBaseMixture_def (M : Matroid V) (μ : List (ℝ × Finset V)) : M.IsBaseMixture μ =
    ((∀ p ∈ μ, 0 ≤ p.1 ∧ M.IsBase (p.2 : Set V)) ∧ (μ.map Prod.fst).sum = 1) := rfl

@[simp, grind =]
theorem isBaseMixture_iff {M : Matroid V} {μ : List (ℝ × Finset V)} : M.IsBaseMixture μ ↔
    (∀ p ∈ μ, 0 ≤ p.1 ∧ M.IsBase (p.2 : Set V)) ∧ (μ.map Prod.fst).sum = 1 := Iff.rfl

/-- Point in `V → ℝ` represented by a weighted list `μ : List (ℝ × Finset V)` of subsets. -/
noncomputable def baseMixturePoint (μ : List (ℝ × Finset V)) : V → ℝ :=
  (μ.map fun p ↦ p.1 • baseIndicator (p.2 : Set V)).sum

/-- Definitional formula for `Matroid.baseMixturePoint`. -/
theorem baseMixturePoint_def (μ : List (ℝ × Finset V)) :
    baseMixturePoint μ = (μ.map fun p ↦ p.1 • baseIndicator (p.2 : Set V)).sum := rfl

@[simp, grind =]
theorem baseMixturePoint_nil : baseMixturePoint ([] : List (ℝ × Finset V)) = 0 := rfl

@[simp, grind =]
theorem baseMixturePoint_cons (p : ℝ × Finset V) (μ : List (ℝ × Finset V)) :
    baseMixturePoint (p :: μ) = p.1 • baseIndicator (p.2 : Set V) + baseMixturePoint μ := by
  simp [baseMixturePoint_def]

@[simp]
theorem baseMixturePoint_append (μ₁ μ₂ : List (ℝ × Finset V)) :
    baseMixturePoint (μ₁ ++ μ₂) = baseMixturePoint μ₁ + baseMixturePoint μ₂ := by
  simp [baseMixturePoint_def]

/-- Every base mixture `μ` of `M` produces a point `baseMixturePoint μ ∈ M.basePolytope`. -/
theorem baseMixturePoint_mem_basePolytope {M : Matroid V} {μ : List (ℝ × Finset V)}
    (hμ : M.IsBaseMixture μ) : baseMixturePoint μ ∈ M.basePolytope := by
  rw [basePolytope_def]
  exact mem_convexHull_of_exists_fintype (fun k : Fin μ.length ↦ (μ.get k).1)
    (fun k : Fin μ.length ↦ baseIndicator ((μ.get k).2 : Set V))
    (fun k ↦ (hμ.1 _ (List.get_mem μ k)).1)
    (by rw [← List.sum_ofFn, ← show μ.map Prod.fst = List.ofFn fun k ↦ (μ.get k).1 from
      List.ext_get (by simp) fun _ _ _ ↦ by simp, hμ.2])
    (fun k ↦ ⟨_, (hμ.1 _ (List.get_mem μ k)).2, rfl⟩)
    (by rw [baseMixturePoint_def, show (μ.map fun p ↦ p.1 • baseIndicator (p.2 : Set V)) =
      List.ofFn fun k ↦ (μ.get k).1 • baseIndicator ((μ.get k).2 : Set V) from
      List.ext_get (by simp) fun _ _ _ ↦ by simp, List.sum_ofFn])

/-- Conversely, on `[Finite V]`, every point `x ∈ M.basePolytope` is the mixture point of a finite
base mixture `μ` of `M`. -/
theorem exists_isBaseMixture_of_mem_basePolytope [Finite V] {M : Matroid V} {x : V → ℝ}
    (hx : x ∈ M.basePolytope) :
    ∃ μ : List (ℝ × Finset V), M.IsBaseMixture μ ∧ baseMixturePoint μ = x := by
  classical
  rw [basePolytope_def] at hx
  obtain ⟨ι, hfin, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose Bf hBf_base hBf_eq using fun i : ι ↦ let ⟨B, hBi, hzi⟩ := hz i; let hBfin := Set.toFinite B
    (⟨hBfin.toFinset, by rwa [hBfin.coe_toFinset], by rw [hBfin.coe_toFinset, ← hzi]; rfl⟩ :
      ∃ B : Finset V, M.IsBase (B : Set V) ∧ z i = baseIndicator (B : Set V))
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨List.ofFn fun k ↦ (w (e k), Bf (e k)),
    ⟨fun p hp ↦ let ⟨k, hk⟩ := List.mem_ofFn.mp hp; hk ▸ ⟨hw0 (e k), hBf_base (e k)⟩,
      by simp [Function.comp_def, List.sum_ofFn, Equiv.sum_comp e, hw1]⟩, ?_⟩
  simp [baseMixturePoint_def, Function.comp_def, List.sum_ofFn, ← hBf_eq,
    Equiv.sum_comp e (fun i ↦ w i • z i), hsum]

/-- An objective `F : (V → ℝ) → ℝ` is *convex along basis-exchange segments* on `M.basePolytope` if
`F x` is bounded above by the maximum of `F` at any two opposite exchange-segment endpoints in
`M.basePolytope`. -/
def IsExchangeSegmentConvex [DecidableEq V] (M : Matroid V) (F : (V → ℝ) → ℝ) : Prop :=
  ∀ ⦃x : V → ℝ⦄, x ∈ M.basePolytope → ∀ ⦃i j : V⦄, i ≠ j → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b →
    x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
      Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
    x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
      Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
    F x ≤ max
      (F (x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1)))
      (F (x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1)))

/-- Definitional formula for `Matroid.IsExchangeSegmentConvex`. -/
theorem isExchangeSegmentConvex_def [DecidableEq V] (M : Matroid V) (F : (V → ℝ) → ℝ) :
    M.IsExchangeSegmentConvex F = (∀ ⦃x : V → ℝ⦄, x ∈ M.basePolytope →
      ∀ ⦃i j : V⦄, i ≠ j → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b →
        x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
          Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
        x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
          Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
        F x ≤ max
          (F (x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1)))
          (F (x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
            Pi.single (M := fun _ : V ↦ ℝ) j 1)))) := rfl

@[simp, grind =]
theorem isExchangeSegmentConvex_iff [DecidableEq V] {M : Matroid V} {F : (V → ℝ) → ℝ} :
    M.IsExchangeSegmentConvex F ↔ ∀ ⦃x : V → ℝ⦄, x ∈ M.basePolytope →
      ∀ ⦃i j : V⦄, i ≠ j → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b →
        x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
          Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
        x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
          Pi.single (M := fun _ : V ↦ ℝ) j 1) ∈ M.basePolytope →
        F x ≤ max
          (F (x - a • (Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1)))
          (F (x + b • (Pi.single (M := fun _ : V ↦ ℝ) i 1 -
            Pi.single (M := fun _ : V ↦ ℝ) j 1))) := Iff.rfl

private noncomputable def filterPosMixture (μ : List (ℝ × Finset V)) : List (ℝ × Finset V) :=
  μ.filter fun p ↦ decide (0 < p.1)

private lemma filterPosMixture_spec {M : Matroid V} {μ : List (ℝ × Finset V)}
    (hμ : M.IsBaseMixture μ) :
    M.IsBaseMixture (filterPosMixture μ) ∧ (∀ p ∈ filterPosMixture μ, 0 < p.1) ∧
      baseMixturePoint (filterPosMixture μ) = baseMixturePoint μ := by
  have hsub : ∀ p ∈ filterPosMixture μ, 0 < p.1 ∧ M.IsBase (p.2 : Set V) := fun p hp ↦ by
    rw [filterPosMixture, List.mem_filter, decide_eq_true_eq] at hp; exact ⟨hp.2, (hμ.1 p hp.1).2⟩
  have haux : ∀ ν : List (ℝ × Finset V), (∀ p ∈ ν, 0 ≤ p.1) →
      ((filterPosMixture ν).map Prod.fst).sum = (ν.map Prod.fst).sum ∧
        baseMixturePoint (filterPosMixture ν) = baseMixturePoint ν := fun ν ↦ by
    induction ν with
    | nil => intro _; simp [filterPosMixture]
    | cons p tl ih =>
      intro hnonneg; have htl := ih (fun q hq ↦ hnonneg q (List.mem_cons_of_mem p hq))
      by_cases hpos : 0 < p.1
      · rw [show filterPosMixture (p :: tl) = p :: filterPosMixture tl by
          simp [filterPosMixture, hpos]]; exact ⟨by simp [htl.1], by simp [htl.2]⟩
      · have hpz : p.1 = 0 := le_antisymm (not_lt.mp hpos) (hnonneg p List.mem_cons_self)
        rw [show filterPosMixture (p :: tl) = filterPosMixture tl by simp [filterPosMixture, hpos]]
        exact ⟨by simp [hpz, htl.1], by simp [hpz, htl.2]⟩
  obtain ⟨hsum_eq, hpt_eq⟩ := haux μ (fun p hp ↦ (hμ.1 p hp).1)
  exact ⟨⟨fun p hp ↦ ⟨(hsub p hp).1.le, (hsub p hp).2⟩, hsum_eq.trans hμ.2⟩,
    fun p hp ↦ (hsub p hp).1, hpt_eq⟩

private def headSdiffCard [DecidableEq V] : List (ℝ × Finset V) → ℕ
  | p₁ :: p₂ :: _ => (p₁.2 \ p₂.2).card
  | _ => 0

private lemma exists_pos_rounding [DecidableEq V] {M : Matroid V} {F : (V → ℝ) → ℝ}
    (hF : M.IsExchangeSegmentConvex F) : ∀ (m k : ℕ) (μ : List (ℝ × Finset V)),
      μ.length = m → M.IsBaseMixture μ → (∀ p ∈ μ, 0 < p.1) → headSdiffCard μ ≤ k →
      ∃ S : Finset V, M.IsBase (S : Set V) ∧ F (baseMixturePoint μ) ≤ F (baseIndicator (S : Set V))
  | 0, _, [], _, hμ, _, _ => by have h01 : (0 : ℝ) = 1 := hμ.2; norm_num at h01
  | 1, _, [p], _, hμ, _, _ =>
    ⟨p.2, (hμ.1 p List.mem_cons_self).2, by simp [show p.1 = 1 by simpa using hμ.2]⟩
  | m + 2, 0, p₁ :: p₂ :: rest, hlen, hμ, hpos, hk => by
    have hB1 : M.IsBase (p₁.2 : Set V) := (hμ.1 p₁ List.mem_cons_self).2
    have hB2 : M.IsBase (p₂.2 : Set V) := (hμ.1 p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have heq : p₁.2 = p₂.2 := Finset.coe_injective <| hB1.eq_of_subset_isBase hB2
      (Finset.coe_subset.mpr (by simpa [headSdiffCard] using hk))
    let μ' : List (ℝ × Finset V) := (p₁.1 + p₂.1, p₁.2) :: rest
    have hp_pos := add_pos (hpos p₁ List.mem_cons_self)
      (hpos p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hμ' : M.IsBaseMixture μ' := ⟨fun q hq ↦ (List.mem_cons.mp hq).elim
        (fun h ↦ h ▸ ⟨hp_pos.le, hB1⟩)
        (fun h ↦ hμ.1 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))),
      by have h2 := hμ.2; simp only [μ', List.map_cons, List.sum_cons] at *; linarith⟩
    have hpos' : ∀ q ∈ μ', 0 < q.1 := fun q hq ↦ (List.mem_cons.mp hq).elim
      (fun h ↦ h ▸ hp_pos) (fun h ↦ hpos q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    obtain ⟨S, hS, hFS⟩ := exists_pos_rounding hF (m + 1) (headSdiffCard μ') μ'
      (by simp only [List.length_cons] at hlen; simp [μ']; omega) hμ' hpos' le_rfl
    exact ⟨S, hS, (show baseMixturePoint μ' = baseMixturePoint (p₁ :: p₂ :: rest) by
      simp [μ', ← heq, add_smul, add_assoc]) ▸ hFS⟩
  | m + 2, k + 1, p₁ :: p₂ :: rest, hlen, hμ, hpos, hk => by
    have hk_card : (p₁.2 \ p₂.2).card ≤ k + 1 := by simpa [headSdiffCard] using hk
    by_cases hzero : (p₁.2 \ p₂.2).card = 0
    · exact exists_pos_rounding hF (m + 2) 0 (p₁ :: p₂ :: rest) hlen hμ hpos
        (by simp [headSdiffCard, hzero])
    · obtain ⟨i, hi_sdiff⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi_sdiff
      have hB1 : M.IsBase (p₁.2 : Set V) := (hμ.1 p₁ List.mem_cons_self).2
      have hB2 : M.IsBase (p₂.2 : Set V) := (hμ.1 p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      obtain ⟨j, ⟨hj2, hj1⟩, hB1', hB2'⟩ :=
        hB1.symmetric_exchange hB2 ⟨Finset.mem_coe.mpr hi1, Finset.mem_coe.mpr.mt hi2⟩
      have hij : i ≠ j := fun h ↦ hj1 (h ▸ Finset.mem_coe.mpr hi1)
      let B₁' : Finset V := insert j (p₁.2.erase i)
      let B₂' : Finset V := insert i (p₂.2.erase j)
      have hcoe1 : (B₁' : Set V) = insert j ((p₁.2 : Set V) \ {i}) := by
        simp [B₁', Finset.coe_insert, Finset.coe_erase]
      have hcoe2 : (B₂' : Set V) = insert i ((p₂.2 : Set V) \ {j}) := by
        simp [B₂', Finset.coe_insert, Finset.coe_erase]
      let μL : List (ℝ × Finset V) := (p₁.1, B₁') :: p₂ :: rest
      let μR : List (ℝ × Finset V) := p₁ :: (p₂.1, B₂') :: rest
      have hp1_pos : 0 < p₁.1 := hpos p₁ List.mem_cons_self
      have hp2_pos : 0 < p₂.1 := hpos p₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hμL : M.IsBaseMixture μL := ⟨fun q hq ↦ (List.mem_cons.mp hq).elim
        (fun h ↦ h ▸ ⟨hp1_pos.le, hcoe1 ▸ hB1'⟩)
        (fun h ↦ hμ.1 q (List.mem_cons_of_mem _ h)), by simpa [μL] using hμ.2⟩
      have hμR : M.IsBaseMixture μR := ⟨fun q hq ↦ (List.mem_cons.mp hq).elim
          (fun h ↦ h ▸ ⟨hp1_pos.le, hB1⟩) fun hq' ↦ (List.mem_cons.mp hq').elim
            (fun h ↦ h ▸ ⟨hp2_pos.le, hcoe2 ▸ hB2'⟩)
            (fun h ↦ hμ.1 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))),
        by simpa [μR] using hμ.2⟩
      have hposL : ∀ q ∈ μL, 0 < q.1 := fun q hq ↦ (List.mem_cons.mp hq).elim
        (fun h ↦ h ▸ hp1_pos) (fun h ↦ hpos q (List.mem_cons_of_mem _ h))
      have hposR : ∀ q ∈ μR, 0 < q.1 := fun q hq ↦ (List.mem_cons.mp hq).elim
        (fun h ↦ h ▸ hp1_pos) fun hq' ↦ (List.mem_cons.mp hq').elim (fun h ↦ h ▸ hp2_pos)
          (fun h ↦ hpos q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      let d : V → ℝ := Pi.single (M := fun _ : V ↦ ℝ) i 1 - Pi.single (M := fun _ : V ↦ ℝ) j 1
      have hptL : baseMixturePoint μL = baseMixturePoint (p₁ :: p₂ :: rest) - p₁.1 • d := by
        dsimp [μL]; simp only [baseMixturePoint_cons]
        rw [show baseIndicator (B₁' : Set V) = baseIndicator (p₁.2 : Set V) - d by
          rw [hcoe1, baseIndicator_insert_sdiff_singleton (Finset.mem_coe.mpr hi1) hj1], smul_sub]
        abel
      have hptR : baseMixturePoint μR = baseMixturePoint (p₁ :: p₂ :: rest) + p₂.1 • d := by
        dsimp [μR]; simp only [baseMixturePoint_cons]
        rw [show baseIndicator (B₂' : Set V) = baseIndicator (p₂.2 : Set V) + d by
          rw [hcoe2, baseIndicator_insert_sdiff_singleton hj2 (Finset.mem_coe.mpr.mt hi2)]
          dsimp [d]; abel, smul_add]; abel
      have hsdiffL : B₁' \ p₂.2 = (p₁.2 \ p₂.2).erase i := by
        ext z; simp only [B₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzj : z = j
        · subst hzj; simp [Finset.mem_coe.mp hj2, Ne.symm hij]
        · by_cases hzi : z = i <;> [subst hzi; skip] <;> simp [*]
      have hsdiffR : p₁.2 \ B₂' = (p₁.2 \ p₂.2).erase i := by
        ext z; simp only [B₂', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        have hj1' : j ∉ p₁.2 := fun h ↦ hj1 (Finset.mem_coe.mpr h)
        by_cases hzi : z = i
        · subst hzi; simp
        · by_cases hzj : z = j <;> [subst hzj; skip] <;> [simp [hj1', hzi]; simp [hzi, hzj]]
      have hcard_erase : ((p₁.2 \ p₂.2).erase i).card ≤ k := by
        rw [Finset.card_erase_of_mem hi_sdiff]; omega
      have hseg := hF (baseMixturePoint_mem_basePolytope hμ) hij hp1_pos hp2_pos
        (hptL ▸ baseMixturePoint_mem_basePolytope hμL)
        (hptR ▸ baseMixturePoint_mem_basePolytope hμR)
      rw [← hptL, ← hptR] at hseg
      rcases le_max_iff.mp hseg with hleL | hleR
      · obtain ⟨S, hS, hFS⟩ := exists_pos_rounding hF (m + 2) k μL (by simpa [μL] using hlen)
          hμL hposL (by simpa [μL, headSdiffCard, hsdiffL] using hcard_erase)
        exact ⟨S, hS, hleL.trans hFS⟩
      · obtain ⟨S, hS, hFS⟩ := exists_pos_rounding hF (m + 2) k μR (by simpa [μR] using hlen)
          hμR hposR (by simpa [μR, headSdiffCard, hsdiffR] using hcard_erase)
        exact ⟨S, hS, hleR.trans hFS⟩

/-- **Deterministic Symmetric Basis-Exchange Rounding**: if `F` is convex along every basis-exchange
segment on `M.basePolytope`, then for every finite base mixture `μ` of `M`, merging bases via
`Matroid.IsBase.symmetric_exchange` produces a basis `S` of `M` with
`F (baseMixturePoint μ) ≤ F (baseIndicator (S : Set V))`. -/
theorem exists_base_exchange_rounding [DecidableEq V] {M : Matroid V} {F : (V → ℝ) → ℝ}
    (hF : M.IsExchangeSegmentConvex F) {μ : List (ℝ × Finset V)} (hμ : M.IsBaseMixture μ) :
    ∃ S : Finset V, M.IsBase (S : Set V) ∧
      F (baseMixturePoint μ) ≤ F (baseIndicator (S : Set V)) :=
  let ⟨hμpos, hpos, hpt⟩ := filterPosMixture_spec hμ
  let ⟨S, hS, hFS⟩ := exists_pos_rounding hF _ _ _ rfl hμpos hpos le_rfl
  ⟨S, hS, hpt ▸ hFS⟩

/-- Direct base-polytope corollary of `exists_base_exchange_rounding`: on `[Finite V]`, if `F` is
convex along basis-exchange segments on `M.basePolytope`, then for every `x ∈ M.basePolytope` some
basis `S : Finset V` of `M` satisfies `F x ≤ F (baseIndicator (S : Set V))`. -/
theorem exists_isBase_le_of_mem_basePolytope [Finite V] [DecidableEq V] {M : Matroid V}
    {F : (V → ℝ) → ℝ} (hF : M.IsExchangeSegmentConvex F) {x : V → ℝ} (hx : x ∈ M.basePolytope) :
    ∃ S : Finset V, M.IsBase (S : Set V) ∧ F x ≤ F (baseIndicator (S : Set V)) := by
  obtain ⟨μ, hμ, rfl⟩ := exists_isBaseMixture_of_mem_basePolytope hx
  exact exists_base_exchange_rounding hF hμ

end Rounding

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses on `Fin 2` (`U_{1, 2}`) -/

section Witnesses

/-- Non-vacuity witness: the base polytope of `U_{1, 2} = unif 1 2` on `Fin 2` is nonempty. -/
theorem unif_one_two_basePolytope_nonempty : (unif 1 2).basePolytope.Nonempty :=
  basePolytope_nonempty (unif 1 2)

/-- Non-tautology witness: `0 : Fin 2 → ℝ` does not belong to `(unif 1 2).basePolytope`. -/
theorem zero_notMem_unif_one_two_basePolytope : (0 : Fin 2 → ℝ) ∉ (unif 1 2).basePolytope :=
  fun h0 ↦ by
    have hsum := sum_eq_rank_of_mem_basePolytope h0
    rw [unif_rank_eq] at hsum; norm_num at hsum

private lemma isBase_singleton_zero_unif_one_two :
    (unif 1 2).IsBase ({(0 : Fin 2)} : Set (Fin 2)) := by rw [unif_isBase_iff (by omega)]; simp

private lemma isBase_singleton_one_unif_one_two :
    (unif 1 2).IsBase ({(1 : Fin 2)} : Set (Fin 2)) := by rw [unif_isBase_iff (by omega)]; simp

/-- Non-vacuity witness: the basis exchange graph of `U_{1, 2}` at `{(0 : Fin 2)}` is connected. -/
theorem connected_basisExchangeGraph_unif_one_two :
    ((unif 1 2).basisExchangeGraph ({(0 : Fin 2)} : Set (Fin 2))).Connected where
  preconnected u v := by
    have hadj01 : ((unif 1 2).basisExchangeGraph ({(0 : Fin 2)} : Set (Fin 2))).Adj 0 1 :=
      basisExchangeGraph_adj.mpr <| Or.inl
        ⟨Set.mem_singleton 0, by simp, by simpa using isBase_singleton_one_unif_one_two⟩
    fin_cases u <;> fin_cases v <;>
      first | exact SimpleGraph.Reachable.refl _ | exact hadj01.reachable |
        exact hadj01.symm.reachable
  nonempty := ⟨0⟩

/-- Non-vacuity witness: `![1, -1]` belongs to `(unif 1 2).baseDiffSpan`. -/
theorem vecOneNegOne_mem_baseDiffSpan_unif_one_two :
    (![1, -1] : Fin 2 → ℝ) ∈ (unif 1 2).baseDiffSpan := by
  rw [show (![1, -1] : Fin 2 → ℝ) = baseIndicator ({(0 : Fin 2)} : Set (Fin 2)) -
      baseIndicator ({(1 : Fin 2)} : Set (Fin 2)) by ext i; fin_cases i <;> simp]
  exact baseIndicator_sub_mem_baseDiffSpan isBase_singleton_zero_unif_one_two
    isBase_singleton_one_unif_one_two

/-- Non-tautology witness: `![1, 1]` does not belong to `(unif 1 2).baseDiffSpan`. -/
theorem vecOneOne_notMem_baseDiffSpan_unif_one_two :
    (![1, 1] : Fin 2 → ℝ) ∉ (unif 1 2).baseDiffSpan := fun hmem ↦ by
  classical
  have hzero := (mem_baseDiffSpan_iff_forall_component_sum_eq_zero (unif_ground 1 2)
    isBase_singleton_zero_unif_one_two).mp hmem
    (((unif 1 2).basisExchangeGraph ({(0 : Fin 2)} : Set (Fin 2))).connectedComponentMk 0)
  have hsupp : (((unif 1 2).basisExchangeGraph ({(0 : Fin 2)} : Set (Fin 2))).connectedComponentMk
      0).supp = Set.univ := Set.eq_univ_of_forall fun x ↦
    SimpleGraph.ConnectedComponent.sound <|
      connected_basisExchangeGraph_unif_one_two.preconnected x 0
  rw [show (((unif 1 2).basisExchangeGraph ({(0 : Fin 2)} : Set (Fin 2))).connectedComponentMk
      0).supp.toFinset = Finset.univ by ext x; simp [hsupp], Fin.sum_univ_two] at hzero
  norm_num at hzero

end Witnesses

end Matroid
