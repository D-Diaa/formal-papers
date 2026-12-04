/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.SpectralGraph.WeightedDegreeBounds
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorted Vertex Degrees, Laplacian Monotonicity, and Subgraph Eigenvalue Surgery

This module develops sorting-bijection and complement-reversal lemmas for
`SimpleGraph.sortedDegreeSeq`, spanning subgraph monotonicity, complement spectral duality,
isomorphism invariance, Grone–Merris (`Δ + 1 ≤ λ_max`) and Fiedler (`a(G) ≤ δ`) endpoint
inequalities, and Rayleigh vertex-deletion / disjoint-sum spectral estimates for finite simple
graphs.

## Main declarations

- **Sorted vertex degrees & ordering**: `SimpleGraph.exists_monotone_equiv_degree`,
  `SimpleGraph.degree_comp_eq_sortedDegreeSeq`, `SimpleGraph.sortedDegreeSeq_compl`.
- **Laplacian monotonicity, complement duality & isomorphism invariance**:
  `SimpleGraph.ascLapEigenvalue_mono_of_le`, `SimpleGraph.ascLapEigenvalue_add_compl`,
  `SimpleGraph.ascLapEigenvalue_reindex`.
- **Grone–Merris & Fiedler endpoint bounds**:
  `SimpleGraph.add_one_le_maxLapEigenvalue_of_degree_pos`,
  `SimpleGraph.add_one_le_maxLapEigenvalue_of_ne_bot`,
  `SimpleGraph.algebraicConnectivity_le_minDegree_of_ne_top`.
- **Disjoint-sum and vertex-deletion spectral estimates**:
  `SimpleGraph.sum_lapMatrix_mulVec_elim`, `SimpleGraph.one_le_ascLapEigenvalue_top_sum`,
  `SimpleGraph.ascLapEigenvalue_erase_isolated`, `SimpleGraph.ascLapEigenvalue_erase_universal`.
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Sorted Vertex Degrees -/

section SortedDegrees

variable {V : Type*} [Fintype V]

/-- Existence of a vertex bijection `π : Fin |V| ≃ V` whose degree sequence is `G.sortedDegreeSeq`
and monotone nondecreasing. -/
theorem exists_monotone_equiv_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : Fin (Fintype.card V) ≃ V,
      Monotone (fun i ↦ G.degree (π i)) ∧ (fun i ↦ G.degree (π i)) = G.sortedDegreeSeq := by
  let f : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort f
  refine ⟨σ.trans (Fintype.equivFin V).symm, Tuple.monotone_sort f, ?_⟩
  funext i
  rw [G.sortedDegreeSeq_eq_comp_sort (Fintype.equivFin V)]
  rfl

private lemma monotone_equiv_degree_eq_sortedDegreeSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {π₁ π₂ : Fin (Fintype.card V) ≃ V}
    (h₁ : Monotone (fun i ↦ G.degree (π₁ i)))
    (h₂ : Monotone (fun i ↦ G.degree (π₂ i))) :
    (fun i ↦ G.degree (π₁ i)) = (fun i ↦ G.degree (π₂ i)) := by
  let g₁ : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree (π₁ i)
  let g₂ : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree (π₂ i)
  have hcomp : g₁ = g₂ ∘ (π₁.trans π₂.symm) := funext fun i ↦ by
    dsimp [g₁, g₂]
    exact (show ∀ {u v : V}, u = v → G.degree u = G.degree v from by rintro u _ rfl; rfl)
      (π₂.apply_symm_apply (π₁ i)).symm
  have hsorted₁ : List.ofFn g₁ = List.ofFn g₂ := by
    have hperm : (List.ofFn g₁).Perm (List.ofFn g₂) := by
      rw [hcomp]
      exact Equiv.Perm.ofFn_comp_perm (π₁.trans π₂.symm) g₂
    exact List.Perm.eq_of_sortedLE h₁.sortedLE_ofFn h₂.sortedLE_ofFn hperm
  exact funext fun i ↦ by
    have := congrArg (fun l : List ℕ ↦ l[i.1]?) hsorted₁
    simpa [List.getElem?_ofFn, i.2] using this

/-- Any monotone degree-sorting bijection `π : Fin |V| ≃ V` realizes `G.sortedDegreeSeq`. -/
theorem degree_comp_eq_sortedDegreeSeq (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : Fin (Fintype.card V) ≃ V} (hπ : Monotone (fun i ↦ G.degree (π i))) :
    (fun i ↦ G.degree (π i)) = G.sortedDegreeSeq := by
  obtain ⟨π₀, hπ₀_mono, hπ₀_eq⟩ := G.exists_monotone_equiv_degree
  rw [← hπ₀_eq]
  exact monotone_equiv_degree_eq_sortedDegreeSeq hπ hπ₀_mono

/-- Complementary sorted degree formula:
`Gᶜ.sortedDegreeSeq i = |V| - 1 - G.sortedDegreeSeq i.rev`. -/
theorem sortedDegreeSeq_compl (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    Gᶜ.sortedDegreeSeq i = Fintype.card V - 1 - G.sortedDegreeSeq i.rev := by
  classical
  obtain ⟨π, hπ_mono, hπ_eq⟩ := G.exists_monotone_equiv_degree
  let πc : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans π
  have hπc_mono : Monotone (fun k ↦ Gᶜ.degree (πc k)) := by
    intro a b hab
    change Gᶜ.degree (π a.rev) ≤ Gᶜ.degree (π b.rev)
    rw [G.degree_compl, G.degree_compl]
    exact Nat.sub_le_sub_left (hπ_mono (Fin.rev_le_rev.mpr hab)) _
  have hπc_eq := Gᶜ.degree_comp_eq_sortedDegreeSeq hπc_mono
  have hi := congr_fun hπc_eq i
  have hrev := congr_fun hπ_eq i.rev
  change Gᶜ.degree (π i.rev) = Gᶜ.sortedDegreeSeq i at hi
  change G.degree (π i.rev) = G.sortedDegreeSeq i.rev at hrev
  rw [G.degree_compl, hrev] at hi
  exact hi.symm

end SortedDegrees

/-! ### 2. Monotonicity, Complement Duality, Isomorphism Invariance, and Endpoint Bounds -/

section BasicSpectral

variable {V W : Type*}

/-- Spanning subgraph monotonicity for ascending Laplacian eigenvalues: if `G ≤ H`, then
`G.ascLapEigenvalue i ≤ H.ascLapEigenvalue i`. -/
theorem ascLapEigenvalue_mono_of_le [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (i : Fin (Fintype.card V)) :
    G.ascLapEigenvalue i ≤ H.ascLapEigenvalue i := by
  classical
  have hquad : ∀ y : V → ℝ,
      y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y) := fun y ↦ by
    rw [← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply',
      G.lapMatrix_toLinearMap₂' ℝ y, H.lapMatrix_toLinearMap₂' ℝ y]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hG hH
    · exact le_rfl
    · exact absurd (hle hG) hH
    · exact sq_nonneg _
    · exact le_rfl
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply,
    ← (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_maxMinFunctional i,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_maxMinFunctional i,
    ← Matrix.maxMinSubspaceFunctional_top, ← Matrix.maxMinSubspaceFunctional_top]
  refine Matrix.maxMinSubspaceFunctional_mono ⊤ (by omega) ?_ (fun y _ hy0 ↦ ?_) ?_ ?_
  · rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact Nat.sub_le _ _
  · rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    have hdot : 0 < y ⬝ᵥ y := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
      simpa [dotProduct, sq] using
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ _, sq_pos_of_ne_zero hv₀⟩
    exact div_le_div_of_nonneg_right (hquad y) hdot.le
  · exact (G.isHermitian_lapMatrix ℝ).bddBelow_rayleighQuotient ⊤
  · exact (H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient ⊤

/-- Unweighted complement spectral duality: for `1 ≤ i.1`,
`G.ascLapEigenvalue i + Gᶜ.ascLapEigenvalue ⟨|V| - i.1, _⟩ = |V|`. -/
theorem ascLapEigenvalue_add_compl [Fintype V] (G : SimpleGraph V)
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1) :
    G.ascLapEigenvalue i + Gᶜ.ascLapEigenvalue ⟨Fintype.card V - i.1, by omega⟩ =
      (Fintype.card V : ℝ) := by
  open PaperLib.SimpleGraph in
  have ha : ∀ u v : V, (WeightedGraph.ofSimpleGraph G).weight u v ≤ 1 := fun u v ↦ by
    classical rw [WeightedGraph.ofSimpleGraph_weight_def]; split_ifs <;> norm_num
  open PaperLib.SimpleGraph in
  have h := (WeightedGraph.ofSimpleGraph G).ascLapEigenvalue_add_weightedCompl 1 ha hi
  open PaperLib.SimpleGraph in
  rw [WeightedGraph.ascLapEigenvalue_ofSimpleGraph,
    WeightedGraph.weightedCompl_ofSimpleGraph G ha,
    WeightedGraph.ascLapEigenvalue_ofSimpleGraph] at h
  simpa using h

/-- Isomorphism invariance of ascending Laplacian eigenvalues. -/
theorem ascLapEigenvalue_reindex [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : Fin (Fintype.card W)) :
    H.ascLapEigenvalue i =
      G.ascLapEigenvalue (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  classical
  have hmat : H.lapMatrix ℝ = (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv := by
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      have hdeg : H.degree (e (e.toEquiv.symm u)) = G.degree (e.toEquiv.symm u) :=
        e.degree_eq (e.toEquiv.symm u)
      have hinv : e (e.toEquiv.symm u) = u := e.apply_symm_apply u
      rw [hinv] at hdeg
      simp only [↓reduceIte, H.loopless.irrefl u, G.loopless.irrefl (e.toEquiv.symm u), sub_zero,
        hdeg]
    · have hne' : e.toEquiv.symm u ≠ e.toEquiv.symm v := e.toEquiv.symm.injective.ne huv
      have hadj : H.Adj u v ↔ G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) :=
        e.symm.map_rel_iff.symm
      simp only [huv, hne', ↓reduceIte, zero_sub]
      by_cases hH : H.Adj u v
      · have hG : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := hadj.mp hH
        simp only [hH, hG, ↓reduceIte]
      · have hnG : ¬ G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := fun h ↦ hH (hadj.mpr h)
        simp only [hH, hnG, ↓reduceIte]
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat (H.isHermitian_lapMatrix ℝ)
    ((G.isHermitian_lapMatrix ℝ).reindex e.toEquiv)
  have h1 := congr_fun hcongr i
  rw [(G.isHermitian_lapMatrix ℝ).eigenvaluesInc_reindex e.toEquiv i] at h1
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply,
    ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    ← (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_def]
  exact h1

/-- **Grone–Merris lower bound (`k = n`)**: if a vertex `u` has positive degree, then
`G.degree u + 1 ≤ G.maxLapEigenvalue`. -/
theorem add_one_le_maxLapEigenvalue_of_degree_pos [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} (hu : 0 < G.degree u) :
    (G.degree u : ℝ) + 1 ≤ G.maxLapEigenvalue := by
  classical
  let d : ℝ := (G.degree u : ℝ)
  let y : V → ℝ := fun v ↦ if v = u then d else if G.Adj u v then -1 else 0
  have hne : y ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 u
    simp only [y, ↓reduceIte, Pi.zero_apply] at this
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hu
    linarith
  have hdot : y ⬝ᵥ y = d * (d + 1) := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun v ↦ y v * y v) (Finset.mem_univ u)]
    have hyu : y u * y u = d * d := by simp [y]
    have hrest : ∑ v ∈ Finset.univ.erase u, y v * y v =
        ∑ v ∈ G.neighborFinset u, (1 : ℝ) := by
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne', Finset.mem_univ v⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj := (G.mem_neighborFinset u v).mp hv
        have hne_u : v ≠ u := hadj.ne'
        simp [y, hne_u, hadj]
      · intro v hv hvn
        have hne_u : v ≠ u := (Finset.mem_erase.mp hv).1
        have hnadj : ¬ G.Adj u v := fun h ↦ hvn ((G.mem_neighborFinset u v).mpr h)
        simp [y, hne_u, hnadj]
    rw [hyu, hrest, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
    change d * d + d = d * (d + 1)
    ring
  have hquad : d * (d + 1) ^ 2 ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]
    have hlow : 2 * (d * (d + 1) ^ 2) ≤
        ∑ x : V, ∑ v : V, if G.Adj x v then (y x - y v) ^ 2 else 0 := by
      have hterm1 : ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 = d * (d + 1) ^ 2 := by
        have hcong : ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 =
            ∑ _v ∈ G.neighborFinset u, (d + 1) ^ 2 :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hadj := (G.mem_neighborFinset u v).mp hv
            have hne_u : v ≠ u := hadj.ne'
            simp [y, hne_u, hadj]
        rw [hcong, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      have hsub1 : ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 =
          ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp only [(G.mem_neighborFinset u v).mp hv, ↓reduceIte]
        · intro v _ hv
          have hnadj : ¬ G.Adj u v := fun h ↦ hv ((G.mem_neighborFinset u v).mpr h)
          simp [hnadj]
      have hsub2 : ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 =
          ∑ v : V, if G.Adj v u then (y v - y u) ^ 2 else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : G.Adj v u := ((G.mem_neighborFinset u v).mp hv).symm
          simp only [hadj, ↓reduceIte]; ring
        · intro v _ hv
          have hnadj : ¬ G.Adj v u := fun h ↦ hv ((G.mem_neighborFinset u v).mpr h.symm)
          simp [hnadj]
      have hpair :
          (∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) +
            (∑ v : V, if G.Adj v u then (y v - y u) ^ 2 else 0) ≤
              ∑ x : V, ∑ v : V, if G.Adj x v then (y x - y v) ^ 2 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun x ↦ ∑ v : V, if G.Adj x v then (y x - y v) ^ 2 else 0) (Finset.mem_univ u)]
        refine add_le_add le_rfl ?_
        have hsum_u :
            ∑ v : V, (if G.Adj v u then (y v - y u) ^ 2 else 0) =
              ∑ x ∈ Finset.univ.erase u, if G.Adj x u then (y x - y u) ^ 2 else 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun x ↦ if G.Adj x u then (y x - y u) ^ 2 else 0)
            (Finset.mem_univ u)]
          simp
        rw [hsum_u]
        exact Finset.sum_le_sum fun x _ ↦
          Finset.single_le_sum
            (f := fun v ↦ if G.Adj x v then (y x - y v) ^ 2 else 0)
            (fun v _ ↦ by split_ifs <;> positivity) (Finset.mem_univ u)
      linarith
    linarith
  have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue y
  rw [hdot] at hray
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hu
  have hpos : 0 < d * (d + 1) := by positivity
  nlinarith

/-- If `G ≠ ⊥`, then `G.degree u + 1 ≤ G.maxLapEigenvalue` for every vertex `u`. -/
theorem add_one_le_maxLapEigenvalue_of_ne_bot [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (u : V) :
    (G.degree u : ℝ) + 1 ≤ G.maxLapEigenvalue := by
  have hex : ∃ w : V, 0 < G.degree w := by
    by_contra h0
    push Not at h0
    apply hG
    ext x y
    simp only [bot_adj, iff_false]
    intro hadj
    have hcard : 0 < (G.neighborFinset x).card :=
      Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
    rw [G.card_neighborFinset_eq_degree] at hcard
    have := h0 x
    omega
  obtain ⟨w, hw⟩ := hex
  have hne_V : Nonempty V := ⟨u⟩
  obtain ⟨v₀, -, hv₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      (fun v ↦ G.degree v)
  have hv₀_pos : 0 < G.degree v₀ := lt_of_lt_of_le hw (by
    rw [← hv₀]; exact Finset.le_sup' (fun v ↦ G.degree v) (Finset.mem_univ w))
  have hle : G.degree u ≤ G.degree v₀ := by
    rw [← hv₀]; exact Finset.le_sup' (fun v ↦ G.degree v) (Finset.mem_univ u)
  have h1 : (G.degree u : ℝ) + 1 ≤ (G.degree v₀ : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hle 1
  exact h1.trans (G.add_one_le_maxLapEigenvalue_of_degree_pos hv₀_pos)

/-- **Fiedler's vertex-degree upper bound**: if `G ≠ ⊤`, then `G.algebraicConnectivity ≤ G.degree u`
for every vertex `u : V`. -/
theorem algebraicConnectivity_le_minDegree_of_ne_top [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G ≠ ⊤) (u : V) :
    G.algebraicConnectivity ≤ (G.degree u : ℝ) := by
  classical
  have hcard2 : 1 < Fintype.card V := Fintype.one_lt_card
  have hc_ne : Gᶜ ≠ ⊥ := fun hc ↦ hG (by
    ext x y
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    by_contra hn
    have : Gᶜ.Adj x y := ⟨hne, hn⟩
    rw [hc] at this
    exact this)
  by_cases hu : G.degree u = Fintype.card V - 1
  · obtain ⟨x, y, hxy, hnxy⟩ : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra h
      push Not at h
      exact hG (by ext x y; exact ⟨fun ha ↦ ha.ne, fun hne ↦ h x y hne⟩)
    have hx_deg : Gᶜ.degree x ≥ 1 := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (Gᶜ.mem_neighborFinset x y).mpr ⟨hxy, hnxy⟩⟩
    have hlow := Gᶜ.add_one_le_maxLapEigenvalue_of_ne_bot hc_ne x
    have hc_compl := G.ascLapEigenvalue_add_compl (i := ⟨1, Fintype.one_lt_card⟩) le_rfl
    have hrev_idx : (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl
    rw [ascLapEigenvalue_one_eq_algebraicConnectivity, hrev_idx,
      ascLapEigenvalue_last_eq_maxLapEigenvalue] at hc_compl
    have hdc : Gᶜ.degree x = Fintype.card V - 1 - G.degree x := G.degree_compl x
    have hx_le : G.degree x ≤ Fintype.card V - 2 := by rw [hdc] at hx_deg; omega
    have hu_cast : (G.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [hu, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hdc_cast : (Gᶜ.degree x : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree x : ℝ) := by
      rw [hdc, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts x)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hx_cast : (G.degree x : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
      rw [← Nat.cast_two, ← Nat.cast_sub hcard2]
      exact_mod_cast hx_le
    linarith
  · have hu_pos : 0 < Gᶜ.degree u := by
      rw [G.degree_compl]
      have := G.degree_lt_card_verts u
      omega
    have hlow := Gᶜ.add_one_le_maxLapEigenvalue_of_degree_pos hu_pos
    have hc_compl := G.ascLapEigenvalue_add_compl (i := ⟨1, Fintype.one_lt_card⟩) le_rfl
    have hrev_idx : (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl
    rw [ascLapEigenvalue_one_eq_algebraicConnectivity, hrev_idx,
      ascLapEigenvalue_last_eq_maxLapEigenvalue] at hc_compl
    have hdc : (Gᶜ.degree u : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree u : ℝ) := by
      rw [G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    linarith

end BasicSpectral

/-! ### 3. Disjoint-Sum and Vertex-Deletion Spectral Estimates -/

section SumAndErase

variable {V : Type*}

/-- Block action of the combinatorial Laplacian on a disjoint graph sum `G₁ ⊕g G₂`. -/
theorem sum_lapMatrix_mulVec_elim {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (G₁ : SimpleGraph A) (G₂ : SimpleGraph B)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (y : A → ℝ) (z : B → ℝ) :
    (G₁ ⊕g G₂).lapMatrix ℝ *ᵥ Sum.elim y z =
      Sum.elim (G₁.lapMatrix ℝ *ᵥ y) (G₂.lapMatrix ℝ *ᵥ z) := by
  ext x
  cases x with
  | inl a =>
    change ((G₁ ⊕g G₂).lapMatrix ℝ *ᵥ Sum.elim y z) (.inl a) = (G₁.lapMatrix ℝ *ᵥ y) a
    simp only [Matrix.mulVec, dotProduct, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply, adjMatrix_apply, Fintype.sum_sum_type]
    have hdeg : (G₁ ⊕g G₂).degree (.inl a) = G₁.degree a := G₁.degree_sum_inl a
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a' _ ↦ by
        simp only [Sum.elim_inl]
        congr 2
        by_cases ha : a = a'
        · subst ha
          simp only [↓reduceIte]
          exact congrArg (Nat.cast (R := ℝ)) (by convert hdeg)
        · simp [ha])
      (Finset.sum_eq_zero fun b' _ ↦ by simp)).trans (add_zero _)
  | inr b =>
    change ((G₁ ⊕g G₂).lapMatrix ℝ *ᵥ Sum.elim y z) (.inr b) = (G₂.lapMatrix ℝ *ᵥ z) b
    simp only [Matrix.mulVec, dotProduct, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply, adjMatrix_apply, Fintype.sum_sum_type]
    have hdeg : (G₁ ⊕g G₂).degree (.inr b) = G₂.degree b := degree_sum_inr (G := G₁) (H := G₂) b
    refine (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a' _ ↦ by simp)
      (Finset.sum_congr rfl fun b' _ ↦ by
        simp only [Sum.elim_inr]
        congr 2
        by_cases hb : b = b'
        · subst hb
          simp only [↓reduceIte]
          exact congrArg (Nat.cast (R := ℝ)) (by convert hdeg)
        · simp [hb])).trans (zero_add _)

/-- If `H ≠ ⊥` on nonempty `B` and `A` is nonempty, then the `|B|`-th ascending Laplacian
eigenvalue of `K_A ⊕_g H` is at least `1`. -/
theorem one_le_ascLapEigenvalue_top_sum {A B : Type*} [Fintype A] [Fintype B]
    (H : SimpleGraph B) (hA : 1 ≤ Fintype.card A) (hB : 1 ≤ Fintype.card B) (hH : H ≠ ⊥) :
    1 ≤ ((⊤ : SimpleGraph A) ⊕g H).ascLapEigenvalue ⟨Fintype.card B, by simp; omega⟩ := by
  classical
  let G := (⊤ : SimpleGraph A) ⊕g H
  have hneB : Nonempty B := Fintype.card_pos_iff.mp hB
  obtain ⟨b₀, hb₀⟩ : ∃ b : B, 1 ≤ H.degree b := by
    by_contra h
    push Not at h
    apply hH
    ext x y
    simp only [bot_adj, iff_false]
    intro hadj
    have := (H.degree_pos_iff_exists_adj x).mpr ⟨y, hadj⟩
    have := h x
    omega
  have hmax_ge : (2 : ℝ) ≤ H.maxLapEigenvalue := by
    have h1 := H.add_one_le_maxLapEigenvalue_of_ne_bot hH b₀
    have h2 : (2 : ℝ) ≤ (H.degree b₀ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hb₀ 1
    exact h2.trans h1
  let hHH := H.isHermitian_lapMatrix ℝ
  let eB := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card B))
  let uB : B → ℝ := ⇑(hHH.eigenvectorBasis (eB ⟨0, hB⟩))
  have huB_dot : uB ⬝ᵥ uB = 1 := by
    have hnorm : ‖hHH.eigenvectorBasis (eB ⟨0, hB⟩)‖ ^ 2 = 1 := by
      rw [hHH.eigenvectorBasis.orthonormal.1 _, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, uB, Real.norm_eq_abs, sq_abs] using hnorm
  have huB_eig : H.lapMatrix ℝ *ᵥ uB = H.maxLapEigenvalue • uB := by
    have h := hHH.mulVec_eigenvectorBasis (eB ⟨0, hB⟩)
    rw [Matrix.IsHermitian.eigenvalues, eB.symm_apply_apply] at h
    rw [maxLapEigenvalue_def, dite_eq_left (by omega : 0 < Fintype.card B)]
    exact h
  let sumA : (A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ a : A, y a
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  let WA : Submodule ℝ (A → ℝ) := LinearMap.ker sumA
  have hWA_dim : Module.finrank ℝ WA = Fintype.card A - 1 := by
    have hneA : Nonempty A := Fintype.card_pos_iff.mp hA
    obtain ⟨a₀⟩ := hneA
    have hsurj : LinearMap.range sumA = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨Pi.single a₀ r, ?_⟩
      simp [sumA]
    have hadd := LinearMap.finrank_range_add_finrank_ker sumA
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hadd
    change 1 + Module.finrank ℝ WA = Fintype.card A at hadd
    omega
  let F : Submodule ℝ (A ⊕ B → ℝ) :=
    { carrier := {x | (∑ a : A, x (.inl a) = 0) ∧ ∃ c : ℝ, ∀ b : B, x (.inr b) = c * uB b}
      zero_mem' := ⟨by simp, 0, fun _ ↦ by simp⟩
      add_mem' := by
        rintro x y ⟨hx0, cx, hcx⟩ ⟨hy0, cy, hcy⟩
        refine ⟨?_, cx + cy, fun b ↦ ?_⟩
        · simp [Finset.sum_add_distrib, hx0, hy0]
        · simp [hcx b, hcy b, add_mul]
      smul_mem' := by
        rintro r x ⟨hx0, cx, hcx⟩
        refine ⟨?_, r * cx, fun b ↦ ?_⟩
        · simp [← Finset.mul_sum, hx0]
        · simp [hcx b, mul_assoc] }
  let e : F ≃ₗ[ℝ] WA × ℝ :=
    { toFun := fun x ↦ (⟨fun a ↦ x.1 (.inl a), x.2.1⟩, (fun b ↦ x.1 (.inr b)) ⬝ᵥ uB)
      map_add' := fun x y ↦ by
        ext a
        · rfl
        · simp [dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext a
        · rfl
        · simp [dotProduct, mul_assoc, Finset.mul_sum]
      invFun := fun ⟨y, c⟩ ↦ ⟨Sum.elim y.1 (c • uB), y.2, c, fun b ↦ by simp⟩
      left_inv := fun ⟨x, hx0, c, hc⟩ ↦ Subtype.ext <| funext fun s ↦ by
        cases s with
        | inl a => rfl
        | inr b =>
          have hdot : (fun b' ↦ x (.inr b')) ⬝ᵥ uB = c := by
            simp only [dotProduct, hc, mul_assoc]
            rw [← Finset.mul_sum]
            simpa [dotProduct] using congrArg (c * ·) huB_dot
          simp [hdot, hc b]
      right_inv := fun ⟨⟨y, hy⟩, c⟩ ↦ by
        ext a
        · rfl
        · simp only [dotProduct, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum]
          simpa [dotProduct] using congrArg (c * ·) huB_dot }
  have hF_dim : Module.finrank ℝ F = Fintype.card (A ⊕ B) - Fintype.card B := by
    rw [e.finrank_eq, Module.finrank_prod, hWA_dim, Module.finrank_self, Fintype.card_sum]
    omega
  have hF_pos : 1 ≤ Module.finrank ℝ F := by rw [hF_dim, Fintype.card_sum]; omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
    rw [h, finrank_bot] at hF_pos; omega
  have hinf_le :
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (G.lapMatrix ℝ)) F ≤
        G.ascLapEigenvalue ⟨Fintype.card B, by simp; omega⟩ := by
    rw [ascLapEigenvalue_apply, ← (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
      (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_maxMinFunctional, ← hF_dim]
    have hbddA : BddAbove {r : ℝ | ∃ F' : Submodule ℝ (A ⊕ B → ℝ),
        Module.finrank ℝ F' = Module.finrank ℝ F ∧
          Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (G.lapMatrix ℝ)) F' = r} := by
      have : Nonempty (A ⊕ B) := ⟨.inr hneB.some⟩
      refine ⟨(G.isHermitian_lapMatrix ℝ).eigenvaluesInc
        ⟨Fintype.card (A ⊕ B) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩
      rintro r ⟨F', hF', rfl⟩
      obtain ⟨z, hzF', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
        rw [h, finrank_bot] at hF'; omega
      exact (csInf_le ((G.isHermitian_lapMatrix ℝ).bddBelow_rayleighQuotient F')
        ⟨z, hzF', hz0, rfl⟩).trans
          ((G.isHermitian_lapMatrix ℝ).rayleighQuotient_le_eigenvaluesInc_last hz0)
    exact le_csSup hbddA ⟨F, rfl, rfl⟩
  refine le_trans ?_ hinf_le
  refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ ?_
  rintro r ⟨x, ⟨hx0, c, hc⟩, hxne, rfl⟩
  rw [Matrix.le_rayleighQuotient_iff hxne]
  let y : A → ℝ := fun a ↦ x (.inl a)
  have hx_elim : x = Sum.elim y (c • uB) := funext fun s ↦ by
    cases s with
    | inl a => rfl
    | inr b => simpa using hc b
  rw [hx_elim, sum_lapMatrix_mulVec_elim]
  have hdot_sum : Sum.elim y (c • uB) ⬝ᵥ Sum.elim y (c • uB) =
      (y ⬝ᵥ y) + ((c • uB) ⬝ᵥ (c • uB)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hquad_sum :
      Sum.elim y (c • uB) ⬝ᵥ Sum.elim ((⊤ : SimpleGraph A).lapMatrix ℝ *ᵥ y)
          (H.lapMatrix ℝ *ᵥ (c • uB)) =
        y ⬝ᵥ ((⊤ : SimpleGraph A).lapMatrix ℝ *ᵥ y) +
          (c • uB) ⬝ᵥ (H.lapMatrix ℝ *ᵥ (c • uB)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hy_nonneg : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hA_quad : y ⬝ᵥ y ≤ y ⬝ᵥ ((⊤ : SimpleGraph A).lapMatrix ℝ *ᵥ y) := by
    rw [dotProduct_lapMatrix_top_mulVec, hx0, zero_pow two_ne_zero, sub_zero]
    exact le_mul_of_one_le_left hy_nonneg (by exact_mod_cast hA)
  have hB_lhs : (c • uB) ⬝ᵥ (c • uB) = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, huB_dot, smul_eq_mul, smul_eq_mul, mul_one, ← sq]
  have hB_rhs : (c • uB) ⬝ᵥ (H.lapMatrix ℝ *ᵥ (c • uB)) = c ^ 2 * H.maxLapEigenvalue := by
    rw [Matrix.mulVec_smul, huB_eig, smul_smul, smul_dotProduct, dotProduct_smul, huB_dot,
      smul_eq_mul, smul_eq_mul, mul_one]
    ring
  have hB_quad : (c • uB) ⬝ᵥ (c • uB) ≤ (c • uB) ⬝ᵥ (H.lapMatrix ℝ *ᵥ (c • uB)) := by
    rw [hB_lhs, hB_rhs]
    nlinarith [sq_nonneg c, hmax_ge]
  linarith

/-- Deleting an isolated vertex `v` (`H.degree v = 0`) satisfies
`H.ascLapEigenvalue k ≤ (H - v).ascLapEigenvalue (k - 1)` for `1 ≤ k < |V|`. -/
theorem ascLapEigenvalue_erase_isolated [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) (hv : H.degree v = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card V) :
    let V' : Set V := {w : V | w ≠ v}
    let H₀ := H.induce V'
    H.ascLapEigenvalue ⟨k, hk⟩ ≤
      H₀.ascLapEigenvalue ⟨k - 1, by
        have hcv : Fintype.card V' = Fintype.card V - 1 := by
          change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
        omega⟩ := by
  intro V' H₀
  classical
  have hcv : Fintype.card V' = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
  have hn_adj : ∀ w : V, ¬ H.Adj v w := fun w hadj ↦ by
    have := (H.degree_pos_iff_exists_adj v).mpr ⟨w, hadj⟩; omega
  have hn_adj' : ∀ w : V, ¬ H.Adj w v := fun w hadj ↦ hn_adj w hadj.symm
  let extZ : (V' → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y w ↦ if hw : w = v then 0 else y ⟨w, hw⟩
      map_add' := fun y₁ y₂ ↦ funext fun w ↦ by by_cases hw : w = v <;> simp [hw]
      map_smul' := fun r y ↦ funext fun w ↦ by by_cases hw : w = v <;> simp [hw] }
  have hext_inj : Function.Injective extZ := fun y₁ y₂ h ↦ funext fun ⟨w, hw⟩ ↦ by
    have h0 := congr_fun h w
    have hw' : w ≠ v := hw
    dsimp [extZ] at h0
    rwa [dite_eq_right hw', dite_eq_right hw'] at h0
  let ev : V → ℝ := Pi.single v (1 : ℝ)
  have hev_ne : ev ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 v; simp [ev] at this
  have hquad_add : ∀ (y : V' → ℝ) (c : ℝ),
      (extZ y + c • ev) ⬝ᵥ (H.lapMatrix ℝ *ᵥ (extZ y + c • ev)) =
        y ⬝ᵥ (H₀.lapMatrix ℝ *ᵥ y) := fun y c ↦ by
    rw [← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ,
      ← Matrix.toLinearMap₂'_apply', H₀.lapMatrix_toLinearMap₂' ℝ]
    congr 1
    have hsplit : ∀ w₁ w₂ : V,
        (if H.Adj w₁ w₂ then ((extZ y + c • ev) w₁ - (extZ y + c • ev) w₂) ^ 2 else 0) =
          if hw₁ : w₁ = v then 0 else if hw₂ : w₂ = v then 0 else
            if H₀.Adj ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ then (y ⟨w₁, hw₁⟩ - y ⟨w₂, hw₂⟩) ^ 2 else 0 := by
      intro w₁ w₂
      by_cases hw₁ : w₁ = v
      · subst hw₁; simp [hn_adj w₂]
      · by_cases hw₂ : w₂ = v
        · subst hw₂; simp [hn_adj' w₁]
        · simp only [hw₁, hw₂, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extZ,
            LinearMap.coe_mk, AddHom.coe_mk, ev, Pi.single_eq_of_ne hw₁, Pi.single_eq_of_ne hw₂,
            mul_zero, add_zero, H₀, SimpleGraph.induce_adj]
    simp_rw [hsplit]
    have hsum1 : ∀ f : (w₁ : V) → w₁ ≠ v → V → ℝ,
        (∑ w₁ : V, ∑ w₂ : V, if hw₁ : w₁ = v then (0 : ℝ) else f w₁ hw₁ w₂) =
          ∑ w₁ : V', ∑ w₂ : V, f w₁.1 w₁.2 w₂ := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ
        (fun w₁ ↦ ∑ w₂ : V, if hw₁ : w₁ = v then (0 : ℝ) else f w₁ hw₁ w₂) (Finset.mem_univ v)]
      simp only [↓reduceDIte, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
        (fun w₁ ↦ ∑ w₂ : V, if hw₁ : w₁ = v then (0 : ℝ) else f w₁ hw₁ w₂)]
      refine Finset.sum_congr rfl fun ⟨w₁, hw₁⟩ _ ↦ ?_
      have hne : w₁ ≠ v := hw₁
      simp [hne]
    have hsum2 : ∀ g : (w₂ : V) → w₂ ≠ v → ℝ,
        (∑ w₂ : V, if hw₂ : w₂ = v then (0 : ℝ) else g w₂ hw₂) =
          ∑ w₂ : V', g w₂.1 w₂.2 := fun g ↦ by
      rw [← Finset.add_sum_erase Finset.univ
        (fun w₂ ↦ if hw₂ : w₂ = v then (0 : ℝ) else g w₂ hw₂) (Finset.mem_univ v)]
      simp only [↓reduceDIte, zero_add]
      rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
        (fun w₂ ↦ if hw₂ : w₂ = v then (0 : ℝ) else g w₂ hw₂)]
      refine Finset.sum_congr rfl fun ⟨w₂, hw₂⟩ _ ↦ ?_
      have hne : w₂ ≠ v := hw₂
      simp [hne]
    rw [hsum1]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    exact hsum2 fun w₂ hw₂ ↦ if H₀.Adj w₁ ⟨w₂, hw₂⟩ then (y w₁ - y ⟨w₂, hw₂⟩) ^ 2 else 0
  have hdot_add : ∀ (y : V' → ℝ) (c : ℝ),
      (extZ y + c • ev) ⬝ᵥ (extZ y + c • ev) = y ⬝ᵥ y + c ^ 2 := fun y c ↦ by
    have h1 : ∀ w : V, (extZ y + c • ev) w * (extZ y + c • ev) w =
        if hw : w = v then c ^ 2 else y ⟨w, hw⟩ * y ⟨w, hw⟩ := fun w ↦ by
      by_cases hw : w = v
      · subst hw; simp [extZ, ev]; ring
      · simp [extZ, ev, hw]
    simp only [dotProduct, h1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [↓reduceDIte]
    rw [add_comm]
    congr 1
    rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
      (fun x ↦ if hw : x = v then c ^ 2 else y ⟨x, hw⟩ * y ⟨x, hw⟩)]
    refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
    have hne : x ≠ v := hx
    simp [hne]
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply,
    ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    ← (H₀.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional,
    (H₀.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional]
  have hidx : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hidx]
  have hne_set : {r : ℝ | ∃ F₀ : Submodule ℝ (V' → ℝ),
      Module.finrank ℝ F₀ = k ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ = r}.Nonempty := by
    obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank
      (show k ≤ Module.finrank ℝ (V' → ℝ) by rw [Module.finrank_fintype_fun_eq_card, hcv]; omega)
    exact ⟨_, Submodule.span ℝ (Set.range u), by rw [finrank_span_eq_card hu, Fintype.card_fin],
      rfl⟩
  refine le_csInf hne_set ?_
  rintro r ⟨F₀, hF₀, rfl⟩
  let F : Submodule ℝ (V → ℝ) := F₀.map extZ ⊔ (ℝ ∙ ev)
  have hdisj : Disjoint (F₀.map extZ) (ℝ ∙ ev) := by
    rw [Submodule.disjoint_def]
    rintro z ⟨y, hyF₀, rfl⟩ hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, hc⟩ := hz
    have hcv0 : (c • ev) v = 0 := by
      have := congr_fun hc v
      simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte] at this
      exact this
    have hc0 : c = 0 := by simpa [ev] using hcv0
    rw [← hc, hc0, zero_smul]
  have hF_dim : Module.finrank ℝ F = k + 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F₀.map extZ) (ℝ ∙ ev)
    have hmap : Module.finrank ℝ (F₀.map extZ) = Module.finrank ℝ F₀ :=
      (Submodule.equivMapOfInjective extZ hext_inj F₀).finrank_eq.symm
    rw [hdisj.eq_bot, finrank_bot, add_zero, hmap, hF₀, finrank_span_singleton hev_ne] at hadd
    exact hadd
  have hbddB : BddBelow {s : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F' = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H.lapMatrix ℝ)) F' = s} := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨(H.isHermitian_lapMatrix ℝ).eigenvaluesInc ⟨0, Fintype.card_pos⟩, ?_⟩
    rintro s ⟨F', hF', rfl⟩
    obtain ⟨x, hxF', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
      rw [h, finrank_bot] at hF'; omega
    exact ((H.isHermitian_lapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
      (le_csSup ((H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F') ⟨x, hxF', hx0, rfl⟩)
  refine (csInf_le hbddB ⟨F, hF_dim, rfl⟩).trans ?_
  have hF_pos : 1 ≤ Module.finrank ℝ F := by rw [hF_dim]; omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
    rw [h, finrank_bot] at hF_pos; omega
  refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ ?_
  rintro s ⟨x, hxF, hxne, rfl⟩
  obtain ⟨z, ⟨y, hyF₀, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hxF
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hsup_nn : 0 ≤ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ := by
    obtain ⟨y₀, hy₀F₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F₀ = ⊥) ↦ by
      rw [h, finrank_bot] at hF₀; omega
    have hr0 : 0 ≤ Matrix.rayleighQuotient (H₀.lapMatrix ℝ) y₀ := by
      rw [Matrix.le_rayleighQuotient_iff hy₀0, zero_mul]
      simpa only [star_trivial] using (H₀.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg y₀
    exact hr0.trans (le_csSup ((H₀.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F₀)
      ⟨y₀, hy₀F₀, hy₀0, rfl⟩)
  rw [Matrix.rayleighQuotient_le_iff hxne, hquad_add, hdot_add]
  by_cases hy0 : y = 0
  · subst hy0
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact mul_nonneg hsup_nn (sq_nonneg c)
  · have hry : Matrix.rayleighQuotient (H₀.lapMatrix ℝ) y ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ :=
      le_csSup ((H₀.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F₀) ⟨y, hyF₀, hy0, rfl⟩
    rw [Matrix.rayleighQuotient_le_iff hy0] at hry
    have hmc : 0 ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ * c ^ 2 :=
      mul_nonneg hsup_nn (sq_nonneg c)
    nlinarith

/-- Deleting a universal vertex `v` (`H.degree v = |V| - 1`) satisfies
`H.ascLapEigenvalue k ≤ (H - v).ascLapEigenvalue k + 1` for `k + 1 < |V|`. -/
theorem ascLapEigenvalue_erase_universal [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) (hv : H.degree v = Fintype.card V - 1)
    {k : ℕ} (hk : k + 1 < Fintype.card V) :
    let V' : Set V := {w : V | w ≠ v}
    let H₀ := H.induce V'
    H.ascLapEigenvalue ⟨k, by omega⟩ ≤
      H₀.ascLapEigenvalue ⟨k, by
        have hcv : Fintype.card V' = Fintype.card V - 1 := by
          change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
        omega⟩ + 1 := by
  intro V' H₀
  classical
  have hcv : Fintype.card V' = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
  have hadj_v : ∀ w : V, w ≠ v → H.Adj v w := fun w hw ↦ by
    have hcard : (H.neighborFinset v).card = (Finset.univ.erase v).card := by
      rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hv]
    have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨((H.mem_neighborFinset v x).mp hx).ne', Finset.mem_univ x⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx : w ∈ H.neighborFinset v := heq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    exact (H.mem_neighborFinset v w).mp hx
  let extZ : (V' → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y w ↦ if hw : w = v then 0 else y ⟨w, hw⟩
      map_add' := fun y₁ y₂ ↦ funext fun w ↦ by by_cases hw : w = v <;> simp [hw]
      map_smul' := fun r y ↦ funext fun w ↦ by by_cases hw : w = v <;> simp [hw] }
  have hext_inj : Function.Injective extZ := fun y₁ y₂ h ↦ funext fun ⟨w, hw⟩ ↦ by
    have h0 := congr_fun h w
    have hw' : w ≠ v := hw
    dsimp [extZ] at h0
    rwa [dite_eq_right hw', dite_eq_right hw'] at h0
  have hquad_eq : ∀ y : V' → ℝ,
      extZ y ⬝ᵥ (H.lapMatrix ℝ *ᵥ extZ y) =
        y ⬝ᵥ (H₀.lapMatrix ℝ *ᵥ y) + y ⬝ᵥ y := fun y ↦ by
    rw [← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ,
      ← Matrix.toLinearMap₂'_apply', H₀.lapMatrix_toLinearMap₂' ℝ]
    have hsplit :
        (∑ w₁ : V, ∑ w₂ : V, if H.Adj w₁ w₂ then (extZ y w₁ - extZ y w₂) ^ 2 else 0) =
          (∑ w₁ : V', ∑ w₂ : V', if H₀.Adj w₁ w₂ then (y w₁ - y w₂) ^ 2 else 0) +
            2 * ∑ w : V', y w ^ 2 := by
      have h1 : (∑ w₁ : V, ∑ w₂ : V, if H.Adj w₁ w₂ then (extZ y w₁ - extZ y w₂) ^ 2 else 0) =
          (∑ w₂ : V, if H.Adj v w₂ then (extZ y v - extZ y w₂) ^ 2 else 0) +
            ∑ w₁ : V', ∑ w₂ : V, if H.Adj w₁.1 w₂ then (extZ y w₁.1 - extZ y w₂) ^ 2 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        congr 1
        exact Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
          (fun w₁ ↦ ∑ w₂ : V, if H.Adj w₁ w₂ then (extZ y w₁ - extZ y w₂) ^ 2 else 0)
      have hv_row : (∑ w₂ : V, if H.Adj v w₂ then (extZ y v - extZ y w₂) ^ 2 else 0) =
          ∑ w : V', y w ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [H.loopless.irrefl v, ↓reduceIte, zero_add]
        rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
          (fun w₂ ↦ if H.Adj v w₂ then (extZ y v - extZ y w₂) ^ 2 else 0)]
        exact Finset.sum_congr rfl fun ⟨w₂, hw₂⟩ _ ↦ by
          have hw₂' : w₂ ≠ v := hw₂
          simp [extZ, hadj_v w₂ hw₂', hw₂']
      have hrest : (∑ w₁ : V', ∑ w₂ : V,
          if H.Adj w₁.1 w₂ then (extZ y w₁.1 - extZ y w₂) ^ 2 else 0) =
            (∑ w₁ : V', ∑ w₂ : V', if H₀.Adj w₁ w₂ then (y w₁ - y w₂) ^ 2 else 0) +
              ∑ w : V', y w ^ 2 := by
        have hrow : ∀ w₁ : V',
            (∑ w₂ : V, if H.Adj w₁.1 w₂ then (extZ y w₁.1 - extZ y w₂) ^ 2 else 0) =
              (∑ w₂ : V', if H₀.Adj w₁ w₂ then (y w₁ - y w₂) ^ 2 else 0) + y w₁ ^ 2 := fun w₁ ↦ by
          have hadj1 : H.Adj w₁.1 v := (hadj_v w₁.1 w₁.2).symm
          have hw1' : w₁.1 ≠ v := w₁.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), add_comm]
          simp only [hadj1, ↓reduceIte]
          congr 1
          · rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
              (fun w₂ ↦ if H.Adj w₁.1 w₂ then (extZ y w₁.1 - extZ y w₂) ^ 2 else 0)]
            exact Finset.sum_congr rfl fun ⟨w₂, hw₂⟩ _ ↦ by
              have hw2' : w₂ ≠ v := hw₂
              simp [extZ, hw1', hw2', H₀]
          · simp [extZ, hw1']
        simp_rw [hrow, Finset.sum_add_distrib]
      rw [h1, hv_row, hrest]; ring
    rw [hsplit]
    have hdot_eq : y ⬝ᵥ y = ∑ w : V', y w ^ 2 := by simp [dotProduct, sq]
    rw [hdot_eq]; ring
  have hdot_eq : ∀ y : V' → ℝ, extZ y ⬝ᵥ extZ y = y ⬝ᵥ y := fun y ↦ by
    have h1 : ∀ w : V, extZ y w * extZ y w = if hw : w = v then 0 else y ⟨w, hw⟩ * y ⟨w, hw⟩ :=
      fun w ↦ by by_cases hw : w = v <;> simp [extZ, hw]
    simp only [dotProduct, h1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [↓reduceDIte, zero_add]
    rw [Finset.sum_subtype (p := (· ∈ V')) (Finset.univ.erase v) (fun _ ↦ by simp [V'])
      (fun x ↦ if hw : x = v then (0 : ℝ) else y ⟨x, hw⟩ * y ⟨x, hw⟩)]
    exact Finset.sum_congr rfl fun ⟨w, hw⟩ _ ↦ by
      have hw' : w ≠ v := hw
      simp [hw']
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply,
    ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    ← (H₀.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional,
    (H₀.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional]
  have hne_set : {r : ℝ | ∃ F₀ : Submodule ℝ (V' → ℝ),
      Module.finrank ℝ F₀ = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ = r}.Nonempty := by
    obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank
      (show k + 1 ≤ Module.finrank ℝ (V' → ℝ) by
        rw [Module.finrank_fintype_fun_eq_card, hcv]; omega)
    exact ⟨_, Submodule.span ℝ (Set.range u), by rw [finrank_span_eq_card hu, Fintype.card_fin],
      rfl⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf hne_set ?_
  rintro r ⟨F₀, hF₀, rfl⟩
  rw [sub_le_iff_le_add]
  let F : Submodule ℝ (V → ℝ) := F₀.map extZ
  have hF_dim : Module.finrank ℝ F = k + 1 := by
    have hmap : Module.finrank ℝ (F₀.map extZ) = Module.finrank ℝ F₀ :=
      (Submodule.equivMapOfInjective extZ hext_inj F₀).finrank_eq.symm
    rw [hmap, hF₀]
  have hbddB : BddBelow {s : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F' = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H.lapMatrix ℝ)) F' = s} := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨(H.isHermitian_lapMatrix ℝ).eigenvaluesInc ⟨0, Fintype.card_pos⟩, ?_⟩
    rintro s ⟨F', hF', rfl⟩
    obtain ⟨x, hxF', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
      rw [h, finrank_bot] at hF'; omega
    exact ((H.isHermitian_lapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
      (le_csSup ((H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F') ⟨x, hxF', hx0, rfl⟩)
  refine (csInf_le hbddB ⟨F, hF_dim, rfl⟩).trans ?_
  have hF_pos : 1 ≤ Module.finrank ℝ F := by rw [hF_dim]; omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
    rw [h, finrank_bot] at hF_pos; omega
  refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ ?_
  rintro s ⟨x, ⟨y, hyF₀, rfl⟩, hxne, rfl⟩
  have hyne : y ≠ 0 := fun h0 ↦ hxne (by rw [h0, map_zero])
  have hry : Matrix.rayleighQuotient (H₀.lapMatrix ℝ) y ≤
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H₀.lapMatrix ℝ)) F₀ :=
    le_csSup ((H₀.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F₀) ⟨y, hyF₀, hyne, rfl⟩
  rw [Matrix.rayleighQuotient_le_iff hxne, hquad_eq, hdot_eq]
  rw [Matrix.rayleighQuotient_le_iff hyne] at hry
  linarith

end SumAndErase

end SimpleGraph
