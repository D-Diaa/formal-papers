module

public import PaperLib.Combinatorics.Ramsey.SizeRamsey
public import PaperLib.Combinatorics.Ramsey.StarClique
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Tactic.Positivity

/-!
# Restricted Size Ramsey Numbers of Stars versus Cliques

This module establishes the Faudree–Sheehan exact formula for the restricted size Ramsey number
`r*(K_{1,k}, K_n)` together with the matching-complement Ramsey host graph
`K_{2m + 1} \setminus m K_2`, the partition obstruction for low-edge complements, and the
Erdős–Faudree–Rousseau–Schelp quadratic lower bound for the unrestricted size Ramsey number
`r̂(K_{1,k}, K_n)`.

## Main declarations

- `SimpleGraph.finMatching`, `SimpleGraph.finMatching_def`, `SimpleGraph.finMatching_adj`,
  `SimpleGraph.degree_finMatching_le_one`, `SimpleGraph.card_edgeFinset_finMatching`,
  `SimpleGraph.card_edgeFinset_compl_finMatching`,
  `SimpleGraph.isEdgeRamsey₂_compl_finMatching_starGraph_top`: the `m`-edge matching on
  `Fin (2 * m + 1)`, its exact edge counts, and the matching-complement `(K_{1,k}, K_n)` Ramsey
  theorem for even `k ≥ 2` via Brooks' theorem.
- `SimpleGraph.not_isEdgeRamsey₂_of_exists_induce_compl_minDegree_ge_one`: partition obstruction
  ruling out the `(K_{1,k}, K_n)` edge-Ramsey property on `k(n - 1) + 1` vertices whenever `Fᶜ`
  admits a `(k + 1)`-vertex induced subgraph of minimum degree at least `1`.
- `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_top`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_top_of_odd`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt_eq`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_top_of_le`: the Faudree–Sheehan exact formula
  for `r*(K_{1,k}, K_n)` (`2 ≤ k`, `2 ≤ n`) and its parity/regime corollaries.
- `SimpleGraph.mul_choose_two_le_sizeRamseyNumber₂_starGraph_top`,
  `SimpleGraph.erdos_faudree_rousseau_schelp_starGraph_top_lower_bound`: quadratic lower bounds for
  the unrestricted size Ramsey number `r̂(K_{1,k}, K_n)`.
- `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_two_two`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_two_three`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_starGraph_three_three`,
  `SimpleGraph.exists_nontrivial_finMatching_witness`: concrete evaluations and `[Nontrivial]`
  witnesses.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Private Arithmetic and Complement-Edge Helpers -/

section Helpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨r, hr⟩ := Nat.even_mul_pred_self m
  omega

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset] at h1 h2; exact ((compl_adj ..).mp h2).2 h1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.ne) (fun h ↦ h.1), fun h ↦ by
      by_cases ha : G.Adj x y
      · exact Or.inl ha
      · exact Or.inr ⟨h, ha⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_def, Set.ncard_eq_toFinset_card']

end Helpers

/-! ### 1. Matching-Complement Construction `K_{2m + 1} \setminus m K_2` -/

section FinMatching

/-- The `m`-edge matching on `Fin (2 * m + 1)`, pairing `2 * i` with `2 * i + 1` for each `i < m`
and leaving the final vertex `2 * m` isolated. -/
def finMatching (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2 ∧ u.val < 2 * m ∧ v.val < 2 * m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.finMatching`. -/
instance instDecidableRelFinMatchingAdj (m : ℕ) : DecidableRel (finMatching m).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2 ∧ u.val < 2 * m ∧ v.val < 2 * m))

/-- Definitional unfolding of `SimpleGraph.finMatching` adjacency. -/
lemma finMatching_def (m : ℕ) :
    (finMatching m).Adj =
      fun u v ↦ u ≠ v ∧ u.val / 2 = v.val / 2 ∧ u.val < 2 * m ∧ v.val < 2 * m := rfl

@[simp, grind =]
lemma finMatching_adj (m : ℕ) (u v : Fin (2 * m + 1)) :
    (finMatching m).Adj u v ↔
      u ≠ v ∧ u.val / 2 = v.val / 2 ∧ u.val < 2 * m ∧ v.val < 2 * m := Iff.rfl

/-- Every vertex of `SimpleGraph.finMatching m` has degree at most `1`. -/
theorem degree_finMatching_le_one (m : ℕ) (v : Fin (2 * m + 1)) :
    (finMatching m).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro x hx y hy
  rw [mem_neighborFinset, finMatching_adj] at hx hy
  have hxv : x.val ≠ v.val := fun h ↦ hx.1 (Fin.ext h).symm
  have hyv : y.val ≠ v.val := fun h ↦ hy.1 (Fin.ext h).symm
  exact Fin.ext (by omega)

/-- Exact edge count of `SimpleGraph.finMatching m`: it has exactly `m` edges. -/
theorem card_edgeFinset_finMatching (m : ℕ) : #(finMatching m).edgeFinset = m := by
  have hbij : #(Finset.univ : Finset (Fin m)) = #(finMatching m).edgeFinset := by
    refine Finset.card_bij
      (fun (i : Fin m) _ ↦ s((⟨2 * i.val, by omega⟩ : Fin (2 * m + 1)), ⟨2 * i.val + 1, by omega⟩))
      ?_ ?_ ?_
    · intro i _
      rw [mem_edgeFinset, mem_edgeSet, finMatching_adj]
      have hi := i.isLt
      exact ⟨fun h ↦ by simp only [Fin.mk.injEq] at h; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    · intro i _ j _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [Fin.mk.injEq] at h1; exact Fin.ext (by omega)
      · simp only [Fin.mk.injEq] at h1; omega
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, finMatching_adj] at he
      have huv : u.val ≠ v.val := fun h ↦ he.1 (Fin.ext h)
      refine ⟨⟨u.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [Sym2.eq_iff]
      by_cases hmod : u.val % 2 = 0
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact edge count of the matching complement `(SimpleGraph.finMatching m)ᶜ`. -/
theorem card_edgeFinset_compl_finMatching (m : ℕ) :
    #(finMatching m)ᶜ.edgeFinset = (2 * m + 1).choose 2 - m := by
  have hadd := card_edgeFinset_add_compl (finMatching m)
  rw [card_edgeFinset_finMatching, Fintype.card_fin] at hadd
  omega

/-- **Matching-complement Ramsey theorem.** For even `k ≥ 2` and any `n : ℕ`, the complement of the
`(k * (n - 1) / 2)`-edge matching on `Fin (k * (n - 1) + 1)` is two-color edge-Ramsey for
`(K_{1,k}, K_n)`. -/
theorem isEdgeRamsey₂_compl_finMatching_starGraph_top {k n : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    (finMatching (k * (n - 1) / 2))ᶜ.IsEdgeRamsey₂
      (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  set m := k * (n - 1) / 2
  have h2m : 2 * m = k * (n - 1) := by
    obtain ⟨t, rfl⟩ := heven
    have : (t + t) * (n - 1) = 2 * (t * (n - 1)) := by ring
    omega
  rw [isEdgeRamsey₂_starGraph_top_iff]
  intro R _ hRdeg
  have hRdeg' : ∀ v, R.degree v ≤ k - 1 := fun v ↦ by
    have := ncard_neighborSet_eq_degree R v ▸ hRdeg v
    omega
  have hcol : (R ⊔ finMatching m).Colorable k :=
    colorable_sup_of_even_of_degree_le_one heven hk R (finMatching m) hRdeg'
      (degree_finMatching_le_one m)
  have hlt : k * (n - 1) < Fintype.card (Fin (2 * m + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨S, hS⟩ := exists_isNIndepSet_of_colorable hcol hlt
  refine ⟨S, fun u hu v hv huv ↦ ?_, hS.2⟩
  have hnot : ¬ (R ⊔ finMatching m).Adj u v := hS.1 hu hv huv
  rw [sup_adj, not_or] at hnot
  exact (sdiff_adj ..).mpr ⟨(compl_adj ..).mpr ⟨huv, hnot.2⟩, hnot.1⟩

end FinMatching

/-! ### 2. Partition Obstruction and Faudree–Sheehan Restricted Size Ramsey Formula -/

section RestrictedSizeRamsey

/-- **Partition obstruction on `k(n - 1) + 1` vertices.** If `F` is a graph on `k(n - 1) + 1`
vertices (`1 ≤ k`, `2 ≤ n`) whose complement `Fᶜ` contains a `(k + 1)`-vertex induced subgraph of
minimum degree at least `1`, then `F` is not two-color edge-Ramsey for `(K_{1,k}, K_n)`. -/
theorem not_isEdgeRamsey₂_of_exists_induce_compl_minDegree_ge_one {V : Type*} [Fintype V]
    [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj] {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hcard : Fintype.card V = k * (n - 1) + 1)
    (hA : ∃ A : Finset V, #A = k + 1 ∧ 1 ≤ (Fᶜ.induce (A : Set V)).minDegree) :
    ¬ F.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  obtain ⟨A, hAcard, hAmin⟩ := hA
  have hAc_card : Fintype.card (Aᶜ : Finset V) = k * (n - 2) := by
    rw [Fintype.card_coe, Finset.card_compl, hcard, hAcard]
    have hmul : k * (n - 1) = k * (n - 2) + k := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_succ]
    omega
  let e : (Aᶜ : Finset V) ≃ Fin (k * (n - 2)) := Fintype.equivFinOfCardEq hAc_card
  let part : V → Fin (n - 1) := fun v ↦
    if hv : v ∈ A then ⟨0, by omega⟩
    else ⟨(e ⟨v, Finset.mem_compl.mpr hv⟩).val / k + 1, by
      have hdiv : (e ⟨v, Finset.mem_compl.mpr hv⟩).val / k < n - 2 :=
        Nat.div_lt_of_lt_mul (e ⟨v, Finset.mem_compl.mpr hv⟩).isLt
      omega⟩
  have hpart_zero : ∀ v : V, part v = ⟨0, by omega⟩ ↔ v ∈ A := fun v ↦ by
    by_cases hv : v ∈ A
    · simp only [part, hv, ↓reduceDIte]
    · simp only [part, hv, ↓reduceDIte, Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  let R : SimpleGraph V :=
    { Adj := fun u v ↦ F.Adj u v ∧ part u = part v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h.1⟩ }
  intro hF
  rw [isEdgeRamsey₂_starGraph_top_iff] at hF
  have hRdeg : ∀ v : V, (R.neighborSet v).ncard < k := fun v ↦ by
    rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
    by_cases hv : v ∈ A
    · have hv_deg : 1 ≤ (Fᶜ.induce (A : Set V)).degree ⟨v, hv⟩ :=
        hAmin.trans ((Fᶜ.induce (A : Set V)).minDegree_le_degree ⟨v, hv⟩)
      rw [← card_neighborFinset_eq_degree] at hv_deg
      obtain ⟨⟨w₀, hw₀A⟩, hw₀_nbr⟩ := Finset.card_pos.mp hv_deg
      have hw₀_compl : Fᶜ.Adj v w₀ :=
        ((Fᶜ.induce (A : Set V)).mem_neighborFinset ⟨v, hv⟩ ⟨w₀, hw₀A⟩).mp hw₀_nbr
      obtain ⟨hvw₀, hnotF⟩ := (compl_adj ..).mp hw₀_compl
      have hsub : R.neighborFinset v ⊆ (A.erase v).erase w₀ := fun u hu ↦ by
        obtain ⟨hFvu, hpart_eq⟩ := (R.mem_neighborFinset v u).mp hu
        have huA : u ∈ A := (hpart_zero u).mp (hpart_eq.symm.trans ((hpart_zero v).mpr hv))
        exact Finset.mem_erase.mpr
          ⟨fun huw₀ ↦ hnotF (huw₀ ▸ hFvu), Finset.mem_erase.mpr ⟨hFvu.ne', huA⟩⟩
      have hcard_er : #((A.erase v).erase w₀) = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw₀.symm, hw₀A⟩),
          Finset.card_erase_of_mem hv, hAcard]
        omega
      have := (Finset.card_le_card hsub).trans_eq hcard_er
      omega
    · let S : Finset V := insert v (R.neighborFinset v)
      have hnotA : ∀ u ∈ S, u ∉ A := fun u hu huA ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv huA
        · exact hv ((hpart_zero v).mp (((R.mem_neighborFinset v u).mp hu').2.trans
            ((hpart_zero u).mpr huA)))
      have hdiv_eq : ∀ u (hu : u ∈ S),
          (e ⟨u, Finset.mem_compl.mpr (hnotA u hu)⟩).val / k =
            (e ⟨v, Finset.mem_compl.mpr hv⟩).val / k := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rfl
        · have hpe := ((R.mem_neighborFinset v u).mp hu').2
          have hval := congrArg Fin.val hpe
          simp only [part, hv, hnotA u hu, ↓reduceDIte] at hval
          omega
      let f : V → Fin k := fun u ↦
        if hu : u ∈ A then ⟨0, hk⟩ else ⟨(e ⟨u, Finset.mem_compl.mpr hu⟩).val % k, Nat.mod_lt _ hk⟩
      have hinj : Set.InjOn f (S : Set V) := fun x hx y hy hxy ↦ by
        have hxS : x ∈ S := Finset.mem_coe.mp hx
        have hyS : y ∈ S := Finset.mem_coe.mp hy
        have hxA : x ∉ A := hnotA x hxS
        have hyA : y ∉ A := hnotA y hyS
        have hmod : (e ⟨x, Finset.mem_compl.mpr hxA⟩).val % k =
            (e ⟨y, Finset.mem_compl.mpr hyA⟩).val % k := by
          have := congrArg Fin.val hxy
          simpa only [f, hxA, hyA, ↓reduceDIte] using this
        have hdiv : (e ⟨x, Finset.mem_compl.mpr hxA⟩).val / k =
            (e ⟨y, Finset.mem_compl.mpr hyA⟩).val / k :=
          (hdiv_eq x hxS).trans (hdiv_eq y hyS).symm
        have heq_val : (e ⟨x, Finset.mem_compl.mpr hxA⟩).val =
            (e ⟨y, Finset.mem_compl.mpr hyA⟩).val := by
          have hx_dm := Nat.div_add_mod (e ⟨x, Finset.mem_compl.mpr hxA⟩).val k
          have hy_dm := Nat.div_add_mod (e ⟨y, Finset.mem_compl.mpr hyA⟩).val k
          rw [hdiv, hmod] at hx_dm
          exact hx_dm.symm.trans hy_dm
        exact congrArg Subtype.val (e.injective (Fin.ext heq_val))
      have hScard : #S ≤ k := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [show #S = #(R.neighborFinset v) + 1 from
        Finset.card_insert_of_notMem (R.notMem_neighborFinset_self v)] at hScard
      omega
  obtain ⟨C, hCclique, hCcard⟩ := hF R (fun _ _ h ↦ h.1) hRdeg
  have hpart_inj : Set.InjOn part (C : Set V) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hadj := (sdiff_adj ..).mp (hCclique hx hy hne)
    exact hadj.2 ⟨hadj.1, hxy⟩
  have hle := Finset.card_le_card_of_injOn part (fun _ _ ↦ Finset.mem_univ _) hpart_inj
  rw [Finset.card_univ, Fintype.card_fin, hCcard] at hle
  omega

/-- **Faudree–Sheehan restricted size Ramsey formula for stars versus cliques.** For all `2 ≤ k`
and `2 ≤ n`, the restricted size Ramsey number `r*(K_{1,k}, K_n)` equals
`(k * (n - 1) + 1).choose 2 - k.choose 2` when `n ≤ k` or `k` is odd, and
`(k * (n - 1) + 1).choose 2 - k * (n - 1) / 2` when `k < n` and `k` is even. -/
theorem restrictedSizeRamseyNumber₂_starGraph_top {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      if n ≤ k ∨ Odd k then
        (k * (n - 1) + 1).choose 2 - k.choose 2
      else
        (k * (n - 1) + 1).choose 2 - k * (n - 1) / 2 := by
  classical
  have hR_eq :
      edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
        k * (n - 1) + 1 := edgeRamseyNumber₂_starGraph_top k (by omega)
  apply le_antisymm
  · split_ifs with hcase
    · have hsum : (k * (n - 2) + 1) + k = k * (n - 1) + 1 := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_succ]; omega
      have hcard : Fintype.card (Fin (k * (n - 2) + 1) ⊕ Fin k) =
          edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsum, hR_eq]
      have hle := restrictedSizeRamseyNumber₂_le_card_edgeFinset hcard
        (isEdgeRamsey₂_completeJoinIndep_starGraph_top k hn)
      rwa [card_edgeFinset_completeJoinIndep, hsum] at hle
    · push Not at hcase
      have heven : Even k := hcase.2
      have h2m : 2 * (k * (n - 1) / 2) = k * (n - 1) := by
        obtain ⟨t, rfl⟩ := heven
        have : (t + t) * (n - 1) = 2 * (t * (n - 1)) := by ring
        omega
      have hcard : Fintype.card (Fin (2 * (k * (n - 1) / 2) + 1)) =
          edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
        rw [Fintype.card_fin, h2m, hR_eq]
      have hle := restrictedSizeRamseyNumber₂_le_card_edgeFinset hcard
        (isEdgeRamsey₂_compl_finMatching_starGraph_top hk heven)
      rwa [card_edgeFinset_compl_finMatching, h2m] at hle
  · obtain ⟨F, hF, hFcard⟩ :=
      exists_isEdgeRamsey₂_card_edgeFinset_eq_restrictedSizeRamseyNumber₂
        (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n))
    rw [← hFcard]
    have hVcard : Fintype.card (Fin (edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1)))
        (⊤ : SimpleGraph (Fin n)))) = k * (n - 1) + 1 := by
      rw [Fintype.card_fin, hR_eq]
    have hsum := card_edgeFinset_add_compl F
    rw [hVcard] at hsum
    by_contra! hlt
    have hchoose_le : k.choose 2 ≤ (k * (n - 1) + 1).choose 2 :=
      Nat.choose_le_choose 2 (by
        have := Nat.le_mul_of_pos_right k (by omega : 0 < n - 1); omega)
    split_ifs at hlt with hcase
    · have hcompl_ge : k.choose 2 + 1 ≤ #Fᶜ.edgeFinset := by omega
      rcases hcase with hnk | hodd
      · have h2c : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
        have hmul_le : k * (n - 1) ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
        have hlt_two : Fintype.card (Fin (edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1)))
            (⊤ : SimpleGraph (Fin n)))) < 2 * #Fᶜ.edgeFinset := by
          rw [hVcard]; omega
        exact not_isEdgeRamsey₂_of_exists_induce_compl_minDegree_ge_one (by omega) hn hVcard
          (exists_induce_minDegree_ge_one_of_card_lt_two_mul_edgeFinset hk hcompl_ge hlt_two) hF
      · exact not_isEdgeRamsey₂_of_exists_induce_compl_minDegree_ge_one (by omega) hn hVcard
          (exists_induce_minDegree_ge_one_of_odd (by obtain ⟨t, rfl⟩ := hodd; omega) hodd
            hcompl_ge) hF
    · push Not at hcase
      have heven : Even k := hcase.2
      have h2m : 2 * (k * (n - 1) / 2) = k * (n - 1) := by
        obtain ⟨t, rfl⟩ := heven
        have : (t + t) * (n - 1) = 2 * (t * (n - 1)) := by ring
        omega
      have h2choose : 2 * (k * (n - 1) + 1).choose 2 = (k * (n - 1) + 1) * (k * (n - 1)) := by
        simpa only [Nat.add_sub_cancel] using two_mul_choose_two (k * (n - 1) + 1)
      have hm_le : k * (n - 1) / 2 ≤ (k * (n - 1) + 1).choose 2 := by
        have := Nat.le_mul_of_pos_left (k * (n - 1)) (by omega : 0 < k * (n - 1) + 1)
        omega
      have hcompl_ge_m : k * (n - 1) / 2 + 1 ≤ #Fᶜ.edgeFinset := by omega
      have h2k : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
      have hmul_le : k * (k - 1) ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
      have hcompl_ge : k.choose 2 + 1 ≤ #Fᶜ.edgeFinset := by omega
      have hlt_two : Fintype.card (Fin (edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1)))
          (⊤ : SimpleGraph (Fin n)))) < 2 * #Fᶜ.edgeFinset := by
        rw [hVcard]; omega
      exact not_isEdgeRamsey₂_of_exists_induce_compl_minDegree_ge_one (by omega) hn hVcard
        (exists_induce_minDegree_ge_one_of_card_lt_two_mul_edgeFinset hk hcompl_ge hlt_two) hF

/-- Faudree–Sheehan restricted size Ramsey formula when `k` is odd (`2 ≤ k`, `2 ≤ n`). -/
theorem restrictedSizeRamseyNumber₂_starGraph_top_of_odd {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      (k * (n - 1) + 1).choose 2 - k.choose 2 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top hk hn]
  simp only [hodd, or_true, ↓reduceIte]

/-- Faudree–Sheehan restricted size Ramsey formula when `k` is even and `k < n` (`2 ≤ k`). -/
theorem restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt {k n : ℕ} (hk : 2 ≤ k)
    (heven : Even k) (hkn : k < n) :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      (k * (n - 1) + 1).choose 2 - k * (n - 1) / 2 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top hk (by omega)]
  have hcond : ¬ (n ≤ k ∨ Odd k) := by
    rintro (hle | hodd)
    · omega
    · exact Nat.not_odd_iff_even.mpr heven hodd
  simp only [hcond, ↓reduceIte]

/-- Simplified quadratic form of the Faudree–Sheehan restricted size Ramsey formula when `k` is even
and `k < n` (`2 ≤ k`): `r*(K_{1,k}, K_n) = k ^ 2 * (n - 1) ^ 2 / 2`. -/
theorem restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt_eq {k n : ℕ} (hk : 2 ≤ k)
    (heven : Even k) (hkn : k < n) :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      k ^ 2 * (n - 1) ^ 2 / 2 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt hk heven hkn]
  obtain ⟨t, rfl⟩ := heven
  set m := t * (n - 1)
  have hkn_eq : (t + t) * (n - 1) = 2 * m := by dsimp only [m]; ring
  have hsq : (t + t) ^ 2 * (n - 1) ^ 2 = 2 * (2 * m ^ 2) := by dsimp only [m]; ring
  have h2c : 2 * (2 * m + 1).choose 2 = (2 * m + 1) * (2 * m) := by
    simpa only [Nat.add_sub_cancel] using two_mul_choose_two (2 * m + 1)
  have hc : (2 * m + 1).choose 2 = 2 * m ^ 2 + m := by
    have : (2 * m + 1) * (2 * m) = 2 * (2 * m ^ 2 + m) := by ring
    omega
  rw [hkn_eq, hc, hsq, Nat.mul_div_right _ (by decide : 0 < 2),
    Nat.mul_div_right _ (by decide : 0 < 2)]
  omega

/-- Faudree–Sheehan restricted size Ramsey formula in the large-star regime `n ≤ k`
(`2 ≤ k`, `2 ≤ n`). -/
theorem restrictedSizeRamseyNumber₂_starGraph_top_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hnk : n ≤ k) :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      (k * (n - 1) + 1).choose 2 - k.choose 2 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top hk hn]
  simp only [hnk, true_or, ↓reduceIte]

end RestrictedSizeRamsey

/-! ### 3. Erdős–Faudree–Rousseau–Schelp Size Ramsey Lower Bound -/

section SizeRamseyLowerBound

/-- Quadratic lower bound for the unrestricted star–clique size Ramsey number:
`k ^ 2 * (n - 1).choose 2 ≤ r̂(K_{1,k}, K_n)` for all `1 ≤ k` and `1 ≤ n`. -/
theorem mul_choose_two_le_sizeRamseyNumber₂_starGraph_top {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    k ^ 2 * (n - 1).choose 2 ≤
      sizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) :=
  le_sizeRamseyNumber₂_of_forall_card_edgeFinset fun _ _ _ hF ↦
    mul_choose_two_le_card_edgeFinset_of_isEdgeRamsey₂_starGraph_top hk hn hF

/-- **Erdős–Faudree–Rousseau–Schelp star–clique size Ramsey lower bound.** For every `0 < ε < 1`,
`3 ≤ n`, and `2 ≤ k`, the unrestricted size Ramsey number satisfies
`max (k^2 / 2) ((1 - ε) * ⌊(n - 2)^2 / 4⌋ * k^2 / 2) ≤ r̂(K_{1,k}, K_n)`. -/
theorem erdos_faudree_rousseau_schelp_starGraph_top_lower_bound {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    max ((k : ℝ) ^ 2 / 2) ((1 - ε) * (⌊((n - 2 : ℝ) ^ 2) / 4⌋ : ℝ) * (k : ℝ) ^ 2 / 2) ≤
      (sizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) : ℝ) := by
  have hbase : ((k ^ 2 * (n - 1).choose 2 : ℕ) : ℝ) ≤
      (sizeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) : ℝ) :=
    Nat.cast_le.mpr (mul_choose_two_le_sizeRamseyNumber₂_starGraph_top (by omega) (by omega))
  push_cast at hbase
  have hchoose_nat : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    simpa only [show n - 1 - 1 = n - 2 by omega] using two_mul_choose_two (n - 1)
  have hchoose : (((n - 1).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
    have hcast : (2 : ℝ) * (((n - 1).choose 2 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    push_cast at hcast
    linarith
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine le_trans (max_le ?_ ?_) hbase
  · have h1 : (1 : ℝ) ≤ (((n - 1).choose 2 : ℕ) : ℝ) := by rw [hchoose]; nlinarith
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    nlinarith
  · have hfloor : (⌊((n - 2 : ℝ) ^ 2) / 4⌋ : ℝ) ≤ ((n - 2 : ℝ) ^ 2) / 4 := Int.floor_le _
    have hstep₁ : (1 - ε) * (⌊((n - 2 : ℝ) ^ 2) / 4⌋ : ℝ) ≤
        (1 - ε) * (((n - 2 : ℝ) ^ 2) / 4) :=
      mul_le_mul_of_nonneg_left hfloor (by linarith)
    have hstep₂ : (1 - ε) * (((n - 2 : ℝ) ^ 2) / 4) ≤ ((n - 2 : ℝ) ^ 2) / 4 :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have hstep₃ : (((n - 2 : ℝ) ^ 2) / 4) / 2 ≤ (((n - 1).choose 2 : ℕ) : ℝ) := by
      rw [hchoose]; nlinarith
    have hcomb : (1 - ε) * (⌊((n - 2 : ℝ) ^ 2) / 4⌋ : ℝ) / 2 ≤
        (((n - 1).choose 2 : ℕ) : ℝ) := by linarith
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcomb hk2
    linarith

end SizeRamseyLowerBound

/-! ### 4. Concrete Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete restricted size Ramsey evaluation: `r*(K_{1,2}, K_2) = 2`. -/
theorem restrictedSizeRamseyNumber₂_starGraph_two_two :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top_of_le (by decide) (by decide) (by decide)]
  decide

/-- Concrete restricted size Ramsey evaluation in the even-`k`, `k < n` regime:
`r*(K_{1,2}, K_3) = 8`. -/
theorem restrictedSizeRamseyNumber₂_starGraph_two_three :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 8 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top_of_even_of_lt_eq (by decide) ⟨1, rfl⟩ (by decide)]
  decide

/-- Concrete restricted size Ramsey evaluation in the odd-`k` regime: `r*(K_{1,3}, K_3) = 18`. -/
theorem restrictedSizeRamseyNumber₂_starGraph_three_three :
    restrictedSizeRamseyNumber₂ (starGraph (0 : Fin 4)) (⊤ : SimpleGraph (Fin 3)) = 18 := by
  rw [restrictedSizeRamseyNumber₂_starGraph_top_of_odd (by decide) ⟨1, rfl⟩ (by decide)]
  decide

/-- Active `[Nontrivial]` witness for `SimpleGraph.finMatching` on `Fin 5`: exhibiting an adjacent
pair, a non-adjacent pair, the isolated vertex `4`, exact edge count `2`, and the `(K_{1,2}, K_3)`
Ramsey property of its complement. -/
theorem exists_nontrivial_finMatching_witness :
    Nontrivial (Fin 5) ∧
      (finMatching 2).Adj 0 1 ∧
      ¬ (finMatching 2).Adj 0 2 ∧
      (finMatching 2).degree 4 = 0 ∧
      #(finMatching 2).edgeFinset = 2 ∧
      (finMatching 2)ᶜ.IsEdgeRamsey₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
  ⟨inferInstance, by decide, by decide, by decide, card_edgeFinset_finMatching 2,
    isEdgeRamsey₂_compl_finMatching_starGraph_top (k := 2) (n := 3) (by decide) ⟨1, rfl⟩⟩

end Witnesses

end SimpleGraph
