module

public import PaperLib.Combinatorics.ExtremalGraphTheory.NonPartiteExtremal.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Algebra.Order.Chebyshev

/-!
# O–Wu Cleaning Lemma and Non-$r$-Partite Extremal Witnesses

This module proves the O–Wu $r$-partite cleaning decomposition for $F$-free graphs near the
Turán spectral or edge threshold, together with concrete non-vacuity and sharpness witnesses for
the definitions in `PaperLib.Combinatorics.ExtremalGraphTheory.NonPartiteExtremal.Basic`:

1. **O–Wu cleaning lemma**: `PaperLib.SimpleGraph.exists_cleaning_partition_of_isEdgeCritical`
   (and its companion
   `PaperLib.SimpleGraph.nonempty_of_forall_isIndepSet_sdiff_of_not_colorable`) decomposes an
   $F$-free graph `G` with `G.adjSpectralRadius ≥ (1 - 1 / r - δ) * |V|` or
   `G.edgeFinset.card ≥ (turanGraph |V| r).edgeFinset.card - |V|` along a max-cut $r$-partition
   `P : V → Fin r` and low-degree exceptional set `L` such that every cleaned part `part i \ L` is
   independent, `|L| ≤ η * |V|`, every `|part i|` is within `η * |V|` of `|V| / r`, non-neighbors
   across distinct cleaned parts are at most `21 * η * |V|`, and every small subset outside
   `part i ∪ L` has more than `Nat.card W` common neighbors in `part i \ L`.
2. **Concrete `[Nontrivial]` witnesses and sharp values**:
   `PaperLib.SimpleGraph.nonPartiteExtremalNumber_top_fin_three_two_three`,
   `PaperLib.SimpleGraph.isEdgeCritical_join_unit_top_fin_three`, and
   `PaperLib.SimpleGraph.not_hasListColoring_top_fin_three_const_two` (alongside unnamed `example`
   witnesses for `cycleGraph 5` and list-coloring monotonicity on `K₃`).

## Main declarations

- `PaperLib.SimpleGraph.exists_cleaning_partition_of_isEdgeCritical`: the O–Wu cleaning lemma for
  an edge-critical forbidden graph `F` of chromatic number `r + 1`.
- `PaperLib.SimpleGraph.nonempty_of_forall_isIndepSet_sdiff_of_not_colorable`: non-emptiness of
  `L` for non-$r$-colorable graphs with independent cleaned parts.
- `PaperLib.SimpleGraph.nonPartiteExtremalNumber_top_fin_three_two_three`,
  `PaperLib.SimpleGraph.isEdgeCritical_join_unit_top_fin_three`,
  `PaperLib.SimpleGraph.not_hasListColoring_top_fin_three_const_two`.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* V. Nikiforov, *Stability for large forbidden subgraphs*, J. Graph Theory **62** (2009),
  362–368, `doi:10.1002/jgt.20399`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
* R. Diestel, *Graph Theory*, Springer, Berlin, 2017, `doi:10.1007/978-3-662-53622-3`.
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

section Cleaning

private lemma cleaning_cross_identities {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (P : V → Fin r) :
    let part : Fin r → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ P v = i)
    let missDeg : V → ℕ := fun v ↦ (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ ¬ G.Adj v w)).card
    (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (((part i) ×ˢ (part j)).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card) ≤ ∑ v : V, missDeg v ∧
      (∑ v : V, missDeg v) + 2 * partitionCutCount G P + ∑ i : Fin r, (part i).card ^ 2 =
        Fintype.card V ^ 2 := by
  classical
  intro part missDeg
  have hmissNat_le : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      (((part i) ×ˢ (part j)).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card) ≤ ∑ v : V, missDeg v := by
    have hsum_i (i : Fin r) : ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (((part i) ×ˢ (part j)).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card ≤
        ∑ u ∈ part i, missDeg u := by
      calc ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
              (((part i) ×ˢ (part j)).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card
          ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
              (((part i) ×ˢ (part j)).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card :=
            Finset.sum_le_sum_of_subset fun j hj ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.ne'⟩
        _ = ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
              ∑ u ∈ part i, ((part j).filter (fun w ↦ ¬ G.Adj u w)).card :=
            Finset.sum_congr rfl fun j _ ↦ by simp_rw [Finset.card_filter, Finset.sum_product]
        _ = ∑ u ∈ part i, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
              ((part j).filter (fun w ↦ ¬ G.Adj u w)).card := Finset.sum_comm
        _ = ∑ u ∈ part i, missDeg u := Finset.sum_congr rfl fun u hu ↦ by
            have hPu : P u = i := (Finset.mem_filter.mp hu).2
            rw [← Finset.card_biUnion fun j₁ _ j₂ _ h ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
              h ((Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2.symm.trans
                (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2)]
            congr 1; ext w
            simp only [part, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, hj, hPw, hna⟩ ↦ ⟨hPw ▸ hPu ▸ hj, hna⟩,
              fun ⟨hPne, hna⟩ ↦ ⟨P w, hPu ▸ hPne, rfl, hna⟩⟩
    exact (Finset.sum_le_sum fun i _ ↦ hsum_i i).trans
      (by simpa [part] using (Finset.sum_fiberwise (Finset.univ : Finset V) P missDeg).le)
  have hrow (u : V) : missDeg u + (∑ v : V, if G.Adj u v ∧ P u ≠ P v then 1 else 0) +
      (part (P u)).card = Fintype.card V := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun w ↦ P w ≠ P u)) (p := G.Adj u)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun w ↦ P w = P u)
    simp only [Finset.filter_filter, Finset.card_univ] at h1 h2
    have hB : (Finset.univ.filter (fun w ↦ P w ≠ P u ∧ G.Adj u w)).card =
        ∑ v : V, if G.Adj u v ∧ P u ≠ P v then 1 else 0 := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun v _ ↦ by simp only [ne_comm, and_comm]
    have h1' : (Finset.univ.filter (fun w ↦ P w ≠ P u ∧ G.Adj u w)).card +
        (Finset.univ.filter (fun w ↦ P w ≠ P u ∧ ¬ G.Adj u w)).card =
        (Finset.univ.filter (fun w ↦ ¬ P w = P u)).card := h1
    have hmiss : missDeg u = (Finset.univ.filter (fun w ↦ P w ≠ P u ∧ ¬ G.Adj u w)).card := rfl
    have hpart : (part (P u)).card = (Finset.univ.filter (fun w ↦ P w = P u)).card := rfl
    rw [hmiss, hpart, ← hB]; omega
  have hsum_rows := Finset.sum_congr rfl fun u (_ : u ∈ (Finset.univ : Finset V)) ↦ hrow u
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sq]
    at hsum_rows
  have hcut := two_mul_partitionCutCount_eq G P
  have hpart_sq : ∑ u : V, (part (P u)).card = ∑ i : Fin r, (part i).card ^ 2 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset V) P (fun u ↦ (part (P u)).card)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, smul_eq_mul, sq]
  exact ⟨hmissNat_le, by linarith⟩

private lemma cleaning_part_and_L_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (P : V → Fin r)
    (part : Fin r → Finset V) (hpart_eq : ∀ i, part i = Finset.univ.filter (fun v ↦ P v = i))
    (hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hpart_union : ∀ v : V, ∃ i : Fin r, v ∈ part i) {missDeg : V → ℕ}
    (hmissDeg_eq : ∀ v, missDeg v = (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ ¬ G.Adj v w)).card)
    (hid : (∑ v : V, missDeg v) + 2 * partitionCutCount G P + ∑ i : Fin r, (part i).card ^ 2 =
      Fintype.card V ^ 2)
    {ε₁ η : ℝ} (hε₁ : 0 ≤ ε₁) (hη : 0 < η) (h4ε : 4 * ε₁ ≤ η ^ 2) (hn_pos : 0 < Fintype.card V)
    (hcut_lb : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 - 4 * ε₁ * (Fintype.card V : ℝ) ^ 2 ≤
      2 * (partitionCutCount G P : ℝ)) :
    (∑ v : V, (missDeg v : ℝ)) ≤ 4 * ε₁ * (Fintype.card V : ℝ) ^ 2 ∧
    (∀ i : Fin r, |((part i).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤
      η * (Fintype.card V : ℝ)) ∧
    (((Finset.univ.filter (fun v ↦ (G.degree v : ℝ) ≤
        (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ))).card : ℝ) ≤
      η * (Fintype.card V : ℝ)) := by
  classical
  set n := Fintype.card V
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hpart_sum : ∑ i : Fin r, ((part i).card : ℝ) = (n : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpart_disj hij)]
      congr 1; ext v; simpa using hpart_union v : ∑ i : Fin r, (part i).card = n)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
    (f := fun i ↦ ((part i).card : ℝ))
  rw [Finset.card_univ, Fintype.card_fin, hpart_sum] at hcs
  have hsq_ge : (n : ℝ) ^ 2 / (r : ℝ) ≤ ∑ i : Fin r, ((part i).card : ℝ) ^ 2 := by
    rw [div_le_iff₀ hr_pos, mul_comm]; exact hcs
  have hid_r : (∑ v : V, (missDeg v : ℝ)) + 2 * (partitionCutCount G P : ℝ) +
      ∑ i : Fin r, ((part i).card : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    have hnat : ((∑ v : V, missDeg v : ℕ) : ℝ) = ∑ v : V, (missDeg v : ℝ) := by push_cast; rfl
    rw [← hnat]; exact_mod_cast hid
  have h1_sub : (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) := by
    have : (1 : ℝ) / (r : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / (r : ℝ) := by ring
    linarith
  have hmiss_le : ∑ v : V, (missDeg v : ℝ) ≤ 4 * ε₁ * (n : ℝ) ^ 2 := by linarith
  have hsq_ub : ∑ i : Fin r, ((part i).card : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) ≤
      4 * ε₁ * (n : ℝ) ^ 2 := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset V))
      fun v _ ↦ (Nat.cast_nonneg (missDeg v) : (0 : ℝ) ≤ missDeg v)]
  have hvar_eq : ∑ i : Fin r, (((part i).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
      ∑ i : Fin r, ((part i).card : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) := by
    have hexp (i : Fin r) : (((part i).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
        ((part i).card : ℝ) ^ 2 - 2 * ((n : ℝ) / (r : ℝ)) * ((part i).card : ℝ) +
          ((n : ℝ) / (r : ℝ)) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpart_sum]
    have hd : (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ 2 = (n : ℝ) ^ 2 / (r : ℝ) := by
      field_simp [hr_pos.ne']
    have hd2 : 2 * ((n : ℝ) / (r : ℝ)) * (n : ℝ) = 2 * ((n : ℝ) ^ 2 / (r : ℝ)) := by ring
    linarith
  have h2sqrt : 2 * Real.sqrt ε₁ ≤ η := by
    have h2 := Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hε₁]; linarith :
      (2 * Real.sqrt ε₁) ^ 2 ≤ η ^ 2)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hη.le] at h2
  have hpart_bal (i : Fin r) : |((part i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ η * (n : ℝ) := by
    have hle_sum := Finset.single_le_sum (s := (Finset.univ : Finset (Fin r)))
      (f := fun k : Fin r ↦ (((part k).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h4eq : 4 * ε₁ * (n : ℝ) ^ 2 = (2 * Real.sqrt ε₁ * (n : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε₁]; ring
    have hsqrt := Real.sqrt_le_sqrt (by linarith : (((part i).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤
      (2 * Real.sqrt ε₁ * (n : ℝ)) ^ 2)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsqrt
    exact hsqrt.trans (mul_le_mul_of_nonneg_right h2sqrt hn_r.le)
  let L := Finset.univ.filter (fun v ↦ (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ))
  have hv_miss (v : V) (hv : v ∈ L) : 11 * η * (n : ℝ) ≤ (missDeg v : ℝ) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun w ↦ P w ≠ P v)) (p := G.Adj v)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun w ↦ P w = P v)
    simp only [Finset.filter_filter, Finset.card_univ] at h1 h2
    have hout_le : (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ G.Adj v w)).card ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2.2
    have h1' : (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ G.Adj v w)).card +
        (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ ¬ G.Adj v w)).card =
        (Finset.univ.filter (fun w ↦ ¬ P w = P v)).card := h1
    have hmiss_eq : missDeg v =
        (Finset.univ.filter (fun w ↦ P w ≠ P v ∧ ¬ G.Adj v w)).card := hmissDeg_eq v
    have hpart_eqv : (part (P v)).card = (Finset.univ.filter (fun w ↦ P w = P v)).card := by
      rw [hpart_eq (P v)]
    have hnat : n ≤ G.degree v + missDeg v + (part (P v)).card := by
      rw [hmiss_eq, hpart_eqv]; omega
    have hr_le : (n : ℝ) ≤ (G.degree v : ℝ) + (missDeg v : ℝ) + ((part (P v)).card : ℝ) := by
      exact_mod_cast hnat
    have hdeg_L := (Finset.mem_filter.mp hv).2
    have hpub : ((part (P v)).card : ℝ) ≤ (n : ℝ) / (r : ℝ) + η * (n : ℝ) := by
      linarith [(abs_le.mp (hpart_bal (P v))).2]
    linarith [show (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) / (r : ℝ) - 12 * η * (n : ℝ) by ring]
  have hsum_L : (L.card : ℝ) * (11 * η * (n : ℝ)) ≤ ∑ v ∈ L, (missDeg v : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hv_miss
  have hsum_all : ∑ v ∈ L, (missDeg v : ℝ) ≤ ∑ v : V, (missDeg v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
      fun _ _ _ ↦ Nat.cast_nonneg _
  have h4ε' : 4 * ε₁ * (n : ℝ) ^ 2 ≤ η ^ 2 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right h4ε (sq_nonneg _)
  have hmul : (11 * (L.card : ℝ)) * (η * (n : ℝ)) ≤ (η * (n : ℝ)) * (η * (n : ℝ)) := by
    linarith [show (11 * (L.card : ℝ)) * (η * (n : ℝ)) = (L.card : ℝ) * (11 * η * (n : ℝ)) by ring,
      show (η * (n : ℝ)) * (η * (n : ℝ)) = η ^ 2 * (n : ℝ) ^ 2 by ring]
  have h11 := le_of_mul_le_mul_right hmul (mul_pos hη hn_r)
  exact ⟨hmiss_le, hpart_bal, by
    simpa [L, n] using (by linarith [Nat.cast_nonneg (α := ℝ) L.card] :
      (L.card : ℝ) ≤ η * (n : ℝ))⟩

private lemma cleaning_indep_of_free {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 2 ≤ r) {u₀ v₀ : W} (huv₀ : F.Adj u₀ v₀)
    (hdel_col : (F.deleteEdges {s(u₀, v₀)}).Colorable r) (hfree : F.Free G) {ε₀ : ℝ}
    (hdense : ∀ (B : Fin r → Finset V), (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i, (1 / (12 * (r : ℝ))) * (Fintype.card V : ℝ) ≤ ((B i).card : ℝ)) →
      ((∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ε₀ * (Fintype.card V : ℝ) ^ 2) →
      ∃ A : Fin r → Finset V, (∀ i, A i ⊆ B i) ∧ (∀ i, (A i).card = Fintype.card W) ∧
        (Pairwise fun i j ↦ G.IsCompleteBetween (A i) (A j)))
    (P : V → Fin r) (part : Fin r → Finset V)
    (hpart_eq : ∀ i, part i = Finset.univ.filter (fun v ↦ P v = i))
    (hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hmax : ∀ P' : V → Fin r, partitionCutCount G P' ≤ partitionCutCount G P)
    (hpart_lb : ∀ i : Fin r, (11 / (12 * (r : ℝ))) * (Fintype.card V : ℝ) ≤ ((part i).card : ℝ))
    (hmiss_sub : ∀ (B : Fin r → Finset V), (∀ i, B i ⊆ part i) →
      ((∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ε₀ * (Fintype.card V : ℝ) ^ 2))
    (h24r : 24 * r ≤ Fintype.card V) {η : ℝ} (hη_deg : 12 * η ≤ 1 / (12 * (r : ℝ)))
    (L : Finset V) (hL_eq : L = Finset.univ.filter
      (fun v ↦ (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ)))
    (i : Fin r) : G.IsIndepSet ((part i \ L : Finset V) : Set V) := by
  classical
  set n := Fintype.card V; let c₀ : ℝ := 1 / (12 * (r : ℝ))
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hstepA (w : V) : (((part (P w)).filter (G.Adj w)).card : ℝ) < c₀ * (n : ℝ) := by
    by_contra hge; push Not at hge
    let B (j : Fin r) : Finset V := (part j).filter (G.Adj w)
    have hB_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := fun j₁ j₂ hj ↦
      (hpart_disj hj).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    obtain ⟨A, hA_sub, hA_card, hA_comp⟩ := hdense B hB_disj (fun j ↦ by
      have hcut := card_filter_adj_le_of_forall_partitionCutCount_le G P hmax w j
      rw [← hpart_eq (P w), ← hpart_eq j] at hcut; exact hge.trans (Nat.cast_le.mpr hcut))
      (hmiss_sub B fun _ ↦ Finset.filter_subset _ _)
    exact hfree (isContained_of_colorable_deleteEdges_apex hdel_col A
      (fun j₁ j₂ hj ↦ (hB_disj hj).mono (hA_sub j₁) (hA_sub j₂)) (fun j ↦ (hA_card j).ge)
      hA_comp (fun j hwA ↦ G.loopless.irrefl w (Finset.mem_filter.mp (hA_sub j hwA)).2)
      (fun j z hzA ↦ (Finset.mem_filter.mp (hA_sub j hzA)).2))
  intro u hu v hv _ huv
  rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
  have hPu : P u = i := by
    have h := hu.1; rw [hpart_eq i] at h; exact (Finset.mem_filter.mp h).2
  have hPv : P v = i := by
    have h := hv.1; rw [hpart_eq i] at h; exact (Finset.mem_filter.mp h).2
  have hdeg_other (w : V) (hwL : w ∉ L) (hPw : P w = i) (j : Fin r) (hji : j ≠ i) :
      (2 / 3 : ℝ) * ((part j).card : ℝ) < (((part j).filter (G.Adj w)).card : ℝ) := by
    have hdeg_gt : (1 - 1 / (r : ℝ) - c₀) * (n : ℝ) < (G.degree w : ℝ) := by
      have h1 : (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ) < (G.degree w : ℝ) := by
        by_contra hle; push Not at hle
        exact hwL (hL_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
      exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans_lt h1
    have hneigh_sub : G.neighborFinset w ⊆ ((part j).filter (G.Adj w)) ∪
        ((part i).filter (G.Adj w)) ∪ (Finset.univ \ (part i ∪ part j)) := fun z hz ↦ by
      rw [mem_neighborFinset] at hz
      by_cases hzj : z ∈ part j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzj, hz⟩))
      · by_cases hzi : z ∈ part i
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzi, hz⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h ↦
            (Finset.mem_union.mp h).elim hzi hzj⟩)
    have hdisj_ij : Disjoint (part i) (part j) := hpart_disj hji.symm
    have hnat_le : G.degree w + (part i).card + (part j).card ≤
        ((part j).filter (G.Adj w)).card + ((part i).filter (G.Adj w)).card + n := by
      have h1 := (Finset.card_le_card hneigh_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      rw [G.card_neighborFinset_eq_degree] at h1
      have h3 : (part i).card + (part j).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj_ij]
        exact (Finset.card_le_univ _).trans_eq (by simp [n])
      have h2 : (Finset.univ \ (part i ∪ part j)).card + (part i).card + (part j).card = n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj_ij]; omega
      omega
    have hr_le : (G.degree w : ℝ) + ((part i).card : ℝ) + ((part j).card : ℝ) ≤
        (((part j).filter (G.Adj w)).card : ℝ) + (((part i).filter (G.Adj w)).card : ℝ) +
        (n : ℝ) := by exact_mod_cast hnat_le
    have hwi_lt := hPw ▸ hstepA w; have hi_lb := hpart_lb i; have hj_lb := hpart_lb j
    have h1 : (1 - 1 / (r : ℝ) - c₀) * (n : ℝ) = (n : ℝ) - 12 * (c₀ * (n : ℝ)) - c₀ * (n : ℝ) := by
      dsimp only [c₀]; field_simp [hr_ne]
    have h2 : (11 / (12 * (r : ℝ))) * (n : ℝ) = 11 * (c₀ * (n : ℝ)) := by dsimp only [c₀]; ring
    linarith
  let B (k : Fin r) : Finset V :=
    if k = i then (part i) \ {u, v} else ((part k).filter (G.Adj u)).filter (G.Adj v)
  have hB_sub (k : Fin r) : B k ⊆ part k := by
    dsimp only [B]; by_cases hki : k = i
    · subst hki; simp [Finset.sdiff_subset]
    · simp only [hki, ↓reduceIte]; exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := fun k₁ k₂ hk ↦
    (hpart_disj hk).mono (hB_sub k₁) (hB_sub k₂)
  have hB_card (k : Fin r) : c₀ * (n : ℝ) ≤ ((B k).card : ℝ) := by
    dsimp only [B]; by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      have hsub : ((part i).card : ℝ) ≤ (((part i) \ {u, v}).card : ℝ) + 2 := by
        exact_mod_cast Finset.card_le_card_sdiff_add_card.trans
          (Nat.add_le_add_left Finset.card_le_two _)
      have hi_lb := hpart_lb i; have hn_24r : 24 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24r
      have hgap : 2 ≤ (10 / (12 * (r : ℝ))) * (n : ℝ) := by
        have : (10 / (12 * (r : ℝ))) * (24 * (r : ℝ)) = 20 := by field_simp [hr_ne]; norm_num
        nlinarith [show (0 : ℝ) ≤ 10 / (12 * (r : ℝ)) by positivity]
      have s1 : (11 / (12 * (r : ℝ))) * (n : ℝ) = 11 * (c₀ * (n : ℝ)) := by dsimp only [c₀]; ring
      have s2 : (10 / (12 * (r : ℝ))) * (n : ℝ) = 10 * (c₀ * (n : ℝ)) := by dsimp only [c₀]; ring
      linarith
    · simp only [hki, ↓reduceIte]
      have hu_k := hdeg_other u hu.2 hPu k hki; have hv_k := hdeg_other v hv.2 hPv k hki
      let Su := (part k).filter (G.Adj u); let Sv := (part k).filter (G.Adj v)
      have h_inter : Su ∩ Sv = ((part k).filter (G.Adj u)).filter (G.Adj v) := by
        ext x; simp only [Su, Sv, Finset.mem_inter, Finset.mem_filter]; tauto
      have h_un : (Su ∪ Sv).card ≤ (part k).card := Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h_card_ie : (Su.card : ℝ) + (Sv.card : ℝ) ≤
          ((Su ∩ Sv).card : ℝ) + ((part k).card : ℝ) := by
        exact_mod_cast (by linarith [Finset.card_inter_add_card_union Su Sv] :
          Su.card + Sv.card ≤ (Su ∩ Sv).card + (part k).card)
      rw [← h_inter]; have hk_lb := hpart_lb k
      have s1 : (11 / (12 * (r : ℝ))) * (n : ℝ) = 11 * (c₀ * (n : ℝ)) := by dsimp only [c₀]; ring
      linarith
  obtain ⟨A, hA_sub, hA_card, hA_comp⟩ := hdense B hB_disj hB_card (hmiss_sub B hB_sub)
  let A' (k : Fin r) : Finset V := if k = i then insert u (insert v (A i)) else A k
  have hA'_sub (k : Fin r) : A' k ⊆ part k := by
    dsimp only [A']; by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      exact Finset.insert_subset hu.1 (Finset.insert_subset hv.1 ((hA_sub i).trans (hB_sub i)))
    · simp only [hki, ↓reduceIte]; exact (hA_sub k).trans (hB_sub k)
  have hBi : B i = (part i) \ {u, v} := by simp [B]
  have hA'_card (k : Fin r) : Fintype.card W ≤ (A' k).card := by
    dsimp only [A']; by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      have hu_not : u ∉ A i := fun h ↦
        (Finset.mem_sdiff.mp (hBi ▸ hA_sub i h)).2 (Finset.mem_insert_self u {v})
      have hv_not : v ∉ A i := fun h ↦ (Finset.mem_sdiff.mp (hBi ▸ hA_sub i h)).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rw [Finset.card_insert_of_notMem (by simp [huv.ne, hu_not]),
        Finset.card_insert_of_notMem hv_not, hA_card i]; omega
    · simp only [hki, ↓reduceIte]; exact (hA_card k).ge
  have hins (k : Fin r) (hk : k ≠ i) {w₁ w₂ : V} (hw₁ : w₁ ∈ insert u (insert v (A i)))
      (hw₂ : w₂ ∈ A k) : G.Adj w₁ w₂ := by
    have hw₂B : w₂ ∈ B k := hA_sub k hw₂; simp only [B, hk, ↓reduceIte, Finset.mem_filter] at hw₂B
    rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
    · exact hw₂B.1.2
    · rcases Finset.mem_insert.mp hw₁' with rfl | hw₁''
      · exact hw₂B.2
      · exact hA_comp hk.symm hw₁'' hw₂
  have hA'_comp (k₁ k₂ : Fin r) (hk : k₁ ≠ k₂) : G.IsCompleteBetween (A' k₁) (A' k₂) := by
    intro w₁ hw₁ w₂ hw₂; dsimp only [A'] at hw₁ hw₂
    by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
    · exact absurd (h1.trans h2.symm) hk
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact hins k₂ h2 hw₁ hw₂
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact (hins k₁ h1 hw₂ hw₁).symm
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact hA_comp hk hw₁ hw₂
  exact hfree (isContained_of_colorable_deleteEdges huv₀ hdel_col A'
    (fun k₁ k₂ hk ↦ (hpart_disj hk).mono (hA'_sub k₁) (hA'_sub k₂)) hA'_card hA'_comp
    (by simp [A'] : u ∈ A' i) (by simp [A'] : v ∈ A' i) huv)

private lemma cleaning_nonNbr_and_commonNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (P : V → Fin r)
    (part : Fin r → Finset V) (hpart_eq : ∀ i, part i = Finset.univ.filter (fun v ↦ P v = i))
    (hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hpart_union : ∀ v : V, ∃ i : Fin r, v ∈ part i)
    (L : Finset V) {η : ℝ} (hL_card : (L.card : ℝ) ≤ η * (Fintype.card V : ℝ))
    (hpart_bal : ∀ i : Fin r,
      |((part i).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤ η * (Fintype.card V : ℝ))
    (hindep : ∀ i : Fin r, G.IsIndepSet ((part i \ L : Finset V) : Set V))
    (hL_deg : ∀ v ∉ L, (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ) < (G.degree v : ℝ))
    {f : ℕ} (hη_f : (2 + 21 * (f : ℝ)) * η ≤ 1 / (2 * (r : ℝ)))
    (hn_f : 2 * r * (f + 1) ≤ Fintype.card V) (hr_pos : 0 < r) :
    (∀ i j : Fin r, i ≠ j → ∀ v ∈ part i \ L,
      (((part j \ L).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) ≤ 21 * η * (Fintype.card V : ℝ)) ∧
    (∀ i : Fin r, ∀ X : Finset V, (∀ x ∈ X, P x ≠ i ∧ x ∉ L) → X.card ≤ f →
      f < ((part i \ L).filter (fun y ↦ ∀ x ∈ X, G.Adj x y)).card) := by
  classical
  set n := Fintype.card V
  have hnonNbr : ∀ i j : Fin r, i ≠ j → ∀ v ∈ part i \ L,
      (((part j \ L).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) ≤ 21 * η * (n : ℝ) := by
    intro i j hij v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvL⟩
    have hpart_disj_all : G.neighborFinset v ⊆
        (part i ∩ L) ∪ ((Finset.univ \ part i) \ ((part j).filter (fun w ↦ ¬ G.Adj v w))) := by
      intro w hw; rw [mem_neighborFinset] at hw
      by_cases hwi : w ∈ part i
      · by_cases hwL : w ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwi, hwL⟩)
        · exact absurd hw (hindep i (Finset.mem_sdiff.mpr ⟨hvi, hvL⟩)
            (Finset.mem_sdiff.mpr ⟨hwi, hwL⟩) (G.ne_of_adj hw))
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwi⟩, fun hm ↦ (Finset.mem_filter.mp hm).2 hw⟩)
    have hnon_sub : (part j).filter (fun w ↦ ¬ G.Adj v w) ⊆ Finset.univ \ part i := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwi ↦
        Finset.disjoint_left.mp (hpart_disj hij) hwi (Finset.mem_filter.mp hw).1⟩
    have hnat_le : G.degree v + ((part j).filter (fun w ↦ ¬ G.Adj v w)).card + (part i).card ≤
        L.card + n := by
      have h1 := (Finset.card_le_card hpart_disj_all).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree] at h1
      have h2 : (part i ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
      have h4 := Finset.card_le_card hnon_sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h4
      have h5 : (part i).card ≤ n := (Finset.card_le_univ (part i)).trans_eq (by simp [n])
      have h3 : ((Finset.univ \ part i) \ ((part j).filter (fun w ↦ ¬ G.Adj v w))).card +
          ((part j).filter (fun w ↦ ¬ G.Adj v w)).card + (part i).card = n := by
        rw [Finset.card_sdiff_of_subset hnon_sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      omega
    have hdeg_r : (G.degree v : ℝ) + (((part j).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) +
        ((part i).card : ℝ) ≤ (L.card : ℝ) + (n : ℝ) := by exact_mod_cast hnat_le
    have hpi_lb : (n : ℝ) / (r : ℝ) - η * (n : ℝ) ≤ ((part i).card : ℝ) :=
      sub_le_iff_le_add.mpr (by linarith [(abs_le.mp (hpart_bal i)).1])
    have hsub_le : (((part j \ L).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) ≤
        (((part j).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hgt := hL_deg v hvL
    linarith [show (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) / (r : ℝ) - 12 * η * (n : ℝ) by ring]
  refine ⟨hnonNbr, fun i X hX hXf ↦ ?_⟩
  let S := part i \ L; let good := S.filter (fun y ↦ ∀ x ∈ X, G.Adj x y)
  have hcompl_sub : S \ good ⊆ X.biUnion (fun x ↦ S.filter (fun y ↦ ¬ G.Adj x y)) := by
    intro y hy; rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy_not⟩
    have hy' : ∃ x ∈ X, ¬ G.Adj x y := by
      by_contra hall; push Not at hall; exact hy_not (Finset.mem_filter.mpr ⟨hyS, hall⟩)
    obtain ⟨x, hxX, hxy⟩ := hy'
    exact Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_filter.mpr ⟨hyS, hxy⟩⟩
  have hbad_le : ((S \ good).card : ℝ) ≤ (X.card : ℝ) * (21 * η * (n : ℝ)) := by
    have h1 : ((S \ good).card : ℝ) ≤ ∑ x ∈ X, ((S.filter (fun y ↦ ¬ G.Adj x y)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcompl_sub).trans Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ x ∈ X, ((S.filter (fun y ↦ ¬ G.Adj x y)).card : ℝ)
        ≤ ∑ _x ∈ X, (21 * η * (n : ℝ)) := Finset.sum_le_sum fun x hxX ↦ by
          obtain ⟨j, hj⟩ := hpart_union x
          have hPx : P x = j := by
            have hj' := hj; rw [hpart_eq j] at hj'; exact (Finset.mem_filter.mp hj').2
          simpa only [S] using hnonNbr j i (fun h ↦ (hX x hxX).1 (hPx.trans h)) x
            (Finset.mem_sdiff.mpr ⟨hj, (hX x hxX).2⟩)
      _ = (X.card : ℝ) * (21 * η * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS_lb : (n : ℝ) / (r : ℝ) - 2 * η * (n : ℝ) ≤ (S.card : ℝ) := by
    have h1r : ((part i).card : ℝ) ≤ (S.card : ℝ) + (L.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have hpi_lb : (n : ℝ) / (r : ℝ) - η * (n : ℝ) ≤ ((part i).card : ℝ) :=
      sub_le_iff_le_add.mpr (by linarith [(abs_le.mp (hpart_bal i)).1])
    linarith
  have hgood_ge : (S.card : ℝ) ≤ ((S \ good).card : ℝ) + (good.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have hX_nn : (0 : ℝ) ≤ 21 * η * (n : ℝ) := by
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) (le_trans (Nat.cast_nonneg _) hL_card)
  have hXbad := mul_le_mul_of_nonneg_right (by exact_mod_cast hXf : (X.card : ℝ) ≤ f) hX_nn
  have hgap : (f : ℝ) < (n : ℝ) / (2 * (r : ℝ)) := by
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hn_r : 2 * (r : ℝ) * ((f : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_f
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hη_mul := mul_le_mul_of_nonneg_right hη_f (Nat.cast_nonneg n)
  have hnr_eq : (n : ℝ) / (r : ℝ) - (1 / (2 * (r : ℝ))) * (n : ℝ) = (n : ℝ) / (2 * (r : ℝ)) := by
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    field_simp [hr_ne]; ring
  exact_mod_cast (by
    linarith [show (n : ℝ) / (r : ℝ) - 2 * η * (n : ℝ) - (f : ℝ) * (21 * η * (n : ℝ)) =
      (n : ℝ) / (r : ℝ) - (2 + 21 * (f : ℝ)) * η * (n : ℝ) by ring] : (f : ℝ) < (good.card : ℝ))

private lemma cleaning_max_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    {ε₁ δ_ES ε_gap δ : ℝ} (hε₁ : 0 < ε₁) (hε_gap : 0 < ε_gap)
    (hgap_ES : ε_gap ≤ δ_ES) (hgap_ε₁ : ε_gap ≤ ε₁ / 2)
    (hn_2 : 2 ≤ Fintype.card V) (hN_ceil : ⌈1 / ε₁⌉₊ + 1 ≤ Fintype.card V)
    (hN_turan : ⌈4 * ((r : ℝ) / 8 + 1) / ε_gap⌉₊ ≤ Fintype.card V)
    (hcond : (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius ∨
      (turanGraph (Fintype.card V) r).edgeFinset.card - Fintype.card V ≤ G.edgeFinset.card)
    (hspec : (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius →
      (1 - 1 / (r : ℝ) - ε_gap) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (hstab : (1 - 1 / (r : ℝ) - δ_ES) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), G' ≤ G ∧ G'.Colorable r ∧
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε₁ * (Fintype.card V : ℝ) ^ 2) :
    ∃ P : V → Fin r,
      (∀ P' : V → Fin r, partitionCutCount G P' ≤ partitionCutCount G P) ∧
      (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 - 4 * ε₁ * (Fintype.card V : ℝ) ^ 2 ≤
        2 * (partitionCutCount G P : ℝ) := by
  classical
  set n := Fintype.card V; have hn_pos : 0 < n := by omega
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hedges_ge_gap : (1 - 1 / (r : ℝ) - ε_gap) * ((n.choose 2 : ℕ) : ℝ) ≤
      (G.edgeFinset.card : ℝ) := by
    rcases hcond with hρ | hE
    · exact hspec hρ
    · have hT := sub_le_card_edgeFinset_turanGraph_real n r (by omega)
      have hEn : ((turanGraph n r).edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) + (n : ℝ) := by
        exact_mod_cast Nat.sub_le_iff_le_add.mp hE
      have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2
        rw [Nat.cast_choose_two]; nlinarith
      have hε_bound : (r : ℝ) / 8 + (n : ℝ) ≤ ε_gap * ((n.choose 2 : ℕ) : ℝ) := by
        have hceil := (Nat.le_ceil _).trans (by exact_mod_cast hN_turan :
          (⌈4 * ((r : ℝ) / 8 + 1) / ε_gap⌉₊ : ℝ) ≤ n)
        have hmul1 : 4 * ((r : ℝ) / 8 + 1) ≤ ε_gap * (n : ℝ) := by
          rw [mul_comm ε_gap]; exact (div_le_iff₀ hε_gap).mp hceil
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith [mul_le_mul_of_nonneg_left hchoose_ge hε_gap.le,
          show (0 : ℝ) ≤ (r : ℝ) / 8 by positivity]
      have h1r_nn : (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        rw [sub_nonneg, div_le_one (by positivity)]; exact hr1
      have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        rw [Nat.cast_choose_two]; nlinarith
      nlinarith
  have hedges_ge_ES := (mul_le_mul_of_nonneg_right (by linarith :
    1 - 1 / (r : ℝ) - δ_ES ≤ 1 - 1 / (r : ℝ) - ε_gap) (Nat.cast_nonneg _)).trans hedges_ge_gap
  obtain ⟨G', _, hG'_le, ⟨C'⟩, hG'_del⟩ := hstab hedges_ge_ES
  obtain ⟨P, -, hP_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Fin r))
    (partitionCutCount G) ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ P' : V → Fin r, partitionCutCount G P' ≤ partitionCutCount G P :=
    fun P' ↦ hP_max P' (Finset.mem_univ P')
  have hcut_ge_G' : G'.edgeFinset.card ≤ partitionCutCount G P := by
    have h1 : 2 * G'.edgeFinset.card ≤ 2 * partitionCutCount G P := by
      have hdeg (u : V) : (∑ v : V, if G'.Adj u v then 1 else 0) = G'.degree u := by
        rw [← Finset.card_filter, ← G'.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [mem_neighborFinset]
      rw [← G'.sum_degrees_eq_twice_card_edges]; simp_rw [← hdeg]
      refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_).trans
        (by rw [← two_mul_partitionCutCount_eq G C']; exact Nat.mul_le_mul_left 2 (hmax C'))
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd ⟨hG'_le ha, C'.valid ha⟩ hb
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  have hG'_edges_real : (G'.edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'_le
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]; ring
  have hceil_le : 1 / ε₁ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN_ceil)
  have hn_le_ε₁ : (n : ℝ) ≤ ε₁ * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hceil_le hε₁.le, show ε₁ * (1 / ε₁) = 1 by field_simp]
  have hcut_r : 2 * (G'.edgeFinset.card : ℝ) ≤ 2 * (partitionCutCount G P : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hcut_ge_G'
  have h2choose : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_choose_two]; ring
  have h2choose_le : 2 * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1r_le : (1 - 1 / (r : ℝ)) * (n : ℝ) ≤ (n : ℝ) :=
    mul_le_of_le_one_left hn_r_pos.le (by linarith [show 0 ≤ 1 / (r : ℝ) by positivity])
  have hgap_prod : ε_gap * (2 * ((n.choose 2 : ℕ) : ℝ)) ≤ (ε₁ / 2) * (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hgap_ε₁ (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2choose_le (by positivity))
  have hprod_eq : (1 - 1 / (r : ℝ)) * (2 * ((n.choose 2 : ℕ) : ℝ)) =
      (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 - (1 - 1 / (r : ℝ)) * (n : ℝ) := by
    rw [h2choose]; ring
  refine ⟨P, hmax, ?_⟩
  linarith [show 2 * (ε₁ * (n : ℝ) ^ 2) + (ε₁ / 2) * (n : ℝ) ^ 2 ≤ 4 * ε₁ * (n : ℝ) ^ 2 by
    linarith [hε₁]]

/-- **O–Wu Cleaning Lemma**: for every finite edge-critical graph `F` with
`F.chromaticNumber = r + 1` (`2 ≤ r`), there exists `η₀ > 0` such that for every `0 < η ≤ η₀`,
there exist `δ > 0` and `N₀ : ℕ` with the following property: every `F`-free graph `G` on
`V` (`|V| ≥ N₀`) satisfying either `G.adjSpectralRadius ≥ (1 - 1 / r - δ) * |V|` or
`G.edgeFinset.card ≥ (turanGraph |V| r).edgeFinset.card - |V|` admits a max-cut `r`-partition
`P : V → Fin r` whose exceptional set `L` of vertices of degree at most `(1 - 1 / r - 12 * η) * |V|`
satisfies:
(i) `L.card ≤ η * |V|` and `|#(part i) - |V| / r| ≤ η * |V|`,
(ii) every `part i \ L` is independent in `G`,
(iii) degree separation on `L` versus `Lᶜ`,
(iv) every `v ∈ part i \ L` has at most `21 * η * |V|` non-neighbors in `part j \ L` (`j ≠ i`),
(v) every `X ⊆ ⋃_{j ≠ i} (part j \ L)` of size at most `Nat.card W` has more than `Nat.card W`
common neighbors in `part i \ L`. -/
theorem exists_cleaning_partition_of_isEdgeCritical.{u, w} {W : Type w} [Finite W]
    (F : SimpleGraph W) (hcrit : F.IsEdgeCritical) {r : ℕ} (hr : 2 ≤ r)
    (hχ : F.chromaticNumber = (r + 1 : ℕ)) :
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → F.Free G →
        ((1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius ∨
          (turanGraph (Fintype.card V) r).edgeFinset.card - Fintype.card V ≤
            G.edgeFinset.card) →
        ∃ (P : V → Fin r),
          (∀ P' : V → Fin r, partitionCutCount G P' ≤ partitionCutCount G P) ∧
          let part : Fin r → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ P v = i)
          let L : Finset V := Finset.univ.filter
            (fun v ↦ (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ))
          (L.card : ℝ) ≤ η * (Fintype.card V : ℝ) ∧
          (∀ i : Fin r, |((part i).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤
            η * (Fintype.card V : ℝ)) ∧
          (∀ i : Fin r, G.IsIndepSet ((part i \ L : Finset V) : Set V)) ∧
          ((∀ v ∈ L, (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ)) ∧
            (∀ v ∉ L, (1 - 1 / (r : ℝ) - 12 * η) * (Fintype.card V : ℝ) < (G.degree v : ℝ))) ∧
          (∀ i j : Fin r, i ≠ j → ∀ v ∈ part i \ L,
            (((part j \ L).filter (fun w ↦ ¬ G.Adj v w)).card : ℝ) ≤
              21 * η * (Fintype.card V : ℝ)) ∧
          (∀ i : Fin r, ∀ X : Finset V,
            (∀ x ∈ X, P x ≠ i ∧ x ∉ L) → X.card ≤ Nat.card W →
            Nat.card W < ((part i \ L).filter (fun y ↦ ∀ x ∈ X, G.Adj x y)).card) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨u₀, v₀, huv₀, hdel_col⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
  let f : ℕ := Fintype.card W; have hf_pos : 1 ≤ f := Fintype.card_pos_iff.mpr ⟨u₀⟩
  let c₀ : ℝ := 1 / (12 * (r : ℝ))
  obtain ⟨ε₀, hε₀, N_dense, hdense⟩ :=
    exists_completeBetween_subsets_of_card_ge_of_missing_le.{u} hr hf_pos (by positivity : 0 < c₀)
  let η₀ : ℝ := min (1 / (144 * (r : ℝ))) (1 / (2 * (r : ℝ) * (2 + 21 * (f : ℝ))))
  refine ⟨η₀, by positivity, fun {η} hη hη_le ↦ ?_⟩
  let ε₁ : ℝ := min (ε₀ / 4) (η ^ 2 / 4); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ_ES, hδ_ES, N_ES, hstab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{u, w} F (by omega : 1 ≤ r) hχ hε₁
  let ε_gap : ℝ := min δ_ES (ε₁ / 2); have hε_gap : 0 < ε_gap := lt_min hδ_ES (by positivity)
  obtain ⟨δ, hδ, N_spec, hspec⟩ := spectral_stability_free.{u, w} F hr hχ hε_gap
  let N_turan : ℕ := ⌈4 * ((r : ℝ) / 8 + 1) / ε_gap⌉₊
  let N₀ : ℕ := max (max N_ES N_spec)
    (max N_dense (max (24 * r) (max (⌈1 / ε₁⌉₊ + 1) (max N_turan (2 * r * (f + 1))))))
  refine ⟨δ, hδ, N₀, fun {V} _ _ G _ hn hfree hcond ↦ ?_⟩
  set n := Fintype.card V
  have hN_bounds : 0 < n ∧ N_ES ≤ n ∧ N_spec ≤ n ∧ N_dense ≤ n ∧ 24 * r ≤ n ∧
      ⌈1 / ε₁⌉₊ + 1 ≤ n ∧ N_turan ≤ n ∧ 2 * r * (f + 1) ≤ n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨hn_pos, hN_ES, hN_spec, hN_dense, h24r, hN_ceil, hN_turan, hN_f⟩ := hN_bounds
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  obtain ⟨P, hmax, hcut_lb⟩ := cleaning_max_cut_bound G hr hε₁ hε_gap (min_le_left _ _)
    (min_le_right _ _) (by omega : 2 ≤ n) hN_ceil hN_turan hcond
    (fun h ↦ (hspec G hN_spec hfree h).2) (fun h ↦ hstab G hN_ES hfree h)
  let part : Fin r → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ P v = i)
  have hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hij ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hpart_union : ∀ v : V, ∃ i : Fin r, v ∈ part i := fun v ↦
    ⟨P v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  obtain ⟨hmiss_le_sum, hid⟩ := cleaning_cross_identities G P
  obtain ⟨hsum_le, hpart_bal, hL_card⟩ := cleaning_part_and_L_bounds G hr P part (fun _ ↦ rfl)
    hpart_disj hpart_union (fun _ ↦ rfl) hid hε₁.le hη
    (by linarith [min_le_right (ε₀ / 4) (η ^ 2 / 4)]) hn_pos hcut_lb
  let L : Finset V := Finset.univ.filter
    (fun v ↦ (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ))
  have hη_deg : 12 * η ≤ 1 / (12 * (r : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hη_le.trans (min_le_left _ _))
      (by positivity : (0 : ℝ) ≤ 12)
    have h2 : 12 * (1 / (144 * (r : ℝ))) = 1 / (12 * (r : ℝ)) := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp [hr_ne]; ring
    linarith
  have hpart_lb : ∀ i : Fin r, (11 / (12 * (r : ℝ))) * (n : ℝ) ≤ ((part i).card : ℝ) := fun i ↦ by
    have hlb := sub_le_iff_le_add.mpr (by linarith [(abs_le.mp (hpart_bal i)).1] :
      (n : ℝ) / (r : ℝ) ≤ ((part i).card : ℝ) + η * (n : ℝ))
    have h1 : (11 / (12 * (r : ℝ))) * (n : ℝ) =
        (n : ℝ) / (r : ℝ) - (1 / (12 * (r : ℝ))) * (n : ℝ) := by ring
    nlinarith [hn_r_pos]
  have hmiss_sub : ∀ (B : Fin r → Finset V), (∀ i, B i ⊆ part i) →
      ((∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ε₀ * (n : ℝ) ^ 2) := fun B hB ↦ by
    have h1 : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ∑ v : V, ((Finset.univ.filter (fun w ↦ P w ≠ P v ∧ ¬ G.Adj v w)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.product_subset_product (hB i) (hB j))))
        hmiss_le_sum
    have h2 : 4 * ε₁ ≤ ε₀ := by linarith [min_le_left (ε₀ / 4) (η ^ 2 / 4)]
    exact h1.trans (hsum_le.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
  have hindep : ∀ i : Fin r, G.IsIndepSet ((part i \ L : Finset V) : Set V) := fun i ↦
    cleaning_indep_of_free hr huv₀ hdel_col hfree (hdense G hN_dense) P part (fun _ ↦ rfl)
      hpart_disj hmax hpart_lb hmiss_sub h24r hη_deg L rfl i
  have hL_deg : (∀ v ∈ L, (G.degree v : ℝ) ≤ (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ)) ∧
      (∀ v ∉ L, (1 - 1 / (r : ℝ) - 12 * η) * (n : ℝ) < (G.degree v : ℝ)) := by
    refine ⟨fun v hv ↦ (Finset.mem_filter.mp hv).2, fun v hv ↦ ?_⟩
    by_contra hle; push Not at hle; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
  have hη_f : (2 + 21 * (f : ℝ)) * η ≤ 1 / (2 * (r : ℝ)) := by
    have h1 := hη_le.trans (min_le_right (1 / (144 * (r : ℝ))) _)
    rw [le_div_iff₀ (by positivity)]
    have h3 := (le_div_iff₀ (by positivity)).mp h1; linarith
  obtain ⟨hnonNbr, hcommon⟩ := cleaning_nonNbr_and_commonNbr G P part (fun _ ↦ rfl) hpart_disj
    hpart_union L hL_card hpart_bal hindep hL_deg.2 hη_f hN_f (by omega)
  refine ⟨P, hmax, hL_card, hpart_bal, hindep, hL_deg, hnonNbr, fun i X hX hXW ↦ ?_⟩
  rw [Nat.card_eq_fintype_card] at hXW ⊢; exact hcommon i X hX hXW

/-- If every cleaned part `part i \ L` is independent in `G` and `G` is not `r`-colorable,
then the exceptional set `L` must be nonempty. -/
theorem nonempty_of_forall_isIndepSet_sdiff_of_not_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (P : V → Fin r) (L : Finset V) (hncol : ¬ G.Colorable r)
    (hindep : ∀ i : Fin r, G.IsIndepSet
      (((Finset.univ.filter (fun v ↦ P v = i)) \ L : Finset V) : Set V)) :
    L.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  refine hncol ⟨Coloring.mk P fun {u v} huv heq ↦ ?_⟩
  have hu : u ∈ (Finset.univ.filter (fun w ↦ P w = P u)) \ L := by
    rw [hemp, Finset.sdiff_empty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
  have hv : v ∈ (Finset.univ.filter (fun w ↦ P w = P u)) \ L := by
    rw [hemp, Finset.sdiff_empty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq.symm⟩
  exact hindep (P u) hu hv huv.ne huv

end Cleaning

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma cycleGraph_five_cliqueFree_three : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have hno : ¬ ∃ x y z : Fin 5,
      (cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj y z := by decide
  exact hno ⟨a, b, c, hs.1 (by simp) (by simp) hab, hs.1 (by simp) (by simp) hac,
    hs.1 (by simp) (by simp) hbc⟩

private lemma not_colorable_two_cycleGraph_five : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨C⟩
  have step : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
  exact C.valid (by decide : (cycleGraph 5).Adj 4 0)
    ((step _ _ _ (C.valid (by decide : (cycleGraph 5).Adj 0 1))
      (C.valid (by decide : (cycleGraph 5).Adj 1 2))).trans
     (step _ _ _ (C.valid (by decide : (cycleGraph 5).Adj 2 3))
       (C.valid (by decide : (cycleGraph 5).Adj 3 4)))).symm

/- Non-vacuity witness on `Fin 5`: `cycleGraph 5` is `K₃`-free and non-bipartite with `5` edges,
witnessing `5 ≤ nonPartiteExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 5` and
`2 ≤ nonPartiteSpectralExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 5`. -/
example :
    (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) ∧ ¬ (cycleGraph 5).Colorable 2 ∧
      5 ≤ nonPartiteExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 5 ∧
      2 ≤ nonPartiteSpectralExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 5 := by
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) :=
    (cliqueFree_card_iff_free_top (G := cycleGraph 5) (β := Fin 3)).mp
      (by simpa only [Fintype.card_fin] using cycleGraph_five_cliqueFree_three)
  have hncol : ¬ (cycleGraph 5).Colorable 2 := not_colorable_two_cycleGraph_five
  have hedges : (cycleGraph 5).edgeFinset.card = 5 := by decide
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hρ : (cycleGraph 5).adjSpectralRadius = 2 := by
    rw [IsRegularOfDegree.adjSpectralRadius_eq hreg]; norm_num
  refine ⟨hfree, hncol,
    le_nonPartiteExtremalNumber_of_exists (Fintype.card_fin 5) hfree hncol hedges.ge,
    le_nonPartiteSpectralExtremalNumber_of_exists (Fintype.card_fin 5) hfree hncol hρ.ge⟩

/-- Vanishing witness on `Fin 3`: every `K₃`-free graph on `Fin 3` is `2`-colorable, so
`nonPartiteExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 3 = 0`. -/
theorem nonPartiteExtremalNumber_top_fin_three_two_three :
    nonPartiteExtremalNumber (⊤ : SimpleGraph (Fin 3)) 2 3 = 0 := by
  rw [← Nat.le_zero, nonPartiteExtremalNumber_le_iff]
  intro G _ hfree hncol; exfalso
  have hcf : G.CliqueFree 3 := by
    simpa only [Fintype.card_fin] using
      (cliqueFree_card_iff_free_top (G := G) (β := Fin 3)).mpr hfree
  have hnot_all : ¬ (G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2) := fun ⟨h01, h02, h12⟩ ↦
    hcf {0, 1, 2} ⟨fun x _ y _ hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        simp_all [G.adj_comm 1 0, G.adj_comm 2 0, G.adj_comm 2 1], by decide⟩
  have hpair : ∀ a b u v : Fin 3, a ≠ b → u ≠ v → (u = a ∨ u = b) ∨ (v = a ∨ v = b) := by decide
  have hcol_of_not_adj (a b : Fin 3) (hab : a ≠ b) (hnab : ¬ G.Adj a b) : G.Colorable 2 := by
    refine ⟨Coloring.mk (fun x ↦ if x = a ∨ x = b then 0 else 1) fun {u v} huv heq ↦ ?_⟩
    by_cases hu : u = a ∨ u = b <;> by_cases hv : v = a ∨ v = b
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [huv.ne rfl, hnab huv, hnab huv.symm, huv.ne rfl]
    · simp [hu, hv] at heq
    · simp [hu, hv] at heq
    · rcases hpair a b u v hab huv.ne with h | h <;> contradiction
  by_cases h01 : G.Adj 0 1
  · by_cases h02 : G.Adj 0 2
    · exact hncol (hcol_of_not_adj 1 2 (by decide) fun h12 ↦ hnot_all ⟨h01, h02, h12⟩)
    · exact hncol (hcol_of_not_adj 0 2 (by decide) h02)
  · exact hncol (hcol_of_not_adj 0 1 (by decide) h01)

/-- Concrete cone-criticality witness: `((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph (Fin 3)))`
is edge-critical and `4`-chromatic. -/
theorem isEdgeCritical_join_unit_top_fin_three :
    ((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph (Fin 3))).IsEdgeCritical ∧
      ((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph (Fin 3))).chromaticNumber = 4 := by
  refine ⟨IsEdgeCritical.join_unit isEdgeCritical_top_fin_three, ?_⟩
  rw [chromaticNumber_join_unit, chromaticNumber_top]; norm_num

/- Concrete list-coloring monotonicity witness on `⊤ : SimpleGraph (Fin 3)`: enlarging pairwise
disjoint singleton lists `{0}, {1}, {2}` preserves `HasListColoring`. -/
example :
    (⊤ : SimpleGraph (Fin 3)).HasListColoring (fun i : Fin 3 ↦ ({i.val, 3} : Finset ℕ)) := by
  have hbase : (⊤ : SimpleGraph (Fin 3)).HasListColoring (fun i : Fin 3 ↦ ({i.val} : Finset ℕ)) :=
    ⟨Coloring.mk (fun i ↦ i.val) fun hab h ↦ hab (Fin.ext h), fun _ ↦ Finset.mem_singleton.mpr rfl⟩
  exact HasListColoring.mono (fun i ↦ by simp) hbase

/-- Negative list-coloring witness on `⊤ : SimpleGraph (Fin 3)`: no `2`-element constant list
admits a proper list coloring of `K₃`. -/
theorem not_hasListColoring_top_fin_three_const_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasListColoring (fun _ : Fin 3 ↦ ({0, 1} : Finset ℕ)) := by
  intro h
  have hcol : (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
    simpa only [Finset.card_pair (by decide : (0 : ℕ) ≠ 1)] using
      HasListColoring.colorable_of_subset (S := ({0, 1} : Finset ℕ)) (fun _ ↦ Subset.rfl) h
  have hle := hcol.chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin] at hle
  exact (by decide : ¬ ((3 : ℕ) : ℕ∞) ≤ 2) hle

end Witnesses

end PaperLib.SimpleGraph
