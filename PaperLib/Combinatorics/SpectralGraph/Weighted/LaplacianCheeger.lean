/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.Weighted.Laplacian

/-!
# Weighted Discrete Coarea, Sweep Cuts, and Two-Sided Weighted Cheeger Inequality

This module establishes the discrete coarea / sweep-cut averaging machinery and the two-sided
weighted Cheeger inequality relating the first nontrivial normalized Laplacian eigenvalue
`λ₁(ℒ_G)` to the weighted Cheeger constant `h_G`, proved unconditionally under standard Lean
axioms:

1. **Weighted discrete coarea & sweep-cut threshold existence**: for any nonnegative
   `ϕ : V → ℝ` whose positive support has at most half the total volume, exact threshold-level
   decomposition yields both a concrete sweep cut `S = {u | t ≤ ϕ u} ∈ G.cheegerCuts` satisfying
   `φ_G(S) * ∑ u, d_G(u) ϕ(u) ≤ (1 / 2) ∑ u, ∑ v, w(u, v) |ϕ(u) - ϕ(v)|`
   (`PaperLib.Combinatorics.WeightedGraph.exists_sweepCut_conductance_le`) and the weighted
   coarea inequality
   `h_G * ∑ u, d_G(u) ϕ(u) ≤ (1 / 2) ∑ u, ∑ v, w(u, v) |ϕ(u) - ϕ(v)|`
   (`PaperLib.Combinatorics.WeightedGraph.weighted_coarea_inequality`).
2. **Two-sided weighted Cheeger inequality**:
   - Upper bound (`PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_upper`):
     `λ₁(ℒ_G) ≤ 2 * h_G` unconditionally for `2 ≤ Fintype.card V`.
   - Lower bound (`PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_lower`,
     `PaperLib.Combinatorics.WeightedGraph.Connected.weighted_cheeger_lower`):
     `h_G^2 / 2 ≤ λ₁(ℒ_G)` whenever `2 ≤ Fintype.card V` and `∀ v, 0 < d_G(v)`.
   - Combined two-sided bound
     (`PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_inequality`).
3. **Non-degenerate spectral & Cheeger witnesses**: exact spectrum `(0, 2/3, 4/3, 2)` on
   `weightedCycle4 1 2`
   (`PaperLib.Combinatorics.WeightedGraph.normLapEigenvalue_weightedCycle4_one_two`), witnessing
   exact upper-Cheeger sharpness `λ₁ = 2 h_G`, strict lower bound `h_G^2 / 2 < λ₁`, and
   `2 ∈ spec`
   (`PaperLib.Combinatorics.WeightedGraph.weightedCycle4_one_two_cheeger_sharp`), alongside
   `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` witnessing `2 ∉ spec` for a non-bipartite graph
   (`PaperLib.Combinatorics.WeightedGraph.two_notMem_range_normLapEigenvalue_complete3`).

## Main results

- `PaperLib.Combinatorics.WeightedGraph.exists_sweepCut_conductance_le`,
  `PaperLib.Combinatorics.WeightedGraph.weighted_coarea_inequality`.
- `PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_upper`,
  `PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_lower`,
  `PaperLib.Combinatorics.WeightedGraph.Connected.weighted_cheeger_lower`,
  `PaperLib.Combinatorics.WeightedGraph.weighted_cheeger_inequality`.
- `PaperLib.Combinatorics.WeightedGraph.normLapEigenvalue_weightedCycle4_one_two`,
  `PaperLib.Combinatorics.WeightedGraph.weightedCycle4_one_two_cheeger_sharp`,
  `PaperLib.Combinatorics.WeightedGraph.two_notMem_range_normLapEigenvalue_complete3`.

## References

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, Providence, RI, 1997, Chapter 1 (Lemma 1.7) and Chapter 2
  (Theorem 2.2), doi:10.1090/cbms/092, ISBN 978-0-8218-0315-8.
- J. Cheeger, *A lower bound for the smallest eigenvalue of the Laplacian*, in *Problems in
  Analysis (Papers dedicated to Salomon Bochner, 1969)*, Princeton University Press, Princeton,
  NJ, 1970, pp. 195–199.
- N. Alon and V. D. Milman, *`λ₁`, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B **38** (1985), no. 1, 73–88.
- J. Dodziuk, *Difference equations, isoperimetric inequality and transience of certain random
  walks*, Trans. Amer. Math. Soc. **284** (1984), no. 2, 787–794.

## Tags

spectral graph theory, weighted graph, normalized Laplacian, Cheeger inequality, discrete coarea
-/

public section

open Finset Matrix
open _root_.Combinatorics (WeightedGraph)
open _root_.Combinatorics.WeightedGraph
open scoped InnerProductSpace

namespace PaperLib.Combinatorics.WeightedGraph

variable {V : Type*} [Fintype V]

/-! ### 1. Weighted Discrete Coarea and Sweep-Cut Threshold Existence -/

section WeightedCoarea

private lemma list_strict_getElem_le_iff {L : List ℝ} (hpair : L.Pairwise (· < ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi ≤ L[j]'hj ↔ i ≤ j := by
  refine ⟨fun hle ↦ ?_, fun hij ↦ ?_⟩
  · by_contra hgt
    exact (not_lt_of_ge hle) (hpair.rel_get_of_lt (by omega : j < i))
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpair.rel_get_of_lt hlt).le

private lemma sum_diff_prefix {L : List ℝ} (hpos : 0 < L.length) (hL0 : L[0]'hpos = 0)
    (j : ℕ) (hj : j < L.length) :
    (∑ k : Fin (L.length - 1),
      if k.val < j then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) = L[j]'hj := by
  induction j with
  | zero => simp [hL0]
  | succ m ih =>
    have hm : m < L.length := by omega
    have hsplit : ∀ k : Fin (L.length - 1),
        (if k.val < m + 1 then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
        (if k.val < m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) +
        (if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) := by
      intro k
      rcases lt_trichotomy k.val m with h | h | h
      · have h1 : k.val < m + 1 := by omega
        have h2 : k.val ≠ m := ne_of_lt h
        simp [h, h1, h2]
      · subst h; simp
      · have h1 : ¬ k.val < m + 1 := by omega
        have h2 : ¬ k.val < m := by omega
        have h3 : k.val ≠ m := ne_of_gt h
        simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih hm]
    let km : Fin (L.length - 1) := ⟨m, by omega⟩
    have hsingle : (∑ k : Fin (L.length - 1),
        if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
        L[m + 1]'hj - L[m]'hm := by
      rw [Finset.sum_eq_single km]
      · simp [km]
      · intro k _ hkne
        have hk : k.val ≠ m := fun h ↦ hkne (Fin.ext h)
        simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ km) hmem
    rw [hsingle]
    ring

omit [Fintype V] in
private lemma abs_sub_eq_sum_cut_indicator [DecidableEq V] (ϕ : V → ℝ) {m : ℕ} (Δ : Fin m → ℝ)
    (Ak : Fin m → Finset V) (hvert : ∀ u : V, (∑ k : Fin m, if u ∈ Ak k then Δ k else 0) = ϕ u)
    (hmono : ∀ u v : V, ϕ u ≤ ϕ v → ∀ k : Fin m, u ∈ Ak k → v ∈ Ak k) (u v : V) :
    (∑ k : Fin m,
      Δ k * |(if u ∈ Ak k then (1 : ℝ) else 0) - (if v ∈ Ak k then 1 else 0)|) = |ϕ u - ϕ v| := by
  have hle : ∀ a b : V, ϕ a ≤ ϕ b →
      (∑ k : Fin m,
        Δ k * |(if a ∈ Ak k then (1 : ℝ) else 0) - (if b ∈ Ak k then 1 else 0)|) =
        |ϕ a - ϕ b| := by
    intro a b hab
    have hsub : ∀ k : Fin m,
        |(if a ∈ Ak k then (1 : ℝ) else 0) - (if b ∈ Ak k then 1 else 0)| =
          (if b ∈ Ak k then (1 : ℝ) else 0) - (if a ∈ Ak k then 1 else 0) := fun k ↦ by
      by_cases ha : a ∈ Ak k
      · have hb : b ∈ Ak k := hmono a b hab k ha
        simp [ha, hb]
      · by_cases hb : b ∈ Ak k <;> simp [ha, hb]
    simp_rw [hsub, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, hvert b, hvert a]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_total (ϕ u) (ϕ v) with huv | huv
  · exact hle u v huv
  · rw [abs_sub_comm, ← hle v u huv]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_sub_comm]

private lemma cutWeight_compl_eq_half_sum_indicator [DecidableEq V] (G : WeightedGraph V)
    (S : Finset V) :
    G.cutWeight S Sᶜ =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        G.weight u v * |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| := by
  have hsplit : ∀ f : V → ℝ, (∑ u : V, f u) = (∑ u ∈ S, f u) + ∑ u ∈ Sᶜ, f u :=
    fun f ↦ (Finset.sum_add_sum_compl S f).symm
  rw [hsplit]
  have hS : (∑ u ∈ S, ∑ v : V, G.weight u v *
      |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|) = G.cutWeight S Sᶜ := by
    rw [cutWeight_def]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hsplit]
    have h1 : ∑ v ∈ S, G.weight u v *
        |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hu, hv]
    have h2 : ∑ v ∈ Sᶜ, G.weight u v *
        |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| = ∑ v ∈ Sᶜ, G.weight u v :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hu, Finset.mem_compl.mp hv]
    rw [h1, _root_.zero_add, h2]
  have hSc : (∑ u ∈ Sᶜ, ∑ v : V, G.weight u v *
      |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|) = G.cutWeight Sᶜ S := by
    rw [cutWeight_def]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hsplit]
    have h1 : ∑ v ∈ S, G.weight u v *
        |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| = ∑ v ∈ S, G.weight u v :=
      Finset.sum_congr rfl fun v hv ↦ by simp [Finset.mem_compl.mp hu, hv]
    have h2 : ∑ v ∈ Sᶜ, G.weight u v *
        |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [Finset.mem_compl.mp hu, Finset.mem_compl.mp hv]
    rw [h1, h2, _root_.add_zero]
  rw [hS, hSc, G.cutWeight_compl_symm S]
  ring

/-- **Sweep-cut threshold existence**: for every nonnegative `ϕ : V → ℝ` with positive weighted
mass `0 < ∑ u, d_G(u) * ϕ u` and `2 * vol_G({u | 0 < ϕ u}) ≤ vol(G)`, some threshold level set
`S = {u | t ≤ ϕ u}` (`t > 0`) lies in `G.cheegerCuts` and satisfies
`φ_G(S) * (∑ u, d_G(u) * ϕ u) ≤ (1 / 2) * ∑ u, ∑ v, w(u, v) * |ϕ u - ϕ v|`. -/
theorem exists_sweepCut_conductance_le (G : WeightedGraph V) {ϕ : V → ℝ}
    (hnn : ∀ u : V, 0 ≤ ϕ u) (hmass : 0 < ∑ u : V, G.weightedDegree u * ϕ u)
    (hhalf : 2 * G.volume (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ G.totalVolume) :
    ∃ t : ℝ, 0 < t ∧
      (Finset.univ.filter fun u ↦ t ≤ ϕ u) ∈ G.cheegerCuts ∧
      G.conductance (Finset.univ.filter fun u ↦ t ≤ ϕ u) *
        (∑ u : V, G.weightedDegree u * ϕ u) ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v| := by
  classical
  -- Step 1: Sort the distinct values `{0} ∪ ϕ(V)` in strictly increasing order.
  let Sval : Finset ℝ := insert 0 (Finset.univ.image ϕ)
  let L : List ℝ := Sval.sort (· ≤ ·)
  have hpair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne ((Sval.pairwise_sort (· ≤ ·)).rel_get_of_lt hij)
      ((Sval.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr hij.ne)
  have hmem_L : ∀ x : ℝ, x ∈ L ↔ x ∈ Sval := fun x ↦ Sval.mem_sort _
  have h0_mem : (0 : ℝ) ∈ L := (hmem_L 0).mpr (Finset.mem_insert_self _ _)
  have hL_pos : 0 < L.length := List.length_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩
  have hL_ge0 : ∀ x ∈ L, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp ((hmem_L x).mp hx) with rfl | hx_img
    · exact le_rfl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hnn u
  have hL0 : L[0]'hL_pos = 0 := by
    obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hj0_le : L[0]'hL_pos ≤ L[j0]'hj0_lt :=
      (list_strict_getElem_le_iff hpair hL_pos hj0_lt).mpr (Nat.zero_le j0)
    rw [hj0_eq] at hj0_le
    exact le_antisymm hj0_le (hL_ge0 _ (List.getElem_mem hL_pos))
  -- Step 2: Decompose `ϕ` and `|ϕ u - ϕ v|` along consecutive level sets `Ak`.
  let m := L.length - 1
  let Δ : Fin m → ℝ := fun k ↦ L[k.val + 1]'(by omega) - L[k.val]'(by omega)
  let Ak : Fin m → Finset V := fun k ↦ Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ ϕ u
  have hΔ_pos : ∀ k : Fin m, 0 < Δ k := fun k ↦
    sub_pos.mpr (hpair.rel_get_of_lt (by omega : k.val < k.val + 1))
  have hvert : ∀ u : V, (∑ k : Fin m, if u ∈ Ak k then Δ k else 0) = ϕ u := by
    intro u
    have hu_mem : ϕ u ∈ L :=
      (hmem_L (ϕ u)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ϕ (Finset.mem_univ u)))
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_mem
    have hiff : ∀ k : Fin m, u ∈ Ak k ↔ k.val < j := fun k ↦ by
      simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and, ← hj_eq]
      rw [list_strict_getElem_le_iff hpair]
      omega
    have heq : (∑ k : Fin m, if u ∈ Ak k then Δ k else 0) =
        ∑ k : Fin m, if k.val < j then Δ k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [hiff k]
    rw [heq, sum_diff_prefix hL_pos hL0 j hj_lt, hj_eq]
  have hmono : ∀ u v : V, ϕ u ≤ ϕ v → ∀ k : Fin m, u ∈ Ak k → v ∈ Ak k := by
    intro u v huv k hu
    simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.trans huv
  have hvol_sum : (∑ k : Fin m, Δ k * G.volume (Ak k)) = ∑ u : V, G.weightedDegree u * ϕ u := by
    have h1 : ∀ k : Fin m, Δ k * G.volume (Ak k) =
        ∑ u : V, if u ∈ Ak k then Δ k * G.weightedDegree u else 0 := fun k ↦ by
      rw [volume_def, Finset.mul_sum, Finset.sum_filter]
      simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hvert u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hcut_sum : (∑ k : Fin m, Δ k * G.cutWeight (Ak k) (Ak k)ᶜ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v| := by
    simp_rw [cutWeight_compl_eq_half_sum_indicator, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← abs_sub_eq_sum_cut_indicator ϕ Δ Ak hvert hmono u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Step 3: Pick a positive-volume level index `k₀` minimizing conductance.
  let Kpos : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < G.volume (Ak k)
  have hKpos_ne : Kpos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∑ k : Fin m, Δ k * G.volume (Ak k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k ∉ Kpos := by simp [hempty]
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      rw [le_antisymm hk (G.volume_nonneg (Ak k)), mul_zero]
    linarith
  obtain ⟨k₀, hk₀, hk₀_min⟩ :=
    Finset.exists_min_image Kpos (fun k ↦ G.conductance (Ak k)) hKpos_ne
  have hAk_pos : ∀ k : Fin m, 0 < L[k.val + 1]'(by omega) := fun k ↦ by
    rw [← hL0]
    exact hpair.rel_get_of_lt (by omega : 0 < k.val + 1)
  have hAk_half : ∀ k : Fin m, G.volume (Ak k) ≤ G.volume (Ak k)ᶜ := fun k ↦ by
    have hsub : Ak k ⊆ Finset.univ.filter fun u ↦ 0 < ϕ u := fun u hu ↦ by
      simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hAk_pos k).trans_le hu
    linarith [G.volume_mono hsub, G.volume_add_volume_compl (Ak k)]
  have hk₀_vol : 0 < G.volume (Ak k₀) := (Finset.mem_filter.mp hk₀).2
  have hk₀_mem : Ak k₀ ∈ G.cheegerCuts :=
    (G.mem_cheegerCuts_iff (Ak k₀)).mpr ⟨hk₀_vol, hk₀_vol.trans_le (hAk_half k₀)⟩
  -- Step 4: Bound each coarea summand by `φ_G(Ak k₀) * Δ k * vol_G(Ak k)`.
  refine ⟨L[k₀.val + 1]'(by omega), hAk_pos k₀, hk₀_mem, ?_⟩
  change G.conductance (Ak k₀) * (∑ u : V, G.weightedDegree u * ϕ u) ≤ _
  rw [← hvol_sum, ← hcut_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases eq_or_lt_of_le (G.volume_nonneg (Ak k)) with hv0 | hvpos
  · rw [← hv0, mul_zero, mul_zero]
    exact mul_nonneg (hΔ_pos k).le (G.cutWeight_nonneg _ _)
  · have hk_mem : k ∈ Kpos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvpos⟩
    have hcond_le : G.conductance (Ak k₀) ≤ G.conductance (Ak k) := hk₀_min k hk_mem
    have hcut_eq : G.conductance (Ak k) * G.volume (Ak k) = G.cutWeight (Ak k) (Ak k)ᶜ := by
      rw [G.conductance_def, min_eq_left (hAk_half k), div_mul_cancel₀ _ hvpos.ne']
    have h1 : G.conductance (Ak k₀) * G.volume (Ak k) ≤ G.cutWeight (Ak k) (Ak k)ᶜ :=
      (mul_le_mul_of_nonneg_right hcond_le hvpos.le).trans_eq hcut_eq
    rw [← mul_assoc, mul_comm (G.conductance (Ak k₀)) (Δ k), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (hΔ_pos k).le

/-- **Weighted discrete coarea / sweep-cut averaging inequality**: for every nonnegative
`ϕ : V → ℝ` whose positive support satisfies `2 * vol_G({u | 0 < ϕ u}) ≤ vol(G)`,
`h_G * ∑ u, d_G(u) * ϕ u ≤ (1 / 2) * ∑ u, ∑ v, w(u, v) * |ϕ u - ϕ v|`. -/
theorem weighted_coarea_inequality (G : WeightedGraph V) {ϕ : V → ℝ} (hnn : ∀ u : V, 0 ≤ ϕ u)
    (hhalf : 2 * G.volume (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ G.totalVolume) :
    G.cheegerConst * (∑ u : V, G.weightedDegree u * ϕ u) ≤
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v| := by
  have hmass_nn : 0 ≤ ∑ u : V, G.weightedDegree u * ϕ u :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (G.weightedDegree_nonneg u) (hnn u)
  rcases eq_or_lt_of_le hmass_nn with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (G.weight_nonneg u v) (abs_nonneg _))
  · obtain ⟨t, _, hmem, hle⟩ := exists_sweepCut_conductance_le G hnn hpos hhalf
    exact (mul_le_mul_of_nonneg_right (G.cheegerConst_le_conductance hmem) hpos.le).trans hle

end WeightedCoarea

/-! ### 2. Two-Sided Weighted Cheeger Inequality -/

section WeightedCheeger

private lemma dotProduct_eq_mul_sqrtDeg {G : WeightedGraph V} {b : V → ℝ} {c : ℝ}
    (hb : ∀ v : V, b v = c * Real.sqrt (G.weightedDegree v)) (y : V → ℝ) :
    y ⬝ᵥ b = c * (y ⬝ᵥ fun v ↦ Real.sqrt (G.weightedDegree v)) := by
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hb v]; ring

private lemma exists_normLaplacian_eigenbasis_connected {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V),
      (∀ k, G.normLaplacian *ᵥ ⇑(B k) = G.normLapEigenvalue k • ⇑(B k)) ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ v : V,
        (B ⟨0, by omega⟩) v = c * Real.sqrt (G.weightedDegree v) := by
  classical
  let hA := G.isHermitian_normLaplacian
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hBeig : ∀ k, G.normLaplacian *ᵥ ⇑(B k) = G.normLapEigenvalue k • ⇑(B k) := fun k ↦ by
    have h1 := hA.mulVec_eigenvectorBasis (e k)
    have h2 : hA.eigenvalues (e k) = G.normLapEigenvalue k := by
      rw [normLapEigenvalue_apply, ← hA.eigenvalues_apply_equivOfCardEq k.rev]
      rfl
    simpa [B, h2] using h1
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hB0_ker : G.normLaplacian *ᵥ ⇑(B i₀) = 0 := by
    rw [hBeig i₀, G.normLapEigenvalue_zero, zero_smul]
  have hdeg : ∀ v : V, 0 < G.weightedDegree v := weightedDegree_pos_of_connected hconn
  have hpre := (G.connected_iff.mp hconn).preconnected
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hadj := (G.normLaplacian_mulVec_eq_zero_iff ⇑(B i₀)).mp hB0_ker
  have hreach : ∀ {a b : V}, G.supportGraph.Reachable a b →
      (B i₀) a / Real.sqrt (G.weightedDegree a) = (B i₀) b / Real.sqrt (G.weightedDegree b) := by
    intro a b hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  let c : ℝ := (B i₀) v₀ / Real.sqrt (G.weightedDegree v₀)
  have hc_eq : ∀ v : V, (B i₀) v = c * Real.sqrt (G.weightedDegree v) := fun v ↦ by
    have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 := (Real.sqrt_pos.mpr (hdeg v)).ne'
    dsimp [c]
    rw [hreach (hpre v₀ v), div_mul_cancel₀ _ hsv]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hB0_zero : B i₀ = 0 := by ext v; rw [hc_eq v, hc0, zero_mul]; rfl
    have hnorm := B.orthonormal.1 i₀
    simp [hB0_zero] at hnorm
  exact ⟨B, hBeig, c, hc_ne, hc_eq⟩

private lemma normLapEigenvalue_one_mul_dotProduct_le {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {y : V → ℝ}
    (horth : y ⬝ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0) :
    G.normLapEigenvalue ⟨1, hcard⟩ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.normLaplacian *ᵥ y) := by
  obtain ⟨B, hBeig, c, _, hc_eq⟩ := exists_normLaplacian_eigenbasis_connected hconn hcard
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hrepr0 : B.repr x i₀ = 0 := by
    rw [B.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_eq_mul_sqrtDeg hc_eq y, horth, mul_zero]
  have hnorm_eq : y ⬝ᵥ y = ∑ k : Fin (Fintype.card V), (B.repr x k) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ‖B.repr x‖ ^ 2 := by rw [B.repr.norm_map]
    have h2 : ‖x‖ ^ 2 = y ⬝ᵥ y := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun v _ ↦ sq_nonneg _)]
      simp [x, dotProduct, sq]
    have h3 : ‖B.repr x‖ ^ 2 = ∑ k : Fin (Fintype.card V), (B.repr x k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
      simp [sq]
    linarith
  have hquad_eq : y ⬝ᵥ (G.normLaplacian *ᵥ y) =
      ∑ k : Fin (Fintype.card V), G.normLapEigenvalue k * (B.repr x k) ^ 2 := by
    have hx_exp : x = ∑ k : Fin (Fintype.card V), (B.repr x k) • B k := (B.sum_repr x).symm
    have hy_exp : y = ∑ k : Fin (Fintype.card V), (B.repr x k) • (⇑(B k) : V → ℝ) := by
      ext v
      have hv := congr_fun (congrArg WithLp.ofLp hx_exp) v
      simpa [x] using hv
    have hLy : G.normLaplacian *ᵥ y =
        ∑ k : Fin (Fintype.card V), (G.normLapEigenvalue k * B.repr x k) • (⇑(B k) : V → ℝ) := by
      rw [hy_exp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hBeig k, smul_smul, mul_comm]
    have hinner : ∀ j k : Fin (Fintype.card V),
        (⇑(B j) : V → ℝ) ⬝ᵥ (⇑(B k) : V → ℝ) = if j = k then 1 else 0 := fun j k ↦ by
      have h := orthonormal_iff_ite.mp B.orthonormal j k
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
    conv_lhs => rw [hLy, hy_exp]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_sum, Finset.sum_eq_single j]
    · rw [smul_dotProduct, dotProduct_smul, hinner j j]
      simp only [↓reduceIte, smul_eq_mul]
      ring
    · intro k _ hkj
      rw [smul_dotProduct, dotProduct_smul, hinner j k]
      simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hnorm_eq, hquad_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk0 : k = i₀
  · subst hk0; simp [hrepr0]
  · have hle : i₁ ≤ k := by
      change 1 ≤ k.val
      have : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      omega
    exact mul_le_mul_of_nonneg_right (G.normLapEigenvalue_mono hle) (sq_nonneg _)

private lemma exists_normLaplacian_eigenvector_one {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ y : V → ℝ, y ⬝ᵥ y = 1 ∧ y ⬝ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0 ∧
      G.normLaplacian *ᵥ y = G.normLapEigenvalue ⟨1, hcard⟩ • y := by
  obtain ⟨B, hBeig, c, hc_ne, hc_eq⟩ := exists_normLaplacian_eigenbasis_connected hconn hcard
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  refine ⟨⇑(B i₁), ?_, ?_, hBeig i₁⟩
  · have hn := B.orthonormal.1 i₁
    rw [EuclideanSpace.norm_eq] at hn
    have hsq : ∑ x : V, ‖(B i₁) x‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hn
      rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)] at this
      simpa using this
    simpa [dotProduct, sq] using hsq
  · have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have horth := orthonormal_iff_ite.mp B.orthonormal i₀ i₁
    simp only [hne, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    rw [dotProduct_eq_mul_sqrtDeg hc_eq ⇑(B i₁)] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc_ne

private lemma exists_balanced_combLaplacian_eigenvector_one {G : WeightedGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) :
    ∃ f : V → ℝ, (∑ v : V, G.weightedDegree v * (f v) ^ 2) = 1 ∧
      (∑ v : V, G.weightedDegree v * f v) = 0 ∧
      (∀ u : V, (G.combLaplacian *ᵥ f) u =
        G.normLapEigenvalue ⟨1, hcard⟩ * G.weightedDegree u * f u) ∧
      2 * G.volume (Finset.univ.filter fun u ↦ 0 < f u) ≤ G.totalVolume := by
  classical
  let lam := G.normLapEigenvalue ⟨1, hcard⟩
  obtain ⟨y, hy_norm, hy_orth, hy_eig⟩ := exists_normLaplacian_eigenvector_one hconn hcard
  let f₀ : V → ℝ := fun v ↦ y v / Real.sqrt (G.weightedDegree v)
  have hsqrt_pos : ∀ v : V, 0 < Real.sqrt (G.weightedDegree v) := fun v ↦
    Real.sqrt_pos.mpr (hdeg v)
  have hf₀_orth : ∑ v : V, G.weightedDegree v * f₀ v = 0 := by
    have heq : (∑ v : V, G.weightedDegree v * f₀ v) =
        y ⬝ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [f₀]
      have hs := (hsqrt_pos v).ne'
      have hsq : Real.sqrt (G.weightedDegree v) ^ 2 = G.weightedDegree v :=
        Real.sq_sqrt (hdeg v).le
      field_simp [hs]
      rw [hsq, mul_comm]
    rw [heq, hy_orth]
  have hf₀_norm : ∑ v : V, G.weightedDegree v * (f₀ v) ^ 2 = 1 := by
    have heq : (∑ v : V, G.weightedDegree v * (f₀ v) ^ 2) = y ⬝ᵥ y := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [f₀]
      rw [div_pow, Real.sq_sqrt (hdeg v).le, mul_div_cancel₀ _ (hdeg v).ne', sq]
    rw [heq, hy_norm]
  have hf₀_eig : ∀ u : V, (G.combLaplacian *ᵥ f₀) u = lam * G.weightedDegree u * f₀ u := by
    intro u
    have hsy : G.sqrtDegMatrix *ᵥ f₀ = y := by
      ext v
      rw [sqrtDegMatrix_mulVec_apply]
      exact mul_div_cancel₀ _ (hsqrt_pos v).ne'
    have hL : G.combLaplacian *ᵥ f₀ = G.sqrtDegMatrix *ᵥ (G.normLaplacian *ᵥ y) := by
      rw [← hsy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        G.sqrtDegMatrix_mul_normLaplacian_mul_sqrtDegMatrix]
    have hu := congr_fun hL u
    rw [hu, hy_eig, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, sqrtDegMatrix_mulVec_apply]
    dsimp [f₀, lam]
    have hs := (hsqrt_pos u).ne'
    have hsq : Real.sqrt (G.weightedDegree u) ^ 2 = G.weightedDegree u :=
      Real.sq_sqrt (hdeg u).le
    field_simp [hs]
    rw [hsq]
    ring
  let Spos : Finset V := Finset.univ.filter fun u ↦ 0 < f₀ u
  let Sneg : Finset V := Finset.univ.filter fun u ↦ 0 < -f₀ u
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by linarith
  have hvol_sum : G.volume Spos + G.volume Sneg ≤ G.totalVolume := by
    rw [← G.volume_union_of_disjoint hdisj, totalVolume_eq_volume_univ]
    exact G.volume_mono (Finset.subset_univ _)
  by_cases h : 2 * G.volume Spos ≤ G.totalVolume
  · exact ⟨f₀, hf₀_norm, hf₀_orth, hf₀_eig, h⟩
  · refine ⟨-f₀, ?_, ?_, ?_, ?_⟩
    · simpa using hf₀_norm
    · simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hf₀_orth, neg_zero]
    · intro u
      rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, hf₀_eig u]; ring
    · change 2 * G.volume Sneg ≤ G.totalVolume; linarith

/-- **Upper weighted Cheeger inequality**: unconditionally for every finite weighted graph on
`2 ≤ Fintype.card V` vertices, `λ₁(ℒ_G) ≤ 2 * h_G`. -/
theorem weighted_cheeger_upper (G : WeightedGraph V) (hcard : 2 ≤ Fintype.card V) :
    G.normLapEigenvalue ⟨1, hcard⟩ ≤ 2 * G.cheegerConst := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hconn : G.Connected
  · -- Step 1: Build a Cheeger-minimizing test vector `y = D_G^{1/2} f` orthogonal to `√d_G`.
    have hne := G.cheegerCuts_nonempty_of_connected hconn hcard
    obtain ⟨S, hS, hvol_le, hEq⟩ := G.exists_conductance_eq_cheegerConst hne
    obtain ⟨hva, hvb⟩ := (G.mem_cheegerCuts_iff S).mp hS
    let a : ℝ := G.volume S
    let b : ℝ := G.volume Sᶜ
    let f : V → ℝ := fun v ↦ if v ∈ S then b else -a
    let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
    have hsplit : ∀ g : V → ℝ, ∑ v : V, g v = (∑ v ∈ S, g v) + ∑ v ∈ Sᶜ, g v :=
      fun g ↦ (Finset.sum_add_sum_compl S g).symm
    have hsum_deg : ∀ (T : Finset V) (r : ℝ),
        ∑ v ∈ T, r * G.weightedDegree v = r * G.volume T := fun T r ↦ by
      rw [← Finset.mul_sum, G.volume_def]
    have hy_orth : y ⬝ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0 := by
      rw [dotProduct, hsplit]
      have hterm : ∀ v : V, y v * Real.sqrt (G.weightedDegree v) = f v * G.weightedDegree v := by
        intro v
        dsimp only [y]
        rw [sqrtDegMatrix_mulVec_apply, mul_comm (Real.sqrt _), mul_assoc,
          Real.mul_self_sqrt (G.weightedDegree_nonneg v)]
      simp_rw [hterm]
      have h1 : ∑ v ∈ S, f v * G.weightedDegree v = b * a := by
        have : ∑ v ∈ S, f v * G.weightedDegree v = ∑ v ∈ S, b * G.weightedDegree v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv]
        rw [this, hsum_deg S b]
      have h2 : ∑ v ∈ Sᶜ, f v * G.weightedDegree v = -a * b := by
        have : ∑ v ∈ Sᶜ, f v * G.weightedDegree v = ∑ v ∈ Sᶜ, (-a) * G.weightedDegree v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv]
        rw [this, hsum_deg Sᶜ (-a)]
      rw [h1, h2]; ring
    have hyy : y ⬝ᵥ y = a * b * (a + b) := by
      rw [dotProduct, hsplit]
      have hterm : ∀ v : V, y v * y v = f v ^ 2 * G.weightedDegree v := by
        intro v
        dsimp only [y]
        rw [sqrtDegMatrix_mulVec_apply]
        calc Real.sqrt (G.weightedDegree v) * f v * (Real.sqrt (G.weightedDegree v) * f v)
            = f v ^ 2 * (Real.sqrt (G.weightedDegree v) * Real.sqrt (G.weightedDegree v)) := by ring
          _ = f v ^ 2 * G.weightedDegree v := by rw [Real.mul_self_sqrt (G.weightedDegree_nonneg v)]
      simp_rw [hterm]
      have h1 : ∑ v ∈ S, f v ^ 2 * G.weightedDegree v = b ^ 2 * a := by
        have : ∑ v ∈ S, f v ^ 2 * G.weightedDegree v = ∑ v ∈ S, b ^ 2 * G.weightedDegree v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv]
        rw [this, hsum_deg S (b ^ 2)]
      have h2 : ∑ v ∈ Sᶜ, f v ^ 2 * G.weightedDegree v = a ^ 2 * b := by
        have : ∑ v ∈ Sᶜ, f v ^ 2 * G.weightedDegree v = ∑ v ∈ Sᶜ, a ^ 2 * G.weightedDegree v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv]
        rw [this, hsum_deg Sᶜ (a ^ 2)]
      rw [h1, h2]; ring
    have hquad : y ⬝ᵥ (G.normLaplacian *ᵥ y) = G.cutWeight S Sᶜ * (a + b) ^ 2 := by
      rw [dotProduct_normLaplacian_mulVec_sqrtDeg, dotProduct_combLaplacian_mulVec,
        cutWeight_compl_eq_half_sum_indicator]
      have hpt : ∀ u v : V, (f u - f v) ^ 2 =
          (a + b) ^ 2 * |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| := fun u v ↦ by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
          simp only [f, hu, hv, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, sub_zero, abs_zero, mul_zero, zero_sub, abs_one, mul_one, abs_neg] <;>
          ring
      simp_rw [hpt, ← mul_assoc, mul_comm (G.weight _ _) ((a + b) ^ 2), mul_assoc, ← Finset.mul_sum]
      ring
    -- Step 2: Apply the variational bound for `λ₁` and compare `(a + b) / (a * b) ≤ 2 / a`.
    have hray := normLapEigenvalue_one_mul_dotProduct_le hconn hcard hy_orth
    rw [hyy, hquad] at hray
    have hdiv : G.normLapEigenvalue ⟨1, hcard⟩ ≤ G.cutWeight S Sᶜ * (a + b) / (a * b) := by
      rw [le_div_iff₀ (mul_pos hva hvb)]
      have hle : G.normLapEigenvalue ⟨1, hcard⟩ * (a * b) * (a + b) ≤
          G.cutWeight S Sᶜ * (a + b) * (a + b) := by linarith
      exact le_of_mul_le_mul_right hle (add_pos hva hvb)
    have hcc : G.cheegerConst = G.cutWeight S Sᶜ / a := by
      rw [← hEq, G.conductance_def, min_eq_left hvol_le]
    have hub : G.cutWeight S Sᶜ * (a + b) / (a * b) ≤ 2 * G.cheegerConst := by
      rw [hcc]
      have hquot : (a + b) / (a * b) ≤ 2 / a := by
        rw [div_le_div_iff₀ (mul_pos hva hvb) hva]
        nlinarith
      calc G.cutWeight S Sᶜ * (a + b) / (a * b)
          = G.cutWeight S Sᶜ * ((a + b) / (a * b)) := by ring
        _ ≤ G.cutWeight S Sᶜ * (2 / a) :=
            mul_le_mul_of_nonneg_left hquot (G.cutWeight_nonneg S Sᶜ)
        _ = 2 * (G.cutWeight S Sᶜ / a) := by ring
    exact hdiv.trans hub
  · -- Step 3: Disconnected graphs satisfy `λ₁ = 0 ≤ 2 * h_G`.
    have hzero : G.normLapEigenvalue ⟨1, hcard⟩ = 0 := by
      have hnot_pos : ¬ 0 < G.normLapEigenvalue ⟨1, hcard⟩ :=
        mt (G.normLapEigenvalue_one_pos_iff_connected).mp hconn
      exact le_antisymm (not_lt.mp hnot_pos) (G.normLapEigenvalue_nonneg ⟨1, hcard⟩)
    rw [hzero]
    exact mul_nonneg (by norm_num) G.cheegerConst_nonneg

/-- **Lower weighted Cheeger inequality**: for every finite weighted graph on `2 ≤ Fintype.card V`
vertices with strictly positive weighted degrees (`∀ v, 0 < d_G(v)`),
`h_G^2 / 2 ≤ λ₁(ℒ_G)`. -/
theorem weighted_cheeger_lower (G : WeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) :
    G.cheegerConst ^ 2 / 2 ≤ G.normLapEigenvalue ⟨1, hcard⟩ := by
  classical
  by_cases hconn : G.Connected
  · -- Step 1: Extract a balanced `λ₁`-eigenfunction `f` and truncate `g = max f 0`.
    let lam := G.normLapEigenvalue ⟨1, hcard⟩
    obtain ⟨f, hf_norm, hf_orth, hf_eig, hhalf_f⟩ :=
      exists_balanced_combLaplacian_eigenvector_one hconn hcard hdeg
    let g : V → ℝ := fun u ↦ max (f u) 0
    have hg_nn : ∀ u : V, 0 ≤ g u := fun u ↦ le_max_right (f u) 0
    let M : ℝ := ∑ u : V, G.weightedDegree u * (g u) ^ 2
    have hM_pos : 0 < M := by
      refine (Finset.sum_nonneg fun u _ ↦
        mul_nonneg (hdeg u).le (sq_nonneg _)).lt_of_ne' fun hM0 ↦ ?_
      have hg0 : ∀ u : V, g u = 0 := fun u ↦ by
        have ht := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
          mul_nonneg (hdeg v).le (sq_nonneg _)).mp hM0 u (Finset.mem_univ u)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (hdeg u).ne')
      have hf_le0 : ∀ u : V, f u ≤ 0 := fun u ↦ (le_max_left (f u) 0).trans_eq (hg0 u)
      have hterm0 : ∀ u : V, G.weightedDegree u * f u = 0 := fun u ↦
        (Finset.sum_eq_zero_iff_of_nonpos fun v _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hdeg v).le (hf_le0 v)).mp hf_orth u (Finset.mem_univ u)
      have hf0 : ∀ u : V, f u = 0 := fun u ↦ (mul_eq_zero.mp (hterm0 u)).resolve_left (hdeg u).ne'
      have h0 : (∑ v : V, G.weightedDegree v * (f v) ^ 2) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [hf0 v]
      linarith
    -- Step 2: Upper-bound the difference Dirichlet form of `g` by `λ₁ * M`.
    have hsub_sq : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u - g v) ^ 2 ≤ lam * M := by
      rw [← G.dotProduct_combLaplacian_mulVec g, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : 0 ≤ f u
      · have hgu : g u = f u := max_eq_left hu
        have hLu : (G.combLaplacian *ᵥ g) u ≤ (G.combLaplacian *ᵥ f) u := by
          rw [combLaplacian_mulVec_apply, combLaplacian_mulVec_apply]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [hgu]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left (f v) 0) (f u))
            (G.weight_nonneg u v)
        have hpt : g u * (G.combLaplacian *ᵥ g) u ≤ g u * (lam * G.weightedDegree u * g u) := by
          refine mul_le_mul_of_nonneg_left ?_ (hg_nn u)
          exact hLu.trans_eq (by rw [hf_eig u, hgu])
        linarith
      · have hgu : g u = 0 := max_eq_right (le_of_not_ge hu)
        simp [hgu]
    -- Step 3: Upper-bound the complementary sum via the dual normalized quadratic-form identity.
    have hadd_sq : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u + g v) ^ 2 ≤ 2 * M := by
      let yg : V → ℝ := G.sqrtDegMatrix *ᵥ g
      have hy_div : ∀ v : V, yg v / Real.sqrt (G.weightedDegree v) = g v := fun v ↦ by
        dsimp [yg]
        rw [sqrtDegMatrix_mulVec_apply, mul_comm]
        exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hdeg v)).ne'
      have hy_norm : yg ⬝ᵥ yg = M := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp [yg]
        rw [sqrtDegMatrix_mulVec_apply]
        calc Real.sqrt (G.weightedDegree v) * g v * (Real.sqrt (G.weightedDegree v) * g v)
            = (Real.sqrt (G.weightedDegree v) * Real.sqrt (G.weightedDegree v)) * (g v) ^ 2 := by
              ring
          _ = G.weightedDegree v * (g v) ^ 2 := by
              rw [Real.mul_self_sqrt (hdeg v).le]
      have hdual := G.two_mul_dotProduct_sub_normLaplacian_mulVec yg
      have hiso : ∑ v : V, (if G.weightedDegree v = 0 then (yg v) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [(hdeg v).ne']
      have hquad_nn : 0 ≤ yg ⬝ᵥ (G.normLaplacian *ᵥ yg) := by
        simpa only [star_trivial, Matrix.toLinearMap₂'_apply'] using
          G.posSemidef_normLaplacian.dotProduct_mulVec_nonneg yg
      simp_rw [hy_div, hiso, mul_zero, _root_.zero_add, hy_norm] at hdual
      linarith
    -- Step 4: Apply the weighted coarea inequality to `ϕ = g^2`.
    let ϕ : V → ℝ := fun u ↦ (g u) ^ 2
    have hϕ_half : 2 * G.volume (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ G.totalVolume := by
      have hset : (Finset.univ.filter fun u ↦ 0 < ϕ u) = Finset.univ.filter fun u ↦ 0 < f u := by
        ext u
        simp only [ϕ, g, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by by_contra hle; simp [not_lt.mp hle] at h,
          fun h ↦ by rw [max_eq_left h.le]; positivity⟩
      rwa [hset]
    have hco : G.cheegerConst * M ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v| :=
      weighted_coarea_inequality G (fun u ↦ sq_nonneg (g u)) hϕ_half
    -- Step 5: Combine via Cauchy–Schwarz and cancel `M^2 > 0`.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun p ↦ Real.sqrt (G.weight p.1 p.2) * |g p.1 - g p.2|)
      (fun p ↦ Real.sqrt (G.weight p.1 p.2) * (g p.1 + g p.2))
    have hcs_lhs :
        (∑ p : V × V, (Real.sqrt (G.weight p.1 p.2) * |g p.1 - g p.2|) *
            (Real.sqrt (G.weight p.1 p.2) * (g p.1 + g p.2))) =
          ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hsq : Real.sqrt (G.weight u v) * Real.sqrt (G.weight u v) = G.weight u v :=
        Real.mul_self_sqrt (G.weight_nonneg u v)
      have habs : |ϕ u - ϕ v| = |g u - g v| * (g u + g v) := by
        dsimp [ϕ]
        rw [show g u ^ 2 - g v ^ 2 = (g u - g v) * (g u + g v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hg_nn u) (hg_nn v))]
      rw [habs]
      calc (Real.sqrt (G.weight u v) * |g u - g v|) * (Real.sqrt (G.weight u v) * (g u + g v))
          = (Real.sqrt (G.weight u v) * Real.sqrt (G.weight u v)) *
              (|g u - g v| * (g u + g v)) := by ring
        _ = G.weight u v * (|g u - g v| * (g u + g v)) := by rw [hsq]
    have hcs_r1 :
        (∑ p : V × V, (Real.sqrt (G.weight p.1 p.2) * |g p.1 - g p.2|) ^ 2) =
          ∑ u : V, ∑ v : V, G.weight u v * (g u - g v) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (G.weight_nonneg u v), sq_abs]
    have hcs_r2 :
        (∑ p : V × V, (Real.sqrt (G.weight p.1 p.2) * (g p.1 + g p.2)) ^ 2) =
          ∑ u : V, ∑ v : V, G.weight u v * (g u + g v) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (G.weight_nonneg u v)]
    rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
    have hsq1 : (G.cheegerConst * M) ^ 2 ≤
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v|) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg G.cheegerConst_nonneg hM_pos.le) hco 2
    have hsq2 : ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * |ϕ u - ϕ v|) ^ 2 ≤
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u - g v) ^ 2) *
          ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u + g v) ^ 2) := by
      nlinarith
    have hsq3 : ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u - g v) ^ 2) *
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (g u + g v) ^ 2) ≤
        (lam * M) * (2 * M) :=
      mul_le_mul hsub_sq hadd_sq
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
          mul_nonneg (G.weight_nonneg u v) (sq_nonneg _)))
        (mul_nonneg (G.normLapEigenvalue_nonneg ⟨1, hcard⟩) hM_pos.le)
    have hfactor : G.cheegerConst ^ 2 * M ^ 2 ≤ (2 * lam) * M ^ 2 := by
      linarith [hsq1.trans (hsq2.trans hsq3)]
    have hfinal := le_of_mul_le_mul_right hfactor (sq_pos_of_pos hM_pos)
    change G.cheegerConst ^ 2 / 2 ≤ lam
    linarith
  · rw [(G.cheegerConst_eq_zero_iff hcard hdeg).mpr hconn, zero_pow two_ne_zero, zero_div]
    exact G.normLapEigenvalue_nonneg ⟨1, hcard⟩

/-- Connected lower weighted Cheeger inequality: on any connected weighted graph with
`2 ≤ Fintype.card V`, `h_G^2 / 2 ≤ λ₁(ℒ_G)`. -/
theorem Connected.weighted_cheeger_lower {G : WeightedGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.cheegerConst ^ 2 / 2 ≤ G.normLapEigenvalue ⟨1, hcard⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact WeightedGraph.weighted_cheeger_lower G hcard (weightedDegree_pos_of_connected hconn)

/-- **Two-sided weighted Cheeger inequality**:
`h_G^2 / 2 ≤ λ₁(ℒ_G) ≤ 2 * h_G` whenever `2 ≤ Fintype.card V` and `∀ v, 0 < d_G(v)`. -/
theorem weighted_cheeger_inequality (G : WeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) :
    G.cheegerConst ^ 2 / 2 ≤ G.normLapEigenvalue ⟨1, hcard⟩ ∧
      G.normLapEigenvalue ⟨1, hcard⟩ ≤ 2 * G.cheegerConst :=
  ⟨weighted_cheeger_lower G hcard hdeg, weighted_cheeger_upper G hcard⟩

end WeightedCheeger

/-! ### 3. Non-Degenerate Spectral and Cheeger Sharpness Witnesses -/

section SpectralWitnesses

/-- Exact normalized Laplacian spectrum `(0, 2/3, 4/3, 2)` of the alternating weighted 4-cycle
`weightedCycle4 1 2`. -/
theorem normLapEigenvalue_weightedCycle4_one_two :
    (weightedCycle4 1 2 (by norm_num) (by norm_num)).normLapEigenvalue =
      ![0, 2 / 3, 4 / 3, 2] := by
  let G := weightedCycle4 1 2 (by norm_num) (by norm_num)
  have hdeg : ∀ v : Fin 4, G.weightedDegree v = 3 :=
    (weightedCycle4_one_two_properties).2.1
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let v₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
  let v₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
  let v₃ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  let vs : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![v₀, v₁, v₂, v₃]
  have horth : Orthonormal ℝ vs := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp only [vs, v₀, v₁, v₂, v₃, dotProduct, Fin.sum_univ_four, star_trivial, Fin.isValue,
        ↓reduceIte] <;>
      norm_num
  let B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
        simp [finrank_euclideanSpace]
      exact (horth.linearIndependent.span_eq_top_of_card_eq_finrank hcard).symm ▸
        Submodule.top_orthogonal_eq_bot)
  have hB_apply : ∀ k : Fin 4, B k = vs k := fun k ↦ by simp [B]
  let lam : Fin 4 → ℝ := ![0, 2 / 3, 4 / 3, 2]
  have hmono : Monotone lam := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij' (by decide) | (dsimp only [lam]; norm_num)
  have hG_entry : ∀ u v : Fin 4, G.normLaplacian u v =
      (if u = v then 1 else 0) - G.weight u v / 3 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [normLaplacian_apply_self, hdeg u, G.weight_self]
      norm_num
    · rw [normLaplacian_apply_of_ne G huv, hdeg u, hdeg v]
      simp only [huv, ↓reduceIte, zero_sub]
      have h3 : Real.sqrt ((3 : ℝ) * 3) = 3 := by
        rw [← sq, Real.sqrt_sq (by norm_num)]
      rw [h3]
  have hBeig : ∀ k : Fin 4, G.normLaplacian *ᵥ ⇑(B k) = lam k • ⇑(B k) := by
    intro k
    rw [hB_apply k]
    ext u
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp_rw [hG_entry u]
    fin_cases k <;> fin_cases u <;>
      simp only [G, vs, v₀, v₁, v₂, v₃, lam, weightedCycle4_weight, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Fin.reduceEq] <;>
      norm_num
  exact G.normLapEigenvalue_eq_of_orthonormalBasis B lam hmono hBeig

/-- Sharpness witness on `weightedCycle4 1 2`: `λ₁ = 2 / 3 = 2 * h_G` (exact equality in the upper
weighted Cheeger bound), strict lower bound `h_G^2 / 2 = 1 / 18 < 2 / 3`, and `2 ∈ spec`
(bipartite component witness). -/
theorem weightedCycle4_one_two_cheeger_sharp :
    let G := weightedCycle4 1 2 (by norm_num) (by norm_num)
    G.cheegerConst = 1 / 3 ∧
      G.normLapEigenvalue ⟨1, by norm_num⟩ = 2 * G.cheegerConst ∧
      G.cheegerConst ^ 2 / 2 < G.normLapEigenvalue ⟨1, by norm_num⟩ ∧
      (2 : ℝ) ∈ Set.range G.normLapEigenvalue := by
  intro G
  have hch : G.cheegerConst = 1 / 3 := (weightedCycle4_one_two_properties).2.2.2.2
  have hspec : G.normLapEigenvalue = ![0, 2 / 3, 4 / 3, 2] :=
    normLapEigenvalue_weightedCycle4_one_two
  have h1 : G.normLapEigenvalue ⟨1, by norm_num⟩ = 2 / 3 := by
    rw [hspec]; rfl
  have h3 : G.normLapEigenvalue ⟨3, by norm_num⟩ = 2 := by
    rw [hspec]; rfl
  refine ⟨hch, ?_, ?_, ⟨⟨3, by norm_num⟩, h3⟩⟩
  · rw [h1, hch]; norm_num
  · rw [h1, hch]; norm_num

/-- Non-bipartite spectral witness: on the unit-weight complete graph `K₃`, `2` is not an
eigenvalue of `normLaplacian` (illustrating the negative direction of the eigenvalue-2
bipartite characterization). -/
theorem two_notMem_range_normLapEigenvalue_complete3 :
    (2 : ℝ) ∉ Set.range (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).normLapEigenvalue := by
  intro hmem
  rw [two_mem_range_normLapEigenvalue_iff] at hmem
  obtain ⟨C, _, ⟨col⟩⟩ := hmem
  have hconn : (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Connected := by
    rw [connected_iff, ofSimpleGraph_supportGraph]
    exact SimpleGraph.connected_top
  have hpre := ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).connected_iff.mp hconn).preconnected
  have hmem_all : ∀ v : Fin 3, v ∈ C.supp := fun v ↦ by
    obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
    simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C u₀).mp hu₀).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr (hpre u₀ v)) |>.symm
  have h01 : col ⟨0, hmem_all 0⟩ ≠ col ⟨1, hmem_all 1⟩ :=
    col.valid (by simp [ofSimpleGraph_supportGraph])
  have h12 : col ⟨1, hmem_all 1⟩ ≠ col ⟨2, hmem_all 2⟩ :=
    col.valid (by simp [ofSimpleGraph_supportGraph])
  have h02 : col ⟨0, hmem_all 0⟩ ≠ col ⟨2, hmem_all 2⟩ :=
    col.valid (by simp [ofSimpleGraph_supportGraph])
  omega

end SpectralWitnesses

end PaperLib.Combinatorics.WeightedGraph
