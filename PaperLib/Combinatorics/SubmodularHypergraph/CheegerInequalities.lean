/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SubmodularHypergraph.ChoquetCoarea

/-!
# Higher-Order Cheeger Inequalities for Submodular Hypergraph `p`-Laplacians

This module establishes `ℓ_{p,μ}`-sphere block-indicator normalization, multi-way
complement-mediant expansion-to-conductance uncrossing, and two-sided higher-order Cheeger
inequalities for general and homogeneous submodular hypergraph `p`-Laplacians (`1 ≤ p`).

## Main declarations

* `SubmodularHypergraph.setIndicator`: indicator vector `1_S : W → ℝ` of a finite subset `S`.
* `SubmodularHypergraph.maxDegRatio_pos_of_edges_nonempty`: strict positivity `0 < G.maxDegRatio`
  whenever `G.edges.Nonempty`.
* `SubmodularHypergraph.lpMuNormPow_sum_setIndicator_eq_one`: `ℓ_{p,μ}`-sphere normalization
  identity `∑ i, |α i| ^ p * G.vol (P i) = 1` for pairwise-disjoint block combinations.
* `SubmodularHypergraph.minimaxEigenvalue_le_cheegerConstant` and
  `SubmodularHypergraph.minimaxEigenvalue_le_cheegerConstant_of_isHomogeneous`: upper `k`-way
  Cheeger inequalities for general and homogeneous submodular hypergraphs.
* `SubmodularHypergraph.cheegerConstant_le_max_expansion`: exact constant-`1` `k`-way
  complement-mediant uncrossing (`2 ≤ m`).
* `SubmodularHypergraph.cheegerConstant_le_of_isEigenpair` and
  `SubmodularHypergraph.cheegerConstant_le_of_isEigenpair_of_isHomogeneous`: nodal-count lower
  Cheeger bounds for any `p`-Laplacian eigenpair.
* `SubmodularHypergraph.cheeger_bounds_minimaxEigenvalue` and
  `SubmodularHypergraph.cheeger_bounds_minimaxEigenvalue_of_isHomogeneous`: combined two-sided
  higher-order Cheeger inequalities for `G.minimaxEigenvalue p k`.
-/

@[expose] public section

open TauCeti
open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

section IndicatorAndUpperCheeger

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Real-valued `{0, 1}` indicator vector `1_S : W → ℝ` of a finite subset `S : Finset W`. -/
def setIndicator {W : Type*} [DecidableEq W] (S : Finset W) (v : W) : ℝ :=
  if v ∈ S then 1 else 0

/-- Definitional unfolding of `setIndicator`. -/
theorem setIndicator_def {W : Type*} [DecidableEq W] (S : Finset W) (v : W) :
    setIndicator S v = (if v ∈ S then 1 else 0) := rfl

@[simp]
theorem setIndicator_of_mem {W : Type*} [DecidableEq W] {S : Finset W} {v : W} (hv : v ∈ S) :
    setIndicator S v = 1 := by
  simp [setIndicator_def, hv]

@[simp]
theorem setIndicator_of_notMem {W : Type*} [DecidableEq W] {S : Finset W} {v : W} (hv : v ∉ S) :
    setIndicator S v = 0 := by
  simp [setIndicator_def, hv]

/-- Strict positivity of `G.maxDegRatio` whenever `G.edges` is nonempty. -/
theorem maxDegRatio_pos_of_edges_nonempty (hne : G.edges.Nonempty) : 0 < G.maxDegRatio := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hve⟩ := G.nonempty_of_mem_edges he
  have hdeg_pos : 0 < G.degree v := by
    rw [degree_def]
    exact lt_of_lt_of_le (G.edgeScale_pos e he) (Finset.single_le_sum
      (fun e' _ ↦ G.edgeScale_nonneg e') (Finset.mem_filter.mpr ⟨he, hve⟩))
  exact (div_pos hdeg_pos (G.mu_pos v)).trans_le (G.div_mu_le_maxDegRatio v)

/-- Weighted `ℓ_{p,μ}^p` functional of an indicator vector `1_S` equals `G.vol S` (`0 < p`). -/
theorem lpMuNormPow_setIndicator {p : ℝ} (hp : 0 < p) (S : Finset V) :
    G.lpMuNormPow p (setIndicator S) = G.vol S := by
  rw [lpMuNormPow_def, vol_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [hv]
  · intro v _ hv
    simp [hv, Real.zero_rpow hp.ne']

/-- At `p = 1`, `G.pDirichlet 1 (setIndicator S) = G.cutVol S`. -/
theorem pDirichlet_one_setIndicator (S : Finset V) :
    G.pDirichlet 1 (setIndicator S) = G.cutVol S := by
  rw [pDirichlet_def, cutVol_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Real.rpow_one, show setIndicator S = (fun v ↦ if v ∈ S then 1 else 0) from rfl,
    G.edgeLovasz_indicator e S]

/-- For `1 ≤ p`, normalized `[0, 1]` hyperedge cuts satisfy
`G.pDirichlet p (setIndicator S) ≤ G.cutVol S`. -/
theorem pDirichlet_setIndicator_le_cutVol {p : ℝ} (hp : 1 ≤ p) (S : Finset V) :
    G.pDirichlet p (setIndicator S) ≤ G.cutVol S := by
  rw [pDirichlet_def, cutVol_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [show setIndicator S = (fun v ↦ if v ∈ S then 1 else 0) from rfl,
    G.edgeLovasz_indicator e S]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one (G.edgeCut_nonneg e S) (G.edgeCut_le_one e S) hp)
    (G.edgeScale_nonneg e)

/-- Weighted `ℓ_{p,μ}^p` identity for linear combinations of pairwise-disjoint block indicators. -/
theorem lpMuNormPow_sum_setIndicator {p : ℝ} (hp : 0 < p) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Function.onFun Disjoint P)) (α : Fin k → ℝ) :
    G.lpMuNormPow p (∑ i : Fin k, α i • setIndicator (P i)) =
      ∑ i : Fin k, |α i| ^ p * G.vol (P i) := by
  rw [lpMuNormPow_def]
  trans ∑ v : V, ∑ i : Fin k, G.mu v * (|α i| ^ p * |setIndicator (P i) v| ^ p)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_apply]
    by_cases hex : ∃ i : Fin k, v ∈ P i
    · obtain ⟨i₀, hvi₀⟩ := hex
      have hnot : ∀ j : Fin k, j ≠ i₀ → v ∉ P j := fun j hj hvj ↦
        Finset.disjoint_left.mp (hdisj hj) hvj hvi₀
      have hs1 : (∑ i : Fin k, (α i • setIndicator (P i)) v) = α i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [hvi₀]
        · intro j _ hj; simp [hnot j hj]
        · intro hn; exact absurd (Finset.mem_univ i₀) hn
      have hs2 : ∑ i : Fin k, G.mu v * (|α i| ^ p * |setIndicator (P i) v| ^ p) =
          G.mu v * |α i₀| ^ p := by
        rw [Finset.sum_eq_single i₀]
        · simp [hvi₀]
        · intro j _ hj; simp [hnot j hj, Real.zero_rpow hp.ne']
        · intro hn; exact absurd (Finset.mem_univ i₀) hn
      rw [hs1, hs2]
    · push Not at hex
      have hs1 : (∑ i : Fin k, (α i • setIndicator (P i)) v) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hex i]
      have hs2 : ∑ i : Fin k, G.mu v * (|α i| ^ p * |setIndicator (P i) v| ^ p) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hex i, Real.zero_rpow hp.ne']
      rw [hs1, hs2, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : ∑ v : V, G.mu v * (|α i| ^ p * |setIndicator (P i) v| ^ p) =
        |α i| ^ p * G.lpMuNormPow p (setIndicator (P i)) := by
      rw [lpMuNormPow_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [heq, G.lpMuNormPow_setIndicator hp]

/-- **Block-indicator normalization on `S_{p,μ}`**: for any `P ∈ kWayPartitions V k`, `0 < p`,
and `∑ i, α i • setIndicator (P i) ∈ G.lpMuSphere p`, one has
`∑ i : Fin k, |α i| ^ p * G.vol (P i) = 1`. -/
theorem lpMuNormPow_sum_setIndicator_eq_one {p : ℝ} (hp : 0 < p) {k : ℕ}
    {P : Fin k → Finset V} (hP : P ∈ kWayPartitions V k) {α : Fin k → ℝ}
    (hsph : (∑ i : Fin k, α i • setIndicator (P i)) ∈ G.lpMuSphere p) :
    ∑ i : Fin k, |α i| ^ p * G.vol (P i) = 1 := by
  rw [← G.lpMuNormPow_sum_setIndicator hp (kWayPartitions_def (V := V) k ▸ hP).2 α]
  exact (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp).mp hsph

private theorem sum_rpow_card_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, u i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, u i ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne']
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ)⁻¹) u
      (fun _ _ ↦ inv_nonneg.mpr hc_pos.le) hw_sum hu hp
    simp only [← Finset.mul_sum] at hmean
    rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg hu),
      Real.inv_rpow hc_pos.le] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hc_pos.le p)
    have h1 : (s.card : ℝ) ^ p * ((s.card : ℝ) ^ p)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos p).ne'
    have h2 : (s.card : ℝ) ^ p * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub hc_pos, Real.rpow_one, div_eq_mul_inv]
    calc
      (∑ i ∈ s, u i) ^ p = (s.card : ℝ) ^ p * (((s.card : ℝ) ^ p)⁻¹ * (∑ i ∈ s, u i) ^ p) := by
        rw [← mul_assoc, h1, one_mul]
      _ ≤ (s.card : ℝ) ^ p * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ^ p) := hmul
      _ = (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, u i ^ p := by rw [← mul_assoc, h2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Real.zero_rpow hp0.ne']

private theorem edgeLovasz_rpow_sum_setIndicator_le {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {P : Fin k → Finset V} (hP : P ∈ kWayPartitions V k) (α : Fin k → ℝ)
    {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (∑ i : Fin k, α i • setIndicator (P i)) ^ p ≤
      (min G.maxEdgeCard k : ℝ) ^ (p - 1) *
        ∑ i : Fin k, |α i| ^ p * G.edgeCut e (P i) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdisj := (kWayPartitions_def (V := V) k ▸ hP).2
  let z : V → ℝ := ∑ i : Fin k, α i • setIndicator (P i)
  obtain ⟨t_e, ht_e⟩ := nonempty_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) z
  have ht_sub : t_e ∈ G.edgeSubdiff e z := by rwa [edgeSubdiff_def]
  have ht_bp : t_e ∈ G.edgeBasePolytope e := by
    rw [edgeBasePolytope_def]
    exact (mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e)
      (G.isSubmodular_edgeCut e)).mp ht_e |>.1
  have hnt_bp : -t_e ∈ basePolyhedron (G.edgeCut e) :=
    neg_mem_basePolyhedron_of_isSymmSubmodular (G.edgeCut_empty e) (G.isSymmSubmodular_edgeCut e)
      (edgeBasePolytope_def G e ▸ ht_bp)
  let I_e : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ (P i ∩ e).Nonempty)
  let b : Fin k → ℝ := fun i ↦ ∑ v ∈ P i, t_e v
  have hb_abs : ∀ i : Fin k, |b i| ≤ G.edgeCut e (P i) := fun i ↦ by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := hnt_bp.1 (P i)
      simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
      linarith
    · exact (edgeBasePolytope_def G e ▸ ht_bp).1 (P i)
  have hb_zero : ∀ i : Fin k, i ∉ I_e → b i = 0 := fun i hi ↦ by
    have hem : P i ∩ e = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    refine Finset.sum_eq_zero fun v hv ↦ G.apply_eq_zero_of_mem_edgeSubdiff ht_sub fun hve ↦ ?_
    have hmem : v ∈ P i ∩ e := Finset.mem_inter.mpr ⟨hv, hve⟩
    rw [hem] at hmem; exact Finset.notMem_empty v hmem
  have hfe_eq : G.edgeLovasz e z = ∑ i ∈ I_e, α i * b i := by
    rw [edgeLovasz_def, ← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff ht_e]
    have h1 : (∑ v : V, z v * t_e v) = ∑ i : Fin k, α i * b i := by
      trans ∑ v : V, ∑ i : Fin k, t_e v * (α i * setIndicator (P i) v)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp [z]; rw [mul_comm, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [b]; rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (P i))]
        · exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]; ring
        · intro v _ hv; simp [hv]
    rw [h1, ← Finset.sum_subset (Finset.subset_univ I_e)]
    intro i _ hi; rw [hb_zero i hi, mul_zero]
  have hcard_Ie : (I_e.card : ℝ) ≤ (min G.maxEdgeCard k : ℝ) := by
    refine le_min (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr ?_)
    · have hdisj_inter : (I_e : Set (Fin k)).PairwiseDisjoint (fun i ↦ P i ∩ e) :=
        fun i _ j _ hij ↦ (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
      have hcard_le : I_e.card ≤ (I_e.biUnion (fun i ↦ P i ∩ e)).card := by
        rw [Finset.card_biUnion hdisj_inter]
        simpa using Finset.sum_le_sum (f := fun _ ↦ 1) fun i hi ↦
          Nat.succ_le_of_lt (Finset.Nonempty.card_pos (Finset.mem_filter.mp hi).2)
      exact hcard_le.trans ((Finset.card_le_card
        (Finset.biUnion_subset.mpr fun i _ ↦ Finset.inter_subset_right)).trans
        (G.card_le_maxEdgeCard he))
    · exact (Finset.card_le_card (Finset.subset_univ I_e)).trans (by simp)
  have hfe_le : G.edgeLovasz e z ≤ ∑ i ∈ I_e, |α i| * |b i| := by
    rw [hfe_eq]
    exact (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul]))
  calc
    G.edgeLovasz e z ^ p ≤ (∑ i ∈ I_e, |α i| * |b i|) ^ p :=
      Real.rpow_le_rpow (G.edgeLovasz_nonneg e z) hfe_le hp0.le
    _ ≤ (I_e.card : ℝ) ^ (p - 1) * ∑ i ∈ I_e, (|α i| * |b i|) ^ p :=
      sum_rpow_card_bound I_e (fun i ↦ |α i| * |b i|)
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp
    _ ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) * ∑ i : Fin k, |α i| ^ p * G.edgeCut e (P i) := by
      have hpow_le : (I_e.card : ℝ) ^ (p - 1) ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_Ie (sub_nonneg.mpr hp)
      have hsum_le : ∑ i ∈ I_e, (|α i| * |b i|) ^ p ≤
          ∑ i : Fin k, |α i| ^ p * G.edgeCut e (P i) := by
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) p).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (abs_nonneg _) (hb_abs i) hp0.le).trans
            (Real.rpow_le_self_of_le_one (G.edgeCut_nonneg e _) (G.edgeCut_le_one e _) hp))
          (Real.rpow_nonneg (abs_nonneg _) p)
      exact mul_le_mul hpow_le hsum_le (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) p) (by positivity)

private theorem edgeLovasz_rpow_sum_setIndicator_le_of_isHomogeneous
    (hhom : G.IsHomogeneous) {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    {P : Fin k → Finset V} (hP : P ∈ kWayPartitions V k) (α : Fin k → ℝ)
    {e : Finset V} (he : e ∈ G.edges) :
    G.edgeLovasz e (∑ i : Fin k, α i • setIndicator (P i)) ^ p ≤
      (2 : ℝ) ^ (p - 1) * ∑ i : Fin k, |α i| ^ p * G.edgeCut e (P i) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdisj := (kWayPartitions_def (V := V) k ▸ hP).2
  have hhom_e := (G.isHomogeneous_def ▸ hhom) e he
  let z : V → ℝ := ∑ i : Fin k, α i • setIndicator (P i)
  have hne := G.nonempty_of_mem_edges he
  obtain ⟨u, hue, hu_sup⟩ := Finset.exists_mem_eq_sup' hne z
  obtain ⟨v, hve, hv_inf⟩ := Finset.exists_mem_eq_inf' hne z
  have hfe : G.edgeLovasz e z = z u - z v := by
    rw [G.edgeLovasz_of_isHomogeneous hhom he z, hu_sup, hv_inf]
  have hz_eval : ∀ w : V, ((∀ i : Fin k, w ∉ P i) → z w = 0) ∧
      ∀ i : Fin k, w ∈ P i → z w = α i := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun i hwi ↦ ?_⟩
    · dsimp [z]; rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hw j]
    · dsimp [z]; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [hwi]
      · intro j _ hji
        have hnot : w ∉ P j := fun hwj ↦ Finset.disjoint_left.mp (hdisj hji) hwj hwi
        simp [hnot]
      · intro hn; exact absurd (Finset.mem_univ i) hn
  have htwo : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    intro a b ha hb
    have h := sum_rpow_card_bound (Finset.univ : Finset (Fin 2)) (fun j ↦ if j = 0 then a else b)
      (fun j _ ↦ by fin_cases j <;> simp [ha, hb]) hp
    simpa [Fin.sum_univ_two] using h
  have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp)
  have hnonneg_sum : 0 ≤ ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (G.edgeCut_nonneg e _)
  by_cases hu : ∃ i : Fin k, u ∈ P i
  · obtain ⟨i, hui⟩ := hu
    have hzu : z u = α i := (hz_eval u).2 i hui
    by_cases hv : ∃ j : Fin k, v ∈ P j
    · obtain ⟨j, hvj⟩ := hv
      have hzv : z v = α j := (hz_eval v).2 j hvj
      by_cases hij : i = j
      · subst hij
        rw [hfe, hzu, hzv, sub_self, Real.zero_rpow hp0.ne']
        exact mul_nonneg (by positivity) hnonneg_sum
      · have hcut_i : G.edgeCut e (P i) = 1 := hhom_e (P i) ⟨u, Finset.mem_inter.mpr ⟨hui, hue⟩⟩
          ⟨v, Finset.mem_sdiff.mpr ⟨hve, fun hvi ↦ Finset.disjoint_left.mp (hdisj hij) hvi hvj⟩⟩
        have hcut_j : G.edgeCut e (P j) = 1 := hhom_e (P j) ⟨v, Finset.mem_inter.mpr ⟨hvj, hve⟩⟩
          ⟨u, Finset.mem_sdiff.mpr ⟨hue, fun huj ↦ Finset.disjoint_left.mp (hdisj hij) hui huj⟩⟩
        have hdiff_le : (z u - z v) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|α i| ^ p + |α j| ^ p) := by
          have hnn : 0 ≤ z u - z v := hfe ▸ G.edgeLovasz_nonneg e z
          calc
            (z u - z v) ^ p ≤ (|α i| + |α j|) ^ p := Real.rpow_le_rpow hnn
              (by rw [hzu, hzv]; exact (le_abs_self _).trans (abs_sub _ _)) hp0.le
            _ ≤ (2 : ℝ) ^ (p - 1) * (|α i| ^ p + |α j| ^ p) :=
              htwo _ _ (abs_nonneg _) (abs_nonneg _)
        have hpair_le : |α i| ^ p + |α j| ^ p ≤ ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) := by
          have hpair : |α i| ^ p + |α j| ^ p =
              ∑ r ∈ ({i, j} : Finset (Fin k)), |α r| ^ p * G.edgeCut e (P r) := by
            rw [Finset.sum_pair hij, hcut_i, hcut_j, mul_one, mul_one]
          rw [hpair]
          exact Finset.sum_le_univ_sum_of_nonneg fun r ↦
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (G.edgeCut_nonneg e _)
        rw [hfe]
        exact hdiff_le.trans (mul_le_mul_of_nonneg_left hpair_le (by positivity))
    · push Not at hv
      have hzv : z v = 0 := (hz_eval v).1 hv
      have hcut_i : G.edgeCut e (P i) = 1 := hhom_e (P i) ⟨u, Finset.mem_inter.mpr ⟨hui, hue⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨hve, hv i⟩⟩
      have hnn : 0 ≤ z u - z v := hfe ▸ G.edgeLovasz_nonneg e z
      have hsingle : |α i| ^ p ≤ ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) := by
        have heq : |α i| ^ p = |α i| ^ p * G.edgeCut e (P i) := by rw [hcut_i, mul_one]
        rw [heq]
        exact Finset.single_le_sum (fun r _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (G.edgeCut_nonneg e _))
          (Finset.mem_univ i)
      rw [hfe]
      calc
        (z u - z v) ^ p ≤ |α i| ^ p :=
          Real.rpow_le_rpow hnn (by rw [hzu, hzv, sub_zero]; exact le_abs_self _) hp0.le
        _ = 1 * |α i| ^ p := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (p - 1) * ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) :=
          mul_le_mul h1_le_2 hsingle (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
  · push Not at hu
    have hzu : z u = 0 := (hz_eval u).1 hu
    by_cases hv : ∃ j : Fin k, v ∈ P j
    · obtain ⟨j, hvj⟩ := hv
      have hzv : z v = α j := (hz_eval v).2 j hvj
      have hcut_j : G.edgeCut e (P j) = 1 := hhom_e (P j) ⟨v, Finset.mem_inter.mpr ⟨hvj, hve⟩⟩
        ⟨u, Finset.mem_sdiff.mpr ⟨hue, hu j⟩⟩
      have hnn : 0 ≤ z u - z v := hfe ▸ G.edgeLovasz_nonneg e z
      have hsingle : |α j| ^ p ≤ ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) := by
        have heq : |α j| ^ p = |α j| ^ p * G.edgeCut e (P j) := by rw [hcut_j, mul_one]
        rw [heq]
        exact Finset.single_le_sum (fun r _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (G.edgeCut_nonneg e _))
          (Finset.mem_univ j)
      rw [hfe]
      calc
        (z u - z v) ^ p ≤ |α j| ^ p := Real.rpow_le_rpow hnn
          (by rw [hzu, hzv, zero_sub, ← abs_neg]; exact le_abs_self _) hp0.le
        _ = 1 * |α j| ^ p := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (p - 1) * ∑ r : Fin k, |α r| ^ p * G.edgeCut e (P r) :=
          mul_le_mul h1_le_2 hsingle (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
    · push Not at hv
      have hzv : z v = 0 := (hz_eval v).1 hv
      rw [hfe, hzu, hzv, sub_self, Real.zero_rpow hp0.ne']
      exact mul_nonneg (by positivity) hnonneg_sum

private theorem minimaxEigenvalue_le_mul_cheegerConstant_of_edgeBound
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V)
    (hedge : ∀ {P : Fin k → Finset V}, P ∈ kWayPartitions V k → ∀ (α : Fin k → ℝ)
      {e : Finset V}, e ∈ G.edges →
      G.edgeLovasz e (∑ i : Fin k, α i • setIndicator (P i)) ^ p ≤
        C * ∑ i : Fin k, |α i| ^ p * G.edgeCut e (P i)) :
    G.minimaxEigenvalue p k ≤ C * G.cheegerConstant k := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hk hkV)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [G.minimaxEigenvalue_one_eq_zero hp, G.cheegerConstant_one, mul_zero]
  · obtain ⟨P, hP, hP_eq⟩ := G.exists_mem_kWayPartitions_eq_cheegerConstant hkV
    rcases (kWayPartitions_def (V := V) k ▸ hP) with ⟨hP_ne, hdisj⟩
    let b : Fin k → EuclideanSpace ℝ V := fun i ↦ WithLp.toLp 2 (setIndicator (P i))
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      obtain ⟨v, hvi⟩ := hP_ne i
      have hv : (∑ j : Fin k, g j • b j).ofLp v = 0 := by rw [hg]; rfl
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hv
      rw [Finset.sum_eq_single i] at hv
      · simpa [b, hvi] using hv
      · intro j _ hji
        have hnot : v ∉ P j := fun hvj ↦ Finset.disjoint_left.mp (hdisj hji) hvj hvi
        simp [b, hnot]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range b)
    have hfinW : Module.finrank ℝ W = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let A : Set (EuclideanSpace ℝ V) := (W : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p
    have hA_mem : A ∈ G.sphereGenusFamily p k := by
      rw [← hfinW]
      exact G.subspace_inter_mem_sphereGenusFamily hp0 W
    have hcut_le_cond : ∀ i : Fin k, G.cutVol (P i) ≤ G.cheegerConstant k * G.vol (P i) := by
      intro i
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hji : j ≠ i := by
        intro heq
        have hv_eq : (i.val + 1) % k = i.val := congrArg Fin.val heq
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hik : i.val + 1 = k := by omega
          rw [hik, Nat.mod_self] at hv_eq; omega
      obtain ⟨w, hwj⟩ := hP_ne j
      have hw_compl : w ∈ (P i)ᶜ := Finset.mem_compl.mpr fun hwi ↦
        Finset.disjoint_left.mp (hdisj hji) hwj hwi
      have hmin_pos : 0 < min (G.vol (P i)) (G.vol (P i)ᶜ) :=
        lt_min (G.vol_pos_of_nonempty (hP_ne i)) (G.vol_pos_of_nonempty ⟨w, hw_compl⟩)
      have hcv : G.cutVol (P i) = G.conductance (P i) * min (G.vol (P i)) (G.vol (P i)ᶜ) := by
        rw [conductance_def, div_mul_cancel₀ _ hmin_pos.ne']
      calc
        G.cutVol (P i) ≤ G.conductance (P i) * G.vol (P i) := by
          rw [hcv]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (G.conductance_nonneg _)
        _ ≤ G.maxBlockConductance P * G.vol (P i) :=
          mul_le_mul_of_nonneg_right (G.conductance_le_maxBlockConductance P i) (G.vol_nonneg _)
        _ = G.cheegerConstant k * G.vol (P i) := by rw [hP_eq]
    refine (G.minimaxEigenvalue_le_sSup hp hk hA_mem).trans ?_
    obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA_mem
    refine csSup_le ⟨G.pDirichlet p z₀.ofLp, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, ⟨hzW, hzS⟩, rfl⟩
    obtain ⟨α_fn, hα_fn⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzW
    have hz_ofLp : z.ofLp = ∑ i : Fin k, α_fn i • setIndicator (P i) := by
      ext v
      have hv := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp v) hα_fn.symm
      simpa [b, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply] using hv
    have hz_sph : (∑ i : Fin k, α_fn i • setIndicator (P i)) ∈ G.lpMuSphere p := by
      rw [lpMuSphereEuc_def, Set.mem_ofPred] at hzS
      rw [← hz_ofLp, lpMuSphere_def, Set.mem_ofPred]
      exact hzS
    have hnorm1 := G.lpMuNormPow_sum_setIndicator_eq_one hp0 hP hz_sph
    dsimp only
    rw [hz_ofLp, pDirichlet_def]
    calc
      ∑ e ∈ G.edges, G.edgeScale e *
          G.edgeLovasz e (∑ i : Fin k, α_fn i • setIndicator (P i)) ^ p
        ≤ ∑ e ∈ G.edges, G.edgeScale e *
            (C * ∑ i : Fin k, |α_fn i| ^ p * G.edgeCut e (P i)) :=
        Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge hP α_fn he)
          (G.edgeScale_nonneg e)
      _ = C * ∑ i : Fin k, |α_fn i| ^ p * G.cutVol (P i) := by
        trans ∑ e ∈ G.edges, ∑ i : Fin k, C * (|α_fn i| ^ p * (G.edgeScale e * G.edgeCut e (P i)))
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cutVol_def, Finset.mul_sum, Finset.mul_sum]
      _ ≤ C * ∑ i : Fin k, |α_fn i| ^ p * (G.cheegerConstant k * G.vol (P i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hcut_le_cond i) (Real.rpow_nonneg (abs_nonneg _) p)) hC
      _ = C * G.cheegerConstant k * ∑ i : Fin k, |α_fn i| ^ p * G.vol (P i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = C * G.cheegerConstant k := by rw [hnorm1, mul_one]

/-- **Upper `k`-way Cheeger inequality for submodular hypergraphs**: for `1 ≤ p` and
`1 ≤ k ≤ |V|`,
`G.minimaxEigenvalue p k ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) * G.cheegerConstant k`. -/
theorem minimaxEigenvalue_le_cheegerConstant {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    G.minimaxEigenvalue p k ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) * G.cheegerConstant k :=
  G.minimaxEigenvalue_le_mul_cheegerConstant_of_edgeBound hp
    (by positivity) hk hkV
    (fun hP α _ he ↦ G.edgeLovasz_rpow_sum_setIndicator_le hp hk hP α he)

/-- **Homogeneous upper `k`-way Cheeger inequality**: if `G.IsHomogeneous`, `1 ≤ p`, and
`1 ≤ k ≤ |V|`, then `G.minimaxEigenvalue p k ≤ (2 : ℝ) ^ (p - 1) * G.cheegerConstant k`. -/
theorem minimaxEigenvalue_le_cheegerConstant_of_isHomogeneous (hhom : G.IsHomogeneous)
    {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    G.minimaxEigenvalue p k ≤ (2 : ℝ) ^ (p - 1) * G.cheegerConstant k :=
  G.minimaxEigenvalue_le_mul_cheegerConstant_of_edgeBound hp (by positivity) hk hkV
    (fun hP α _ he ↦ G.edgeLovasz_rpow_sum_setIndicator_le_of_isHomogeneous hhom hp hP α he)

end IndicatorAndUpperCheeger

section UncrossingAndLowerCheeger

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- **Exact constant-`1` complement-mediant uncrossing (`2 ≤ m`)**: if `P ∈ kWayPartitions V m`
with `2 ≤ m` satisfies `G.expansion (P i) ≤ M` for all `i : Fin m`, then
`G.cheegerConstant m ≤ M`. -/
theorem cheegerConstant_le_max_expansion {m : ℕ} (hm : 2 ≤ m) {P : Fin m → Finset V}
    (hP : P ∈ kWayPartitions V m) {M : ℝ} (hM : ∀ i : Fin m, G.expansion (P i) ≤ M) :
    G.cheegerConstant m ≤ M := by
  classical
  rcases (kWayPartitions_def (V := V) m ▸ hP) with ⟨hP_ne, hdisj⟩
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ G.expansion (P ⟨0, by omega⟩) :=
      div_nonneg (G.cutVol_nonneg _) (G.vol_nonneg _)
    exact h0.trans (hM ⟨0, by omega⟩)
  by_cases hheavy : ∃ i₀ : Fin m, G.vol Finset.univ / 2 < G.vol (P i₀)
  · obtain ⟨i₀, hi₀⟩ := hheavy
    let J : Finset (Fin m) := Finset.univ.erase i₀
    let U : Finset V := J.biUnion P
    have hdisj_U : Disjoint (P i₀) U := Finset.disjoint_left.mpr fun v hvi₀ hvU ↦ by
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvU
      exact Finset.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj).symm) hvi₀ hvj
    have hU_sub : U ⊆ (P i₀)ᶜ := fun v hvU ↦
      Finset.mem_compl.mpr fun hvi₀ ↦ Finset.disjoint_left.mp hdisj_U hvi₀ hvU
    let j₁ : Fin m := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₁_mem : j₁ ∈ J := Finset.mem_erase.mpr ⟨by
      dsimp [j₁]
      split_ifs with h0
      · intro heq; have h1 : 1 = i₀.val := congrArg Fin.val heq; omega
      · intro heq; exact h0 (congrArg Fin.val heq).symm, Finset.mem_univ _⟩
    have hU_ne : U.Nonempty := by
      obtain ⟨w, hw⟩ := hP_ne j₁
      exact ⟨w, Finset.mem_biUnion.mpr ⟨j₁, hj₁_mem, hw⟩⟩
    have hvol_U_eq : G.vol U = ∑ j ∈ J, G.vol (P j) := by
      rw [vol_def, Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj hab)]
      rfl
    have hvol_U_lt : G.vol U < G.vol Finset.univ / 2 := by
      have h1 : G.vol U ≤ G.vol (P i₀)ᶜ := G.vol_mono hU_sub
      linarith [G.vol_add_vol_compl (P i₀)]
    let P' : Fin m → Finset V := fun i ↦ if i = i₀ then Uᶜ else P i
    have hPi₀_sub : P i₀ ⊆ Uᶜ := fun v hv ↦
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj_U hv)
    have hP'_mem : P' ∈ kWayPartitions V m := by
      rw [kWayPartitions_def]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp [P']
        split_ifs with hi
        · exact (hP_ne i₀).mono hPi₀_sub
        · exact hP_ne i
      · dsimp [P', Function.onFun]
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [hi, hj, ↓reduceIte]
        · exact absurd (hi.trans hj.symm) hij
        · exact Finset.disjoint_left.mpr fun v hvUc hvj ↦
            Finset.mem_compl.mp hvUc (Finset.mem_biUnion.mpr ⟨j,
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hvj⟩)
        · exact Finset.disjoint_left.mpr fun v hvi hvUc ↦
            Finset.mem_compl.mp hvUc (Finset.mem_biUnion.mpr ⟨i,
              Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hvi⟩)
        · exact hdisj hij
    refine (G.cheegerConstant_le_of_mem hP'_mem).trans ?_
    rw [G.maxBlockConductance_le_iff (by omega)]
    intro i
    dsimp [P']
    split_ifs with hi
    · rw [G.conductance_compl, G.conductance_eq_expansion_of_vol_le
        (by linarith [G.vol_add_vol_compl U]), expansion_def,
        div_le_iff₀ (G.vol_pos_of_nonempty hU_ne), hvol_U_eq, Finset.mul_sum]
      refine (G.cutVol_biUnion_le_sum J P).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hexp_j := hM j
      rwa [expansion_def, div_le_iff₀ (G.vol_pos_of_nonempty (hP_ne j))] at hexp_j
    · have hj_mem : i ∈ J := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hvol_i_lt : G.vol (P i) < G.vol Finset.univ / 2 :=
        lt_of_le_of_lt (G.vol_mono (Finset.subset_biUnion_of_mem P hj_mem)) hvol_U_lt
      rw [G.conductance_eq_expansion_of_vol_le (by linarith [G.vol_add_vol_compl (P i)])]
      exact hM i
  · push Not at hheavy
    refine (G.cheegerConstant_le_of_mem hP).trans ?_
    rw [G.maxBlockConductance_le_iff (by omega)]
    intro i
    have hle := hheavy i
    rw [G.conductance_eq_expansion_of_vol_le (by linarith [G.vol_add_vol_compl (P i)])]
    exact hM i

private theorem strongNodal_abs_restrict_props {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {D : Finset V} (hD : D ∈ G.strongNodalDomains x) :
    posSupport (fun v ↦ |restrictVec x D v|) = D ∧
      (fun v ↦ |restrictVec x D v|) ≠ 0 ∧
      D.Nonempty ∧
      G.pRayleigh p (fun v ↦ |restrictVec x D v|) ≤ lam := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let z : V → ℝ := fun v ↦ |restrictVec x D v|
  have hsupp_z : posSupport z = D := by
    ext v; rw [mem_posSupport_iff]; dsimp [z]
    rcases Finset.mem_union.mp (G.strongNodalDomains_def x ▸ hD) with hpos | hneg
    · have hsub := (G.isMaxConnComponent_def _ _ ▸
        (G.mem_posStrongNodalDomains_iff x D).mp hpos).2.1
      by_cases hv : v ∈ D
      · simp [hv,
          abs_pos.mpr ((mem_posSupport_iff x v).mp (hsub hv)).ne']
      · simp [hv]
    · have hsub := (G.isMaxConnComponent_def _ _ ▸
        (G.mem_negStrongNodalDomains_iff x D).mp hneg).2.1
      by_cases hv : v ∈ D
      · simp [hv,
          abs_pos.mpr ((mem_negSupport_iff x v).mp (hsub hv)).ne]
      · simp [hv]
  have hD_ne : D.Nonempty := by
    rcases Finset.mem_union.mp (G.strongNodalDomains_def x ▸ hD) with hpos | hneg
    · exact (G.isMaxConnComponent_def _ _ ▸ (G.mem_posStrongNodalDomains_iff x D).mp hpos).1
    · exact (G.isMaxConnComponent_def _ _ ▸ (G.mem_negStrongNodalDomains_iff x D).mp hneg).1
  have hz_ne : z ≠ 0 := by
    obtain ⟨w, hw⟩ := hD_ne
    intro hz0
    have hw_pos : 0 < z w := (mem_posSupport_iff z w).mp (hsupp_z.symm ▸ hw)
    rw [congrFun hz0 w] at hw_pos; exact lt_irrefl 0 hw_pos
  have hz_pm : z = restrictVec x D ∨ z = -restrictVec x D := by
    rcases Finset.mem_union.mp (G.strongNodalDomains_def x ▸ hD) with hpos | hneg
    · left; ext v; dsimp [z]
      by_cases hv : v ∈ D
      · rw [restrictVec_of_mem x hv, abs_of_pos ((mem_posSupport_iff x v).mp
          ((G.isMaxConnComponent_def _ _ ▸
            (G.mem_posStrongNodalDomains_iff x D).mp hpos).2.1 hv))]
      · simp [restrictVec_of_notMem x hv]
    · right; ext v; dsimp [z, Pi.neg_apply]
      by_cases hv : v ∈ D
      · rw [restrictVec_of_mem x hv, abs_of_neg ((mem_negSupport_iff x v).mp
          ((G.isMaxConnComponent_def _ _ ▸
            (G.mem_negStrongNodalDomains_iff x D).mp hneg).2.1 hv))]
      · simp [restrictVec_of_notMem x hv]
  have hz_ray : G.pRayleigh p z ≤ lam := by
    have hray_eq : G.pRayleigh p z = G.pRayleigh p (restrictVec x D) := by
      rcases hz_pm with h1 | h2
      · rw [h1]
      · rw [h2, G.pRayleigh_neg]
    have hmem_sp : WithLp.toLp 2 (restrictVec x D) ∈ G.strongNodalSpace x := by
      rw [strongNodalSpace_def]
      exact Submodule.subset_span ⟨D, hD, rfl⟩
    have hQ_le := G.pDirichlet_le_of_mem_strongNodalSpace hp heig hmem_sp
    have hr_ne : restrictVec x D ≠ 0 := by
      intro hr0
      rcases hz_pm with h1 | h2
      · exact hz_ne (by rw [h1, hr0])
      · exact hz_ne (by rw [h2, hr0, neg_zero])
    rw [hray_eq, pRayleigh_def, div_le_iff₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hr_ne)]
    exact hQ_le
  exact ⟨hsupp_z, hz_ne, hD_ne, hz_ray⟩

private theorem cheegerConstant_le_of_isEigenpair_aux {p lam C : ℝ} (hp : 1 ≤ p) (hC : 0 < C)
    {x : V → ℝ} (heig : G.IsEigenpair p lam x)
    (hthr : ∀ {z : V → ℝ}, (∀ v, 0 ≤ z v) → z ≠ 0 → posSupport z ≠ Finset.univ →
      ∃ θ : ℝ, 0 ≤ θ ∧ (posSupport (fun v ↦ z v - θ)).Nonempty ∧
        posSupport (fun v ↦ z v - θ) ⊆ posSupport z ∧
        G.expansion (posSupport (fun v ↦ z v - θ)) ≤
          C * G.maxDegRatio ^ (1 - 1 / p) * (G.pRayleigh p z) ^ (1 / p)) :
    (1 / G.maxDegRatio) ^ (p - 1) *
      (G.cheegerConstant (G.strongNodalDomains x).card / C) ^ p ≤ lam := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlam_eq := G.rayleigh_eq_of_isEigenpair hp heig
  have hlam_nn : 0 ≤ lam := hlam_eq ▸ G.pRayleigh_nonneg p x
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, x u₀ ≠ 0 := by
    by_contra! h0; exact (isEigenpair_def G p lam x ▸ heig).1 (funext h0)
  have hneV : Nonempty V := ⟨u₀⟩
  let m := (G.strongNodalDomains x).card
  by_cases hm2 : 2 ≤ m
  · rcases eq_or_lt_of_le G.maxDegRatio_nonneg with htau0 | htau_pos
    · have hm1 : 1 ≤ m := by omega
      have hmV : m ≤ Fintype.card V := G.card_strongNodalDomains_le_card x
      obtain ⟨P₀, hP₀, hP₀_eq⟩ := G.exists_mem_kWayPartitions_eq_cheegerConstant hmV
      have hhm0 : G.cheegerConstant m = 0 := by
        apply le_antisymm _ (G.cheegerConstant_nonneg m)
        rw [← hP₀_eq, G.maxBlockConductance_le_iff hm1]
        intro i
        exact (G.conductance_le_maxDegRatio (P₀ i)).trans htau0.symm.le
      rw [hhm0, zero_div, Real.zero_rpow hp0.ne', mul_zero]
      exact hlam_nn
    · let eqv : Fin m ≃ G.strongNodalDomains x :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (G.strongNodalDomains x))).symm
      let A : Fin m → Finset V := fun i ↦ (eqv i).1
      have hA_mem : ∀ i : Fin m, A i ∈ G.strongNodalDomains x := fun i ↦ (eqv i).2
      have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
        G.pairwiseDisjoint_strongNodalDomains x (hA_mem i) (hA_mem j)
          (Subtype.val_injective.ne (eqv.injective.ne hij))
      let M : ℝ := C * G.maxDegRatio ^ (1 - 1 / p) * lam ^ (1 / p)
      have hex_B : ∀ i : Fin m, ∃ B : Finset V, B.Nonempty ∧ B ⊆ A i ∧ G.expansion B ≤ M := by
        intro i
        obtain ⟨hsupp_z, hz_ne, _, hz_ray⟩ :=
          G.strongNodal_abs_restrict_props hp heig (hA_mem i)
        let z : V → ℝ := fun v ↦ |restrictVec x (A i) v|
        have hz_nn : ∀ v, 0 ≤ z v := fun _ ↦ abs_nonneg _
        have hsupp_ne : posSupport z ≠ Finset.univ := by
          rw [hsupp_z]
          let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hji : j ≠ i := by
            dsimp [j]; split_ifs with h0
            · intro h; have h1 : 1 = i.val := congrArg Fin.val h; omega
            · intro h; exact h0 (congrArg Fin.val h).symm
          obtain ⟨_, _, hAj_ne, _⟩ := G.strongNodal_abs_restrict_props hp heig (hA_mem j)
          obtain ⟨w, hw⟩ := hAj_ne
          intro huniv
          exact Finset.disjoint_left.mp (hA_disj hji) hw (huniv ▸ Finset.mem_univ w)
        obtain ⟨θ, _, hB_ne, hB_sub, hB_exp⟩ := hthr hz_nn hz_ne hsupp_ne
        refine ⟨posSupport (fun v ↦ z v - θ), hB_ne, hsupp_z ▸ hB_sub, hB_exp.trans ?_⟩
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (G.pRayleigh_nonneg p z) hz_ray (div_nonneg zero_le_one hp0.le))
          (mul_nonneg hC.le (Real.rpow_nonneg htau_pos.le _))
      choose B hB_ne hB_sub hB_exp using hex_B
      have hB_part : B ∈ kWayPartitions V m := by
        rw [kWayPartitions_def]
        exact ⟨hB_ne, fun i j hij ↦ (hA_disj hij).mono (hB_sub i) (hB_sub j)⟩
      have hhm_le : G.cheegerConstant m ≤ M :=
        G.cheegerConstant_le_max_expansion hm2 hB_part hB_exp
      have hdiv_le : G.cheegerConstant m / C ≤ G.maxDegRatio ^ (1 - 1 / p) * lam ^ (1 / p) := by
        rw [div_le_iff₀ hC]; dsimp [M] at hhm_le; linarith
      have hrpow := Real.rpow_le_rpow (div_nonneg (G.cheegerConstant_nonneg m) hC.le) hdiv_le hp0.le
      rw [Real.mul_rpow (Real.rpow_nonneg htau_pos.le _) (Real.rpow_nonneg hlam_nn _),
        ← Real.rpow_mul htau_pos.le, ← Real.rpow_mul hlam_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
      have hexp_tau : (1 - 1 / p) * p = p - 1 := by field_simp
      rw [hexp_tau] at hrpow
      rw [one_div, Real.inv_rpow htau_pos.le,
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos htau_pos (p - 1))]
      exact hrpow
  · have hm_pos : 0 < m := by
      rcases lt_trichotomy (x u₀) 0 with hlt | h0 | hgt
      · have hu_neg : u₀ ∈ negSupport x := (mem_negSupport_iff x u₀).mpr hlt
        exact Finset.card_pos.mpr ⟨G.connCompOf (negSupport x) u₀ hu_neg,
          G.strongNodalDomains_def x ▸ Finset.mem_union_right _
            ((G.mem_negStrongNodalDomains_iff x _).mpr (G.isMaxConnComponent_connCompOf hu_neg))⟩
      · exact absurd h0 hu₀
      · have hu_pos : u₀ ∈ posSupport x := (mem_posSupport_iff x u₀).mpr hgt
        exact Finset.card_pos.mpr ⟨G.connCompOf (posSupport x) u₀ hu_pos,
          G.strongNodalDomains_def x ▸ Finset.mem_union_left _
            ((G.mem_posStrongNodalDomains_iff x _).mpr (G.isMaxConnComponent_connCompOf hu_pos))⟩
    have hm1 : (G.strongNodalDomains x).card = 1 := by omega
    rw [hm1, G.cheegerConstant_one, zero_div, Real.zero_rpow hp0.ne', mul_zero]
    exact hlam_nn

/-- **Nodal-count lower Cheeger inequality for submodular hypergraphs**: for `1 ≤ p` and any
`p`-Laplacian eigenpair `(lam, x)` with `m = (G.strongNodalDomains x).card`,
`(1 / G.maxDegRatio) ^ (p - 1) * (G.cheegerConstant m / p) ^ p ≤ lam`. -/
theorem cheegerConstant_le_of_isEigenpair {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) :
    (1 / G.maxDegRatio) ^ (p - 1) *
      (G.cheegerConstant (G.strongNodalDomains x).card / p) ^ p ≤ lam :=
  G.cheegerConstant_le_of_isEigenpair_aux hp (zero_lt_one.trans_le hp) heig
    (fun hz_nn hz_ne hsupp_ne ↦ G.exists_threshold_expansion_le hp hz_nn hz_ne hsupp_ne)

/-- **Homogeneous nodal-count lower Cheeger inequality**: if `G.IsHomogeneous`, `1 ≤ p`, and
`G.IsEigenpair p lam x`, then with `m = (G.strongNodalDomains x).card`,
`(2 / G.maxDegRatio) ^ (p - 1) * (G.cheegerConstant m / p) ^ p ≤ lam`. -/
theorem cheegerConstant_le_of_isEigenpair_of_isHomogeneous (hhom : G.IsHomogeneous)
    {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ} (heig : G.IsEigenpair p lam x) :
    (2 / G.maxDegRatio) ^ (p - 1) *
      (G.cheegerConstant (G.strongNodalDomains x).card / p) ^ p ≤ lam := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hraw := G.cheegerConstant_le_of_isEigenpair_aux hp
    (div_pos hp0 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 - 1 / p))) heig
    (fun hz_nn hz_ne hsupp_ne ↦
      G.exists_threshold_expansion_le_of_isHomogeneous hhom hp hz_nn hz_ne hsupp_ne)
  refine le_trans ?_ hraw
  have h2_eq : (G.cheegerConstant (G.strongNodalDomains x).card /
      (p / (2 : ℝ) ^ (1 - 1 / p))) ^ p =
      (2 : ℝ) ^ (p - 1) * (G.cheegerConstant (G.strongNodalDomains x).card / p) ^ p := by
    have hdiv : G.cheegerConstant (G.strongNodalDomains x).card / (p / (2 : ℝ) ^ (1 - 1 / p)) =
        (2 : ℝ) ^ (1 - 1 / p) * (G.cheegerConstant (G.strongNodalDomains x).card / p) := by
      field_simp
    rw [hdiv, Real.mul_rpow (by positivity) (div_nonneg (G.cheegerConstant_nonneg _) hp0.le),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (1 - 1 / p) * p = p - 1 := by field_simp
    rw [hexp]
  have htau_eq : (2 / G.maxDegRatio) ^ (p - 1) =
      (1 / G.maxDegRatio) ^ (p - 1) * (2 : ℝ) ^ (p - 1) := by
    have hdiv : 2 / G.maxDegRatio = (1 / G.maxDegRatio) * 2 := by ring
    rw [hdiv, Real.mul_rpow (div_nonneg zero_le_one G.maxDegRatio_nonneg) (by norm_num)]
  rw [h2_eq, htau_eq]
  exact le_of_eq (by ring)

/-- **Two-sided higher-order Cheeger inequalities for submodular hypergraphs**: for `1 ≤ p`,
`1 ≤ k ≤ |V|`, and any `k`-th eigenpair `G.IsEigenpair p (G.minimaxEigenvalue p k) x` with
`m_k = (G.strongNodalDomains x).card`,
`(1 / G.maxDegRatio) ^ (p - 1) * (G.cheegerConstant m_k / p) ^ p ≤ G.minimaxEigenvalue p k` and
`G.minimaxEigenvalue p k ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) * G.cheegerConstant k`. -/
theorem cheeger_bounds_minimaxEigenvalue {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) {x : V → ℝ}
    (heig : G.IsEigenpair p (G.minimaxEigenvalue p k) x) :
    (1 / G.maxDegRatio) ^ (p - 1) *
        (G.cheegerConstant (G.strongNodalDomains x).card / p) ^ p ≤ G.minimaxEigenvalue p k ∧
      G.minimaxEigenvalue p k ≤ (min G.maxEdgeCard k : ℝ) ^ (p - 1) * G.cheegerConstant k :=
  ⟨G.cheegerConstant_le_of_isEigenpair hp heig, G.minimaxEigenvalue_le_cheegerConstant hp hk hkV⟩

/-- **Two-sided homogeneous higher-order Cheeger inequalities**: if `G.IsHomogeneous`, `1 ≤ p`,
`1 ≤ k ≤ |V|`, and `G.IsEigenpair p (G.minimaxEigenvalue p k) x` with
`m_k = (G.strongNodalDomains x).card`, then
`(2 / G.maxDegRatio) ^ (p - 1) * (G.cheegerConstant m_k / p) ^ p ≤ G.minimaxEigenvalue p k` and
`G.minimaxEigenvalue p k ≤ (2 : ℝ) ^ (p - 1) * G.cheegerConstant k`. -/
theorem cheeger_bounds_minimaxEigenvalue_of_isHomogeneous (hhom : G.IsHomogeneous)
    {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) {x : V → ℝ}
    (heig : G.IsEigenpair p (G.minimaxEigenvalue p k) x) :
    (2 / G.maxDegRatio) ^ (p - 1) *
        (G.cheegerConstant (G.strongNodalDomains x).card / p) ^ p ≤ G.minimaxEigenvalue p k ∧
      G.minimaxEigenvalue p k ≤ (2 : ℝ) ^ (p - 1) * G.cheegerConstant k :=
  ⟨G.cheegerConstant_le_of_isEigenpair_of_isHomogeneous hhom hp heig,
    G.minimaxEigenvalue_le_cheegerConstant_of_isHomogeneous hhom hp hk hkV⟩

end UncrossingAndLowerCheeger

end SubmodularHypergraph
