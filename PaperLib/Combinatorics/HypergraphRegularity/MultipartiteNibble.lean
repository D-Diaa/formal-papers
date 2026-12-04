/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteSwitch

import PaperLib.Combinatorics.HypergraphRegularity.MultipartitePacking
import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteNibbleTail

/-!
# Weighted Rödl Nibble and Approximate Multipartite `K_r`-Decompositions

Iterates the single-round nibble tails from `MultipartiteNibbleTail` to construct a weighted
Rödl nibble matching with test sets (`exists_nibble_matching`), and combines it with
`exists_spread_fractional_clique_packing` to obtain approximate `K_r`-decompositions leaving
arbitrarily small maximum cross-degree `ε n` above `δ*_{K_r} + η`.
-/

namespace SimpleGraph

section NibbleHelpers

/-- One round of the weighted Rödl nibble, extracting a pairwise-disjoint matching `ℳ`, surviving
vertex set `X'`, and waste set `W` via a union bound over degree, test-survival, and waste tails. -/
private lemma exists_nibble_step {α : Type*} [DecidableEq α] {k M K : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ N_S : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1) (hγ0 : 0 < γ)
    (hγ_w : ∀ e, w e ≤ γ)
    (hγ_ε : (k : ℝ) ^ 2 * γ ≤ ε_d) (hγ_δ : 4 * δ * (k : ℝ) * γ ≤ ε_d)
    (hNS : 1 ≤ N_S)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ)
    (ℱ : Fin K → Finset α) (hℱ_sub : ∀ s, ℱ s ⊆ X)
    (hℱ_card : ∀ s, ((ℱ s).card : ℝ) ≤ N_S)
    (hℱ_inter : ∀ s e, (inc e ∩ ℱ s).card ≤ 1)
    (hprob : 2 * (X.card : ℝ) *
        Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) +
      (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10) +
        4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
        2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) < 1) :
    ∃ (ℳ : Finset (Fin M)) (X' W : Finset α),
      (∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) ∧
      X' ⊆ X ∧ W ⊆ X ∧
      (∀ e ∈ ℳ, Disjoint (inc e) X') ∧
      (∀ x ∈ X, x ∈ X' ∨ x ∈ W ∨ ∃ e ∈ ℳ, x ∈ inc e) ∧
      (∀ x ∈ X',
        1 - (1 + 10 * (k : ℝ) * δ) * ε_d ≤
          ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e),
            Real.exp (((k - 1 : ℕ) : ℝ) * δ) * w e ∧
        ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e),
          Real.exp (((k - 1 : ℕ) : ℝ) * δ) * w e ≤
          1 + (1 + 10 * (k : ℝ) * δ) * ε_d) ∧
      (∀ s : Fin K,
        ((ℱ s ∩ X').card : ℝ) ≤
          Real.exp (-δ * (1 - ε_d)) * ((ℱ s).card : ℝ) + δ ^ 2 * N_S) ∧
      (∀ s : Fin K, ((ℱ s ∩ W).card : ℝ) ≤ 18 * (k : ℝ) * δ ^ 2 * N_S) := by
  classical
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let q : Fin M → ℝ := fun e ↦ δ * w e
  let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ by
    have hne : (inc e).Nonempty := Finset.card_pos.mp (by rw [hinc_card e]; omega)
    rcases hne with ⟨y, hy⟩
    have hwy : w e ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f :=
      Finset.single_le_sum (fun f _ ↦ hw0 f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    have hdy := (hdeg y (hinc_sub e hy)).2
    dsimp only [q]; nlinarith
  let surv (ω : Fin M → Bool) (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
  let waste (ω : Fin M → Bool) (x : α) : Prop :=
    ∃ e : Fin M, ω e = true ∧ x ∈ inc e ∧
      ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
  let Bad : ({x : α // x ∈ X} ⊕ (Fin K ⊕ Fin K)) → (Fin M → Bool) → Prop
    | Sum.inl ⟨x, _⟩, ω => (1 + 10 * (k : ℝ) * δ) * ε_d <
        |Real.exp (((k - 1 : ℕ) : ℝ) * δ) *
          (∑ e ∈ Finset.univ.filter
            (fun e ↦ x ∈ inc e ∧ ∀ y ∈ (inc e).erase x, surv ω y), w e) - 1|
    | Sum.inr (Sum.inl s), ω =>
        Real.exp (-δ * (1 - ε_d)) * ((ℱ s).card : ℝ) + δ ^ 2 * N_S <
          ∑ x ∈ ℱ s, if surv ω x then (1 : ℝ) else 0
    | Sum.inr (Sum.inr s), ω =>
        18 * (k : ℝ) * δ ^ 2 * N_S < (((ℱ s).filter (waste ω)).card : ℝ)
  have hbad_sum : ∑ j ∈ (Finset.univ : Finset ({x : α // x ∈ X} ⊕ (Fin K ⊕ Fin K))),
      ∑ ω ∈ Finset.univ.filter (Bad j), prodDistWeight bw ω < 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ x : {x : α // x ∈ X},
        ∑ ω ∈ Finset.univ.filter (Bad (Sum.inl x)), prodDistWeight bw ω ≤
        2 * (X.card : ℝ) *
          Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) := by
      calc ∑ x : {x : α // x ∈ X},
            ∑ ω ∈ Finset.univ.filter (Bad (Sum.inl x)), prodDistWeight bw ω
          ≤ ∑ _x : {x : α // x ∈ X},
              2 * Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) :=
            Finset.sum_le_sum fun ⟨x, hx⟩ _ ↦
              nibble_deg_tail hk X inc hinc_sub hinc_card w hw0 hεd0 hεd_le hδ0 hδk hγ0 hγ_w
                hγ_ε hγ_δ hdeg hcodeg x hx
        _ = (X.card : ℝ) *
              (2 * Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = _ := by ring
    have h2 : ∑ s : Fin K,
        ∑ ω ∈ Finset.univ.filter (Bad (Sum.inr (Sum.inl s))), prodDistWeight bw ω ≤
        (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10)) := by
      calc ∑ s : Fin K,
            ∑ ω ∈ Finset.univ.filter (Bad (Sum.inr (Sum.inl s))), prodDistWeight bw ω
          ≤ ∑ _s : Fin K, 2 * Real.exp (-δ ^ 3 * N_S / 10) :=
            Finset.sum_le_sum fun s _ ↦
              nibble_test_survival_tail hk X inc hinc_sub hinc_card w hw0 hεd0 hεd_le hδ0 hδk
                hNS hdeg (ℱ s) (hℱ_sub s) (hℱ_card s) (hℱ_inter s)
        _ = (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ s : Fin K,
        ∑ ω ∈ Finset.univ.filter (Bad (Sum.inr (Sum.inr s))), prodDistWeight bw ω ≤
        (K : ℝ) * (4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
          2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) := by
      calc ∑ s : Fin K,
            ∑ ω ∈ Finset.univ.filter (Bad (Sum.inr (Sum.inr s))), prodDistWeight bw ω
          ≤ ∑ _s : Fin K,
              (4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
                2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) :=
            Finset.sum_le_sum fun s _ ↦
              nibble_waste_tail hk X inc hinc_sub hinc_card w hw0 hεd0 hεd_le hδ0 hδk hγ0 hNS
                hdeg hcodeg (ℱ s) (hℱ_sub s) (hℱ_card s) (hℱ_inter s)
        _ = (K : ℝ) * (4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
              2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨ω, hω⟩ := exists_good_of_prodDist_sum_lt_one
    (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b)
    (fun e ↦ sum_bernoulliBoolWeight (q e)) Finset.univ Bad hbad_sum
  let ℳ : Finset (Fin M) := Finset.univ.filter fun e : Fin M ↦
    ω e = true ∧ ∀ f : Fin M, f ≠ e → ω f = true → Disjoint (inc e) (inc f)
  let X' : Finset α := X.filter (surv ω)
  let W : Finset α := X.filter (waste ω)
  refine ⟨ℳ, X', W, ?_, Finset.filter_subset _ _, Finset.filter_subset _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    exact (Finset.mem_filter.mp he₁).2.2 e₂ hne.symm (Finset.mem_filter.mp he₂).2.1
  · intro e he
    refine Finset.disjoint_left.mpr fun x hxe hx' ↦ ?_
    have h1 := (Finset.mem_filter.mp hx').2 e hxe
    have h2 := (Finset.mem_filter.mp he).2.1
    rw [h1] at h2; cases h2
  · intro x hx
    by_cases hs : surv ω x
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hs⟩)
    · simp only [surv, not_forall, Bool.not_eq_false] at hs
      rcases hs with ⟨e, hxe, hωe⟩
      by_cases hcoll : ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hx, e, hωe, hxe, hcoll⟩))
      · push Not at hcoll
        exact Or.inr (Or.inr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωe, hcoll⟩, hxe⟩)
  · intro x hx'
    rcases Finset.mem_filter.mp hx' with ⟨hx, hsurv_x⟩
    have hgood := not_lt.mp (hω (Sum.inl ⟨x, hx⟩) (Finset.mem_univ _))
    have hfilt_eq : Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X' ∧ x ∈ inc e) =
        Finset.univ.filter
          (fun e : Fin M ↦ x ∈ inc e ∧ ∀ y ∈ (inc e).erase x, surv ω y) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, X']
      constructor
      · rintro ⟨hsub, hxe⟩
        exact ⟨hxe, fun y hy ↦ (Finset.mem_filter.mp (hsub (Finset.mem_of_mem_erase hy))).2⟩
      · rintro ⟨hxe, hall⟩
        refine ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨hinc_sub e hy, ?_⟩, hxe⟩
        by_cases hyx : y = x
        · exact hyx ▸ hsurv_x
        · exact hall y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    rw [hfilt_eq, ← Finset.mul_sum]
    have habs := abs_sub_le_iff.mp hgood
    exact ⟨by linarith, by linarith⟩
  · intro s
    have hgood := not_lt.mp (hω (Sum.inr (Sum.inl s)) (Finset.mem_univ _))
    have heq : ℱ s ∩ X' = (ℱ s).filter (surv ω) := by
      ext x; simp only [X', Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h3⟩ ↦ ⟨h1, hℱ_sub s h1, h3⟩⟩
    rw [heq]
    have hsum_eq : (∑ x ∈ ℱ s, if surv ω x then (1 : ℝ) else 0) =
        (((ℱ s).filter (surv ω)).card : ℝ) := by rw [Finset.sum_boole]
    linarith
  · intro s
    have hgood := not_lt.mp (hω (Sum.inr (Sum.inr s)) (Finset.mem_univ _))
    have heq : ℱ s ∩ W = (ℱ s).filter (waste ω) := by
      ext x; simp only [W, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h3⟩ ↦ ⟨h1, hℱ_sub s h1, h3⟩⟩
    rw [heq]; exact hgood

end NibbleHelpers

public section

/-- **Weighted Rödl nibble matching theorem with test sets**: on any `k`-uniform (`k ≥ 2`)
weighted hypergraph `(X, inc, w)` with vertex weights in `[1 - ε₀, 1 + ε₀]`, pair codegrees
and edge weights at most `γ ≤ C_scale / N_S`, and `K` test sets `ℱ s ⊆ X` of size at most `N_S`
each meeting every hyperedge in at most `1` vertex, there exists a pairwise-disjoint matching `ℳ`
leaving at most `ε * N_S` vertices uncovered in every test set `ℱ s`. -/
theorem exists_nibble_matching {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {C_scale : ℝ}, 1 ≤ C_scale → ∃ N₀ : ℝ, 1 ≤ N₀ ∧
      ∀ {α : Type*} [DecidableEq α] {M K : ℕ}
        (X : Finset α) (inc : Fin M → Finset α) (w : Fin M → ℝ)
        (ℱ : Fin K → Finset α) {γ N_S : ℝ},
        N₀ ≤ N_S → 0 < γ → N_S * γ ≤ C_scale →
        (X.card : ℝ) + (K : ℝ) ≤ N_S ^ 4 →
        (∀ e, inc e ⊆ X) → (∀ e, (inc e).card = k) →
        (∀ e, 0 ≤ w e) → (∀ e, w e ≤ γ) →
        (∀ x ∈ X, 1 - ε₀ ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
          ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε₀) →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
          ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ) →
        (∀ s, ℱ s ⊆ X) → (∀ s, ((ℱ s).card : ℝ) ≤ N_S) →
        (∀ s e, (inc e ∩ ℱ s).card ≤ 1) →
        ∃ ℳ : Finset (Fin M),
          (∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) ∧
          ∀ s, (((ℱ s).filter fun x ↦ ∀ e ∈ ℳ, x ∉ inc e).card : ℝ) ≤
            ε * N_S := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_1 : ε' ≤ 1 := min_le_right _ _
  have hlog_pos : 0 < Real.log (3 / ε') := Real.log_pos (by
    rw [one_lt_div hε'_pos]; linarith)
  let L_tot : ℝ := 2 * Real.log (3 / ε') + 1
  have hL_pos : 1 ≤ L_tot := by dsimp only [L_tot]; linarith
  have hexp_L : Real.exp (-(3 / 4 : ℝ) * L_tot) ≤ ε' / 3 := by
    have h1 : -(3 / 4 : ℝ) * L_tot ≤ -Real.log (3 / ε') := by dsimp only [L_tot]; linarith
    calc Real.exp (-(3 / 4 : ℝ) * L_tot)
        ≤ Real.exp (-Real.log (3 / ε')) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (Real.log (3 / ε')))⁻¹ := Real.exp_neg _
      _ = (3 / ε')⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε' / 3 := by field_simp
  obtain ⟨T, hT_pos, hT1, hT2⟩ : ∃ T : ℕ, 1 ≤ T ∧
      10 * (k : ℝ) * L_tot ≤ (T : ℝ) ∧ 40 * (k : ℝ) * L_tot ^ 2 / ε' ≤ (T : ℝ) := by
    refine ⟨max 1 (max (Nat.ceil (10 * (k : ℝ) * L_tot))
      (Nat.ceil (40 * (k : ℝ) * L_tot ^ 2 / ε'))), le_max_left _ _, ?_, ?_⟩
    · exact (Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have hT_rpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  let δ : ℝ := L_tot / (T : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hTδ : (T : ℝ) * δ = L_tot := by dsimp only [δ]; field_simp
  have hδk : 10 * (k : ℝ) * δ ≤ 1 := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_one hT_rpos]; exact hT1
  have herr_tot : 19 * (k : ℝ) * L_tot * δ ≤ ε' / 2 := by
    have h1 : 40 * (k : ℝ) * L_tot ^ 2 ≤ (T : ℝ) * ε' := (div_le_iff₀ hε'_pos).mp hT2
    have h2 : 19 * (k : ℝ) * L_tot * δ = 19 * (k : ℝ) * L_tot ^ 2 / (T : ℝ) := by
      dsimp only [δ]; ring
    rw [h2, div_le_iff₀ hT_rpos]
    have hpos : 0 ≤ (k : ℝ) * L_tot ^ 2 := by positivity
    linarith only [h1, hpos]
  let ε₀ : ℝ := (1 / 4 : ℝ) / (1 + 10 * (k : ℝ) * δ) ^ T
  have hε₀_pos : 0 < ε₀ := by positivity
  let S_max : ℝ := Real.exp ((k : ℝ) * L_tot)
  have hS_max1 : 1 ≤ S_max := Real.one_le_exp (by positivity)
  refine ⟨ε₀, hε₀_pos, fun {C_scale} hC ↦ ?_⟩
  let c_exp : ℝ :=
    min (min (δ * ε₀ ^ 2 / (20 * S_max * C_scale)) (δ ^ 3 / 10))
      (min ((k : ℝ) * δ / (18 * (2 + (k : ℝ) * S_max * C_scale))) ((k : ℝ) * δ ^ 2 / 2))
  have hc_pos : 0 < c_exp := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  let N₀ : ℝ := max 1 (max (1000 / c_exp ^ 5) ((k : ℝ) ^ 2 * S_max * C_scale / ε₀))
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro α _ M K X inc w ℱ γ N_S hN_S hγ0 hNC hXK hinc_sub hinc_card hw0 hwγ hdeg hcodeg
    hℱ_sub hℱ_card hℱ_inter
  have hNS1 : 1 ≤ N_S := (le_max_left _ _).trans hN_S
  have hNS_pos : 0 < N_S := by linarith only [hNS1]
  have hNS_exp : 1000 / c_exp ^ 5 ≤ N_S :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN_S
  have hNS_γ : (k : ℝ) ^ 2 * S_max * C_scale / ε₀ ≤ N_S :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN_S
  have hexp_lt : 8 * N_S ^ 4 * Real.exp (-c_exp * N_S) < 1 := by
    have hpow := Real.pow_div_factorial_le_exp (c_exp * N_S) (by positivity) 5
    have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num
    rw [hfac] at hpow
    have h1 : (c_exp * N_S) ^ 5 / 120 ≤ Real.exp (c_exp * N_S) := hpow
    have h2 : Real.exp (-c_exp * N_S) = 1 / Real.exp (c_exp * N_S) := by
      rw [neg_mul, Real.exp_neg, one_div]
    rw [h2, mul_one_div, div_lt_one (Real.exp_pos _)]
    have h3 : 1000 ≤ N_S * c_exp ^ 5 := (div_le_iff₀ (by positivity)).mp hNS_exp
    have h4 : 8 * N_S ^ 4 * 120 < (c_exp * N_S) ^ 5 := by
      have heq : (c_exp * N_S) ^ 5 = (N_S * c_exp ^ 5) * N_S ^ 4 := by ring
      have hp4 : 0 < N_S ^ 4 := pow_pos hNS_pos 4
      have h960 : (960 : ℝ) < N_S * c_exp ^ 5 := by linarith only [h3]
      calc 8 * N_S ^ 4 * 120 = 960 * N_S ^ 4 := by ring
        _ < (N_S * c_exp ^ 5) * N_S ^ 4 := mul_lt_mul_of_pos_right h960 hp4
        _ = (c_exp * N_S) ^ 5 := heq.symm
    linarith only [h1, h4]
  have hind : ∀ t : ℕ, t ≤ T →
      let ε_t : ℝ := (1 + 10 * (k : ℝ) * δ) ^ t * ε₀
      let scale_t : ℝ := Real.exp ((t : ℝ) * ((k - 1 : ℕ) : ℝ) * δ)
      ∃ (ℳ : Finset (Fin M)) (X_t W_cum : Finset α),
        (∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) ∧
        X_t ⊆ X ∧ (∀ e ∈ ℳ, Disjoint (inc e) X_t) ∧
        (∀ x ∈ X, x ∈ X_t ∨ x ∈ W_cum ∨ ∃ e ∈ ℳ, x ∈ inc e) ∧
        (∀ x ∈ X_t,
          1 - ε_t ≤
            ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X_t ∧ x ∈ inc e),
              scale_t * w e ∧
          ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X_t ∧ x ∈ inc e), scale_t * w e ≤
            1 + ε_t) ∧
        (∀ s : Fin K, ((ℱ s ∩ X_t).card : ℝ) ≤
          Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * δ) * N_S + (t : ℝ) * δ ^ 2 * N_S) ∧
        (∀ s : Fin K,
          ((ℱ s ∩ W_cum).card : ℝ) ≤ (t : ℝ) * (18 * (k : ℝ) * δ ^ 2 * N_S)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, X, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, subset_rfl,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun x hx ↦ Or.inl hx, ?_, ?_, ?_⟩
      · intro x hx
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, Real.exp_zero]
        have hfeq : Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X ∧ x ∈ inc e) =
            Finset.univ.filter (fun e : Fin M ↦ x ∈ inc e) := by
          ext e; simp [hinc_sub e]
        rw [hfeq]; exact hdeg x hx
      · intro s
        simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul, add_zero]
        rw [Finset.inter_eq_left.mpr (hℱ_sub s)]; exact hℱ_card s
      · intro s; simp
    | succ t ih =>
      intro htT
      obtain ⟨ℳ, X_t, W_cum, hℳ_disj, hXt_sub, hℳ_Xt, hcov, hdeg_t, hsurv_t, hwaste_t⟩ :=
        ih (Nat.le_of_succ_le htT)
      let ε_t : ℝ := (1 + 10 * (k : ℝ) * δ) ^ t * ε₀
      let scale_t : ℝ := Real.exp ((t : ℝ) * ((k - 1 : ℕ) : ℝ) * δ)
      have hεt_pos : 0 < ε_t := by positivity
      have hbase1 : (1 : ℝ) ≤ 1 + 10 * (k : ℝ) * δ := by
        have : 0 ≤ 10 * (k : ℝ) * δ := by positivity
        linarith only [this]
      have hεt_ge : ε₀ ≤ ε_t := by
        have hpow : (1 : ℝ) ≤ (1 + 10 * (k : ℝ) * δ) ^ t := one_le_pow₀ hbase1
        calc ε₀ = 1 * ε₀ := (one_mul _).symm
          _ ≤ (1 + 10 * (k : ℝ) * δ) ^ t * ε₀ :=
              mul_le_mul_of_nonneg_right hpow hε₀_pos.le
      have hεt_le : ε_t ≤ 1 / 4 := by
        have hpow : (1 + 10 * (k : ℝ) * δ) ^ t ≤ (1 + 10 * (k : ℝ) * δ) ^ T :=
          pow_le_pow_right₀ hbase1 (Nat.le_of_succ_le htT)
        calc ε_t ≤ (1 + 10 * (k : ℝ) * δ) ^ T * ε₀ :=
              mul_le_mul_of_nonneg_right hpow hε₀_pos.le
          _ = 1 / 4 := by dsimp only [ε₀]; field_simp
      have hscale_le : scale_t ≤ S_max := by
        refine Real.exp_le_exp.mpr ?_
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_succ_le htT
        calc (t : ℝ) * ((k - 1 : ℕ) : ℝ) * δ
            ≤ (T : ℝ) * (k : ℝ) * δ := by
              have h1 := mul_le_mul ht_le hk1 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 hδ0.le
          _ = (k : ℝ) * L_tot := by rw [← hTδ]; ring
      let γ_t : ℝ := scale_t * γ
      have hγt_pos : 0 < γ_t := by positivity
      have hNγt : N_S * γ_t ≤ S_max * C_scale := by
        calc N_S * γ_t = scale_t * (N_S * γ) := by dsimp only [γ_t]; ring
          _ ≤ S_max * C_scale := mul_le_mul hscale_le hNC (by positivity) (by positivity)
      have hγt_ε : (k : ℝ) ^ 2 * γ_t ≤ ε_t := by
        have h1 : (k : ℝ) ^ 2 * S_max * C_scale ≤ N_S * ε₀ :=
          (div_le_iff₀ hε₀_pos).mp hNS_γ
        have h2 : (k : ℝ) ^ 2 * γ_t * N_S ≤ ε₀ * N_S :=
          calc (k : ℝ) ^ 2 * γ_t * N_S
              = (k : ℝ) ^ 2 * (N_S * γ_t) := by ring
            _ ≤ (k : ℝ) ^ 2 * (S_max * C_scale) :=
                mul_le_mul_of_nonneg_left hNγt (by positivity)
            _ = (k : ℝ) ^ 2 * S_max * C_scale := by ring
            _ ≤ N_S * ε₀ := h1
            _ = ε₀ * N_S := mul_comm _ _
        exact (le_of_mul_le_mul_right h2 hNS_pos).trans hεt_ge
      have hγt_δ : 4 * δ * (k : ℝ) * γ_t ≤ ε_t := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hsq : (2 : ℝ) * 2 ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul hk2 hk2 (by positivity) (by positivity)
          rw [sq]; linarith only [hsq]
        have h4 : 4 * δ * (k : ℝ) ≤ (k : ℝ) ^ 2 :=
          calc 4 * δ * (k : ℝ)
              ≤ 10 * (k : ℝ) * δ := by
                have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg hk_pos.le hδ0.le
                linarith only [hkδ]
            _ ≤ 1 := hδk
            _ ≤ (k : ℝ) ^ 2 := hk_ge1
        exact (mul_le_mul_of_nonneg_right h4 hγt_pos.le).trans hγt_ε
      let Act := Finset.univ.filter fun e : Fin M ↦ inc e ⊆ X_t
      let eAct : Fin Act.card ≃ Act := Act.equivFin.symm
      let inc_t : Fin Act.card → Finset α := fun i ↦ inc (eAct i).1
      let w_t : Fin Act.card → ℝ := fun i ↦ scale_t * w (eAct i).1
      have hsum_act : ∀ P : Fin M → Prop, ∀ [DecidablePred P],
          ∑ i ∈ Finset.univ.filter (fun i : Fin Act.card ↦ P (eAct i).1), w_t i =
            ∑ e ∈ Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X_t ∧ P e),
              scale_t * w e := by
        intro P _
        refine Finset.sum_bij (fun i _ ↦ (eAct i).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (eAct i).2).2, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq; exact eAct.injective (Subtype.ext heq)
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨_, hsub, hPe⟩
          let e' : Act := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩
          refine ⟨eAct.symm e',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e'] using hPe⟩,
            by simp [e']⟩
      have hprob_t : 2 * (X_t.card : ℝ) *
            Real.exp (-((k : ℝ) * δ * ε_t) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ_t)) +
          (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10) +
            4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t))) +
            2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) < 1 := by
        have he1 : Real.exp (-((k : ℝ) * δ * ε_t) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ_t)) ≤
            Real.exp (-c_exp * N_S) := by
          refine Real.exp_le_exp.mpr ?_
          have hsimp : ((k : ℝ) * δ * ε_t) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ_t) =
              δ * ε_t ^ 2 / (20 * γ_t) := by
            have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
            have hδne : δ ≠ 0 := hδ0.ne'
            have hγne : γ_t ≠ 0 := hγt_pos.ne'
            field_simp
          rw [neg_div, hsimp]
          have hlb : c_exp * N_S ≤ δ * ε_t ^ 2 / (20 * γ_t) := by
            have hc1 : c_exp ≤ δ * ε₀ ^ 2 / (20 * S_max * C_scale) :=
              (min_le_left _ _).trans (min_le_left _ _)
            have hεsq : ε₀ ^ 2 ≤ ε_t ^ 2 := pow_le_pow_left₀ hε₀_pos.le hεt_ge 2
            calc c_exp * N_S
                ≤ (δ * ε₀ ^ 2 / (20 * S_max * C_scale)) * N_S :=
                  mul_le_mul_of_nonneg_right hc1 hNS_pos.le
              _ = δ * ε₀ ^ 2 * N_S / (20 * (S_max * C_scale)) := by ring
              _ ≤ δ * ε₀ ^ 2 * N_S / (20 * (N_S * γ_t)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (by linarith only [hNγt])
              _ = δ * ε₀ ^ 2 / (20 * γ_t) := by
                  have hNne : N_S ≠ 0 := hNS_pos.ne'
                  field_simp
              _ ≤ δ * ε_t ^ 2 / (20 * γ_t) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hεsq hδ0.le) (by positivity)
          linarith only [hlb]
        have he2 : Real.exp (-δ ^ 3 * N_S / 10) ≤ Real.exp (-c_exp * N_S) := by
          refine Real.exp_le_exp.mpr ?_
          have hc2 : c_exp ≤ δ ^ 3 / 10 := (min_le_left _ _).trans (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hc2 hNS_pos.le
          linarith only [hmul]
        have he3 : Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t))) ≤
            Real.exp (-c_exp * N_S) := by
          refine Real.exp_le_exp.mpr ?_
          have hc3 : c_exp ≤ (k : ℝ) * δ / (18 * (2 + (k : ℝ) * S_max * C_scale)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hden : 18 * (2 + (k : ℝ) * N_S * γ_t) ≤
              18 * (2 + (k : ℝ) * S_max * C_scale) := by
            have hk_mul := mul_le_mul_of_nonneg_left hNγt hk_pos.le
            linarith only [hk_mul]
          have hlb : c_exp * N_S ≤
              (k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t)) := by
            calc c_exp * N_S
                ≤ ((k : ℝ) * δ / (18 * (2 + (k : ℝ) * S_max * C_scale))) * N_S :=
                  mul_le_mul_of_nonneg_right hc3 hNS_pos.le
              _ = (k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * S_max * C_scale)) := by ring
              _ ≤ (k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have heq : -(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t)) =
              -((k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t))) := by ring
          linarith only [hlb, heq]
        have he4 : Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2) ≤ Real.exp (-c_exp * N_S) := by
          refine Real.exp_le_exp.mpr ?_
          have hc4 : c_exp ≤ (k : ℝ) * δ ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hc4 hNS_pos.le
          linarith only [hmul]
        have hXt_card : (X_t.card : ℝ) ≤ (X.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hXt_sub
        have hexp_nn : 0 ≤ Real.exp (-c_exp * N_S) := Real.exp_nonneg _
        calc 2 * (X_t.card : ℝ) *
              Real.exp (-((k : ℝ) * δ * ε_t) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ_t)) +
            (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10) +
              4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t))) +
              2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2))
            ≤ 2 * (X.card : ℝ) * Real.exp (-c_exp * N_S) +
              (K : ℝ) * (8 * Real.exp (-c_exp * N_S)) := by
              have hA : 2 * (X_t.card : ℝ) *
                  Real.exp (-((k : ℝ) * δ * ε_t) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ_t)) ≤
                  2 * (X.card : ℝ) * Real.exp (-c_exp * N_S) :=
                mul_le_mul (by linarith only [hXt_card]) he1 (Real.exp_nonneg _) (by positivity)
              have hB : (K : ℝ) * (2 * Real.exp (-δ ^ 3 * N_S / 10) +
                  4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ_t))) +
                  2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) ≤
                  (K : ℝ) * (8 * Real.exp (-c_exp * N_S)) :=
                mul_le_mul_of_nonneg_left (by linarith only [he2, he3, he4]) (Nat.cast_nonneg K)
              linarith only [hA, hB]
          _ ≤ 8 * ((X.card : ℝ) + (K : ℝ)) * Real.exp (-c_exp * N_S) := by
              have hXnn : (0 : ℝ) ≤ (X.card : ℝ) * Real.exp (-c_exp * N_S) :=
                mul_nonneg (Nat.cast_nonneg X.card) hexp_nn
              linarith only [hXnn]
          _ ≤ 8 * N_S ^ 4 * Real.exp (-c_exp * N_S) := by
              exact mul_le_mul_of_nonneg_right (by linarith only [hXK]) hexp_nn
          _ < 1 := hexp_lt
      obtain ⟨ℳ_s, X_next, W_s, hℳs_disj, hXn_sub, hWs_sub, hℳs_Xn, hcov_s, hdeg_next,
          hsurv_next, hwaste_next⟩ := exists_nibble_step hk X_t inc_t
        (fun i ↦ (Finset.mem_filter.mp (eAct i).2).2) (fun i ↦ hinc_card (eAct i).1)
        w_t (fun i ↦ mul_nonneg (Real.exp_nonneg _) (hw0 (eAct i).1))
        hεt_pos hεt_le hδ0 hδk hγt_pos (fun i ↦ mul_le_mul_of_nonneg_left (hwγ (eAct i).1)
          (Real.exp_nonneg _)) hγt_ε hγt_δ hNS1
        (fun x hx ↦ by
          rw [hsum_act (fun e ↦ x ∈ inc e)]; exact hdeg_t x hx)
        (fun x hx y hy hxy ↦ by
          rw [hsum_act (fun e ↦ x ∈ inc e ∧ y ∈ inc e)]
          have hsub_f :
              Finset.univ.filter (fun e : Fin M ↦
                inc e ⊆ X_t ∧ x ∈ inc e ∧ y ∈ inc e) ⊆
              Finset.univ.filter (fun e : Fin M ↦ x ∈ inc e ∧ y ∈ inc e) :=
            fun e he ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
          calc ∑ e ∈ Finset.univ.filter (fun e ↦
                inc e ⊆ X_t ∧ x ∈ inc e ∧ y ∈ inc e), scale_t * w e
              ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e),
                  scale_t * w e :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_f
                  fun e _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hw0 e)
            _ = scale_t *
                  ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ γ_t := mul_le_mul_of_nonneg_left (hcodeg x (hXt_sub hx) y (hXt_sub hy) hxy)
                (Real.exp_nonneg _))
        (fun s ↦ ℱ s ∩ X_t) (fun _ ↦ Finset.inter_subset_right)
        (fun s ↦ le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
          (hℱ_card s))
        (fun s i ↦
          (Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)).trans
          (hℱ_inter s (eAct i).1))
        hprob_t
      let ℳ_new : Finset (Fin M) := ℳ_s.image (fun i ↦ (eAct i).1)
      refine ⟨ℳ ∪ ℳ_new, X_next, W_cum ∪ W_s, ?_,
        hXn_sub.trans hXt_sub, ?_, ?_, ?_, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact hℳ_disj e₁ h1 e₂ h2 hne
        · rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
          exact (hℳ_Xt e₁ h1).mono_right (Finset.mem_filter.mp (eAct i₂).2).2
        · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
          exact ((hℳ_Xt e₂ h2).mono_right (Finset.mem_filter.mp (eAct i₁).2).2).symm
        · rcases Finset.mem_image.mp h1 with ⟨i₁, hi₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨i₂, hi₂, rfl⟩
          exact hℳs_disj i₁ hi₁ i₂ hi₂
            (fun heq ↦ hne (congrArg (fun i ↦ (eAct i).1) heq))
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (hℳ_Xt e h1).mono_right hXn_sub
        · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
          exact hℳs_Xn i hi
      · intro x hx
        rcases hcov x hx with hxXt | hxW | ⟨e, he, hxe⟩
        · rcases hcov_s x hxXt with h1 | h2 | ⟨i, hi, hxi⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl (Finset.mem_union_right _ h2))
          · exact Or.inr (Or.inr ⟨(eAct i).1,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), hxi⟩)
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hxW))
        · exact Or.inr (Or.inr ⟨e, Finset.mem_union_left _ he, hxe⟩)
      · intro x hx
        have hscale_succ : Real.exp (((t + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * δ) =
            Real.exp (((k - 1 : ℕ) : ℝ) * δ) * scale_t := by
          dsimp only [scale_t]; rw [← Real.exp_add]; congr 1; push_cast; ring
        have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X_next ∧ x ∈ inc e),
              Real.exp (((t + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * δ) * w e =
            ∑ i ∈ Finset.univ.filter (fun i : Fin Act.card ↦
                inc_t i ⊆ X_next ∧ x ∈ inc_t i),
              Real.exp (((k - 1 : ℕ) : ℝ) * δ) * w_t i := by
          simp_rw [hscale_succ, mul_assoc, ← Finset.mul_sum]
          congr 1
          have hfeq : Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X_next ∧ x ∈ inc e) =
              Finset.univ.filter (fun e : Fin M ↦
                inc e ⊆ X_t ∧ (inc e ⊆ X_next ∧ x ∈ inc e)) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans hXn_sub, h1, h2⟩,
              fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
          rw [Finset.mul_sum, hfeq, ← hsum_act (fun e ↦ inc e ⊆ X_next ∧ x ∈ inc e)]
        have hε_succ : (1 + 10 * (k : ℝ) * δ) ^ (t + 1) * ε₀ =
            (1 + 10 * (k : ℝ) * δ) * ε_t := by dsimp only [ε_t]; ring
        rw [hsum_eq, hε_succ]
        exact hdeg_next x hx
      · intro s
        have hinter : ℱ s ∩ X_t ∩ X_next = ℱ s ∩ X_next := by
          ext x; simp only [Finset.mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hXn_sub h3⟩, h3⟩⟩
        have h1 := hsurv_next s
        rw [hinter] at h1
        have hexp_mon : Real.exp (-δ * (1 - ε_t)) ≤ Real.exp (-(3 / 4 : ℝ) * δ) := by
          refine Real.exp_le_exp.mpr ?_
          have hsub : (3 / 4 : ℝ) ≤ 1 - ε_t := by linarith only [hεt_le]
          have hmul := mul_le_mul_of_nonneg_left hsub hδ0.le
          linarith only [hmul]
        have hexp_le1 : Real.exp (-(3 / 4 : ℝ) * δ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hδ0])
        have htdN_nn : 0 ≤ (t : ℝ) * δ ^ 2 * N_S :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg t) (sq_nonneg δ)) hNS_pos.le
        calc ((ℱ s ∩ X_next).card : ℝ)
            ≤ Real.exp (-δ * (1 - ε_t)) * ((ℱ s ∩ X_t).card : ℝ) + δ ^ 2 * N_S := h1
          _ ≤ Real.exp (-(3 / 4 : ℝ) * δ) *
                (Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * δ) * N_S + (t : ℝ) * δ ^ 2 * N_S) +
                δ ^ 2 * N_S := by
              have hmul :=
                mul_le_mul hexp_mon (hsurv_t s) (Nat.cast_nonneg _) (Real.exp_nonneg _)
              linarith only [hmul]
          _ ≤ Real.exp (-(3 / 4 : ℝ) * δ) *
                (Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * δ) * N_S) +
                1 * ((t : ℝ) * δ ^ 2 * N_S) + δ ^ 2 * N_S := by
              have hmul := mul_le_mul_of_nonneg_right hexp_le1 htdN_nn
              linarith only [hmul]
          _ = Real.exp (-(3 / 4 : ℝ) * ((t + 1 : ℕ) : ℝ) * δ) * N_S +
                ((t + 1 : ℕ) : ℝ) * δ ^ 2 * N_S := by
              have hexp_add : Real.exp (-(3 / 4 : ℝ) * δ) *
                  Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * δ) =
                  Real.exp (-(3 / 4 : ℝ) * ((t + 1 : ℕ) : ℝ) * δ) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [← mul_assoc, hexp_add]; push_cast; ring
      · intro s
        have hsub :
            ℱ s ∩ (W_cum ∪ W_s) ⊆ (ℱ s ∩ W_cum) ∪ (ℱ s ∩ X_t ∩ W_s) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxF, hxU⟩
          rcases Finset.mem_union.mp hxU with hW | hWs
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxF, hW⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxF, hWs_sub hWs⟩, hWs⟩)
        have hnat : (ℱ s ∩ (W_cum ∪ W_s)).card ≤
            (ℱ s ∩ W_cum).card + (ℱ s ∩ X_t ∩ W_s).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hR : ((ℱ s ∩ (W_cum ∪ W_s)).card : ℝ) ≤
            ((ℱ s ∩ W_cum).card : ℝ) + ((ℱ s ∩ X_t ∩ W_s).card : ℝ) := by
          exact_mod_cast hnat
        have h1 := hwaste_t s
        have h2 := hwaste_next s
        push_cast; linarith only [hR, h1, h2]
  obtain ⟨ℳ, X_T, W_cum, hℳ_disj, _, _, hcov, _, hsurv_T, hwaste_T⟩ := hind T le_rfl
  refine ⟨ℳ, hℳ_disj, fun s ↦ ?_⟩
  have hsub : (ℱ s).filter (fun x ↦ ∀ e ∈ ℳ, x ∉ inc e) ⊆
      (ℱ s ∩ X_T) ∪ (ℱ s ∩ W_cum) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxF, hnot⟩
    rcases hcov x (hℱ_sub s hxF) with h1 | h2 | ⟨e, he, hxe⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxF, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxF, h2⟩)
    · exact (hnot e he hxe).elim
  have hnat : ((ℱ s).filter fun x ↦ ∀ e ∈ ℳ, x ∉ inc e).card ≤
      (ℱ s ∩ X_T).card + (ℱ s ∩ W_cum).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hR : (((ℱ s).filter fun x ↦ ∀ e ∈ ℳ, x ∉ inc e).card : ℝ) ≤
      ((ℱ s ∩ X_T).card : ℝ) + ((ℱ s ∩ W_cum).card : ℝ) := by exact_mod_cast hnat
  have h1 := hsurv_T s
  have h2 := hwaste_T s
  have h3 : Real.exp (-(3 / 4 : ℝ) * (T : ℝ) * δ) = Real.exp (-(3 / 4 : ℝ) * L_tot) := by
    congr 1; rw [mul_assoc, hTδ]
  rw [h3] at h1
  have h4 : (T : ℝ) * δ ^ 2 * N_S + (T : ℝ) * (18 * (k : ℝ) * δ ^ 2 * N_S) ≤
      19 * (k : ℝ) * L_tot * δ * N_S := by
    have heq : (T : ℝ) * δ ^ 2 * N_S + (T : ℝ) * (18 * (k : ℝ) * δ ^ 2 * N_S) =
        (1 + 18 * (k : ℝ)) * ((T : ℝ) * δ) * δ * N_S := by ring
    rw [heq, hTδ]
    have hcoeff : 1 + 18 * (k : ℝ) ≤ 19 * (k : ℝ) := by linarith only [hk2]
    have hLδN : 0 ≤ L_tot * δ * N_S := by positivity
    calc (1 + 18 * (k : ℝ)) * L_tot * δ * N_S
        = (1 + 18 * (k : ℝ)) * (L_tot * δ * N_S) := by ring
      _ ≤ (19 * (k : ℝ)) * (L_tot * δ * N_S) := mul_le_mul_of_nonneg_right hcoeff hLδN
      _ = 19 * (k : ℝ) * L_tot * δ * N_S := by ring
  have h5 : Real.exp (-(3 / 4 : ℝ) * L_tot) * N_S ≤ (ε' / 3) * N_S :=
    mul_le_mul_of_nonneg_right hexp_L hNS_pos.le
  have h6 : 19 * (k : ℝ) * L_tot * δ * N_S ≤ (ε' / 2) * N_S :=
    mul_le_mul_of_nonneg_right herr_tot hNS_pos.le
  have h7 : ε' * N_S ≤ ε * N_S := mul_le_mul_of_nonneg_right hε'_le hNS_pos.le
  have hε'N : 0 ≤ ε' * N_S := mul_nonneg hε'_pos.le hNS_pos.le
  linarith only [hR, h1, h2, h4, h5, h6, h7, hε'N]

/-- **Approximate multipartite `K_r`-decomposition theorem**: above `δ*_{K_r} + η`, every
sufficiently large `K_r`-divisible `r`-partite graph `G` on `Fin r × Fin n` admits an edge-disjoint
`K_r`-packing `D ≤ G` (`D.HasPureCliqueDecomp r`) whose leftover `G \ D` has maximum cross-degree
at most `ε n` between every pair of distinct parts. -/
theorem exists_approx_clique_decomp {r : ℕ} (hr : 3 ≤ r) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
        (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        ∃ D : SimpleGraph (Fin r × Fin n),
          D ≤ G ∧ D.HasPureCliqueDecomp r ∧
          ∀ [DecidableRel (G \ D).Adj] (i j : Fin r), j ≠ i → ∀ u : Fin n,
            ((G \ D).crossDegree (multipartitePart r n j) (i, u) : ℝ) ≤ ε * (n : ℝ) := by
  classical
  have hk : 2 ≤ r.choose 2 := by
    rw [Nat.choose_two_right]
    have h6 : 6 ≤ r * (r - 1) := Nat.mul_le_mul hr (show 2 ≤ r - 1 by omega)
    omega
  obtain ⟨ε₀, hε₀_pos, hNibble_all⟩ := exists_nibble_matching hk hε
  obtain ⟨C, N_pack, hC_pos, hPack⟩ := exists_spread_fractional_clique_packing hr hη hε₀_pos
  obtain ⟨N_nib, hN_nib1, hNibble⟩ := hNibble_all (C_scale := max C 1) (le_max_right _ _)
  refine ⟨max (max N_pack (Nat.ceil N_nib + 1)) (2 * r + 2), ?_⟩
  intro n hn G _ hdiv hmin
  have hn_pack : N_pack ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_nib : N_nib ≤ (n : ℝ) := by
    have h1 : Nat.ceil N_nib + 1 ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
    exact (Nat.le_ceil N_nib).trans (by exact_mod_cast (by omega : Nat.ceil N_nib ≤ n))
  have hn_2r : 2 * r + 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨w, hw0, _, hw_le, hw_deg⟩ := hPack hn_pack G hdiv hmin
  let X : Finset (Sym2 (Fin r × Fin n)) := G.edgeFinset
  let M : ℕ := (G.cliqueFinset r).card
  let eK : Fin M ≃ {K : Finset (Fin r × Fin n) // K ∈ G.cliqueFinset r} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let inc : Fin M → Finset (Sym2 (Fin r × Fin n)) :=
    fun e ↦ G.edgeFinset.filter (fun x ↦ ∀ v ∈ x, v ∈ (eK e).1)
  let w_hyp : Fin M → ℝ := fun e ↦ w (eK e).1
  let K_test : ℕ := Fintype.card (Fin r × Fin r × Fin n)
  let eTest : Fin K_test ≃ Fin r × Fin r × Fin n := (Fintype.equivFin _).symm
  let ℱ : Fin K_test → Finset (Sym2 (Fin r × Fin n)) := fun s ↦
    let p := eTest s
    if p.1 = p.2.1 then ∅
    else G.edgeFinset.filter (fun x ↦ (p.1, p.2.2) ∈ x ∧ ∃ v : Fin n, (p.2.1, v) ∈ x)
  have hXK : (X.card : ℝ) + (K_test : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hXsub : X ⊆ (Finset.univ : Finset ((Fin r × Fin n) × (Fin r × Fin n))).image
        (fun p ↦ s(p.1, p.2)) := fun x _ ↦ by
      induction x with | _ u v => exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
    have hXnat : X.card ≤ r * n * (r * n) :=
      (Finset.card_le_card hXsub).trans (Finset.card_image_le.trans (by simp [Fintype.card_prod]))
    have hKnat : K_test = r * (r * n) := by simp [K_test, Fintype.card_prod]
    have hXr : (X.card : ℝ) ≤ (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have h1 : (X.card : ℝ) ≤ ((r * n * (r * n) : ℕ) : ℝ) := Nat.cast_le.mpr hXnat
      push_cast at h1; linarith
    have hKr : (K_test : ℝ) = (r : ℝ) ^ 2 * (n : ℝ) := by
      rw [hKnat]; push_cast; ring
    have hr_n : (2 * (r : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ n)
    have h2r2 : 2 * (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (r : ℝ) ^ 2 * (n : ℝ) ^ 2 + (r : ℝ) ^ 2 * (n : ℝ) ≤
        2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r : ℝ)]
    have h2 : 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2r2 (sq_nonneg _)
    linarith
  have hinc_card : ∀ e : Fin M, (inc e).card = r.choose 2 := fun e ↦ by
    rcases mem_cliqueFinset_iff.mp (eK e).2 with ⟨hKcl, hKcard⟩
    have hbij : (inc e).card = ((eK e).1.powersetCard 2).card := by
      refine Finset.card_bij (fun x _ ↦ x.toFinset) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxG, hxK⟩
        refine Finset.mem_powersetCard.mpr ⟨fun v hv ↦ hxK v (Sym2.mem_toFinset.mp hv), ?_⟩
        induction x with | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp hxG)
        exact Sym2.card_toFinset_of_not_isDiag s(u, v) (Sym2.mk_isDiag_iff.not.mpr huv)
      · intro x₁ hx₁ x₂ hx₂ heq
        induction x₁ with | _ u₁ v₁ =>
        induction x₂ with | _ u₂ v₂ =>
        simp only [Sym2.toFinset_mk_eq] at heq
        have hne₁ : u₁ ≠ v₁ :=
          G.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp hx₁).1)
        have hne₂ : u₂ ≠ v₂ :=
          G.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp hx₂).1)
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset _) :=
          heq ▸ Finset.mem_insert_self u₁ {v₁}
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset _) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        rcases Finset.mem_insert.mp hu₁ with rfl | h1
        · rcases Finset.mem_insert.mp hv₁ with h2 | h2
          · exact (hne₁ h2.symm).elim
          · rw [Finset.mem_singleton.mp h2]
        · rw [Finset.mem_singleton.mp h1] at hne₁ ⊢
          rcases Finset.mem_insert.mp hv₁ with rfl | h2
          · exact Sym2.eq_swap
          · exact (hne₁ (Finset.mem_singleton.mp h2).symm).elim
      · intro t ht
        rcases Finset.mem_powersetCard.mp ht with ⟨htK, htcard⟩
        rcases Finset.card_eq_two.mp htcard with ⟨u, v, huv, rfl⟩
        have huK : u ∈ (eK e).1 := htK (Finset.mem_insert_self _ _)
        have hvK : v ∈ (eK e).1 := htK (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hadj : G.Adj u v := hKcl huK hvK huv
        refine ⟨s(u, v), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun z hz ↦ ?_⟩,
          Sym2.toFinset_mk_eq⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    rw [hbij, Finset.card_powersetCard, hKcard]
  have hw_le_γ : ∀ e : Fin M, w_hyp e ≤ C / (n : ℝ) := fun e ↦ by
    refine (hw_le (eK e).1).trans ?_
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (r - 2) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (r - 2) := pow_le_pow_right₀ hn_ge1 (by omega)
    exact div_le_div_of_nonneg_left hC_pos.le hn_pos hpow
  have hdeg_hyp : ∀ x ∈ X,
      1 - ε₀ ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w_hyp e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w_hyp e ≤ 1 + ε₀ := by
    intro x hx
    have hxG : x ∈ G.edgeFinset := hx
    have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w_hyp e =
        ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ x, v ∈ K), w K := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_attach (G.cliqueFinset r)]
      refine Fintype.sum_equiv eK _ _ fun e ↦ ?_
      simp only [w_hyp, inc, Finset.mem_filter, hxG, true_and]
    rw [hsum_eq]
    have hbd := hw_deg x hx
    exact ⟨hbd.1, by linarith⟩
  have hcodeg_hyp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w_hyp e ≤
        C / (n : ℝ) := by
    intro x hx y hy hxy
    induction x with | _ u₁ v₁ =>
    induction y with | _ u₂ v₂ =>
    let S_xy : Finset (Fin r × Fin n) := {u₁, v₁, u₂, v₂}
    have hS3 : 3 ≤ S_xy.card := by
      have hne₁ : u₁ ≠ v₁ := G.ne_of_adj (mem_edgeFinset.mp hx)
      have hne₂ : u₂ ≠ v₂ := G.ne_of_adj (mem_edgeFinset.mp hy)
      by_cases hu₂ : u₂ ∈ ({u₁, v₁} : Finset _)
      · have hv₂ : v₂ ∉ ({u₁, v₁} : Finset _) := by
          intro hv₂
          rcases Finset.mem_insert.mp hu₂ with rfl | h1 <;>
            rcases Finset.mem_insert.mp hv₂ with h2 | h2
          · exact hne₂ h2.symm
          · rw [Finset.mem_singleton.mp h2] at hxy; exact hxy rfl
          · rw [Finset.mem_singleton.mp h1, h2] at hxy; exact hxy Sym2.eq_swap
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne₂
            exact hne₂ rfl
        have hsub : insert v₂ ({u₁, v₁} : Finset _) ⊆ S_xy := by
          intro z hz; simp only [S_xy, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hcard3 : (insert v₂ ({u₁, v₁} : Finset _)).card = 3 := by
          rw [Finset.card_insert_of_notMem hv₂, Finset.card_pair hne₁]
        exact hcard3 ▸ Finset.card_le_card hsub
      · have hsub : insert u₂ ({u₁, v₁} : Finset _) ⊆ S_xy := by
          intro z hz; simp only [S_xy, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hcard3 : (insert u₂ ({u₁, v₁} : Finset _)).card = 3 := by
          rw [Finset.card_insert_of_notMem hu₂, Finset.card_pair hne₁]
        exact hcard3 ▸ Finset.card_le_card hsub
    let E_xy :=
      Finset.univ.filter (fun e : Fin M ↦ s(u₁, v₁) ∈ inc e ∧ s(u₂, v₂) ∈ inc e)
    have hSsub : ∀ e ∈ E_xy, S_xy ⊆ (eK e).1 := fun e he z hz ↦ by
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      simp only [S_xy, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (Finset.mem_filter.mp h1).2 _ (Sym2.mem_mk_left _ _)
      · exact (Finset.mem_filter.mp h1).2 _ (Sym2.mem_mk_right _ _)
      · exact (Finset.mem_filter.mp h2).2 _ (Sym2.mem_mk_left _ _)
      · exact (Finset.mem_filter.mp h2).2 _ (Sym2.mem_mk_right _ _)
    by_cases hEne : E_xy.Nonempty
    · rcases hEne with ⟨e₀, he₀⟩
      have hSsub₀ : S_xy ⊆ (eK e₀).1 := hSsub e₀ he₀
      let I_xy : Finset (Fin r) := S_xy.image Prod.fst
      have hI_card : I_xy.card = S_xy.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
        have h1 := hdiv.1.card_inter_part_eq_one (eK e₀).2 a.1
        have ha' : a ∈ (eK e₀).1 ∩ multipartitePart r n a.1 :=
          Finset.mem_inter.mpr ⟨hSsub₀ ha, mem_multipartitePart_iff.mpr rfl⟩
        have hb' : b ∈ (eK e₀).1 ∩ multipartitePart r n a.1 :=
          Finset.mem_inter.mpr ⟨hSsub₀ hb, mem_multipartitePart_iff.mpr hab.symm⟩
        exact Finset.card_le_one.mp h1.le a ha' b hb'
      let Rest : Finset (Fin r) := Finset.univ \ I_xy
      have hRest_le : Rest.card ≤ r - 3 := by
        have h1 : Rest.card = r - I_xy.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        omega
      have hex_pt : ∀ (e : Fin M) (i : Fin r),
          ∃ u : Fin n, (i, u) ∈ (eK e).1 := fun e i ↦ by
        rcases Finset.card_eq_one.mp (hdiv.1.card_inter_part_eq_one (eK e).2 i) with
          ⟨⟨i', u⟩, hu⟩
        have hmem := Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self (i', u))
        rcases (mem_multipartitePart_iff.mp hmem.2).symm with rfl
        exact ⟨u, hmem.1⟩
      choose pt hpt using hex_pt
      have hcard_Exy : E_xy.card ≤ n ^ (r - 3) := by
        have h1 : E_xy.card ≤ Fintype.card (Rest → Fin n) := by
          refine Finset.card_le_card_of_injOn (fun e i ↦ pt e i.1)
            (fun _ _ ↦ Finset.mem_univ _) ?_
          intro e₁ he₁ e₂ he₂ heq
          have hS1 : S_xy ⊆ (eK e₁).1 := hSsub e₁ he₁
          have hS2 : S_xy ⊆ (eK e₂).1 := hSsub e₂ he₂
          have hKe : (eK e₁).1 = (eK e₂).1 := by
            ext ⟨i, u⟩
            have hpt_eq : pt e₁ i = pt e₂ i := by
              by_cases hi : i ∈ I_xy
              · rcases Finset.mem_image.mp hi with ⟨⟨i', w⟩, hwS, rfl⟩
                have h1 := Finset.card_le_one.mp (hdiv.1.card_inter_part_eq_one (eK e₁).2 i').le
                  (i', pt e₁ i')
                  (Finset.mem_inter.mpr ⟨hpt e₁ i', mem_multipartitePart_iff.mpr rfl⟩)
                  (i', w) (Finset.mem_inter.mpr ⟨hS1 hwS, mem_multipartitePart_iff.mpr rfl⟩)
                have h2 := Finset.card_le_one.mp (hdiv.1.card_inter_part_eq_one (eK e₂).2 i').le
                  (i', pt e₂ i')
                  (Finset.mem_inter.mpr ⟨hpt e₂ i', mem_multipartitePart_iff.mpr rfl⟩)
                  (i', w) (Finset.mem_inter.mpr ⟨hS2 hwS, mem_multipartitePart_iff.mpr rfl⟩)
                exact ((Prod.mk.inj h1).2).trans ((Prod.mk.inj h2).2).symm
              · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
            have hiff : ∀ e : Fin M, (i, u) ∈ (eK e).1 ↔ u = pt e i := fun e ↦ by
              constructor
              · intro hmem
                have := Finset.card_le_one.mp (hdiv.1.card_inter_part_eq_one (eK e).2 i).le
                  (i, u) (Finset.mem_inter.mpr ⟨hmem, mem_multipartitePart_iff.mpr rfl⟩)
                  (i, pt e i) (Finset.mem_inter.mpr ⟨hpt e i, mem_multipartitePart_iff.mpr rfl⟩)
                exact (Prod.mk.inj this).2
              · rintro rfl; exact hpt e i
            rw [hiff e₁, hiff e₂, hpt_eq]
          exact eK.injective (Subtype.ext hKe)
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h1
        exact h1.trans (Nat.pow_le_pow_right (by omega) hRest_le)
      calc ∑ e ∈ E_xy, w_hyp e
          ≤ ∑ _e ∈ E_xy, C / (n : ℝ) ^ (r - 2) :=
            Finset.sum_le_sum fun e _ ↦ hw_le (eK e).1
        _ = (E_xy.card : ℝ) * (C / (n : ℝ) ^ (r - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n ^ (r - 3) : ℕ) : ℝ) * (C / (n : ℝ) ^ (r - 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Exy) (by positivity)
        _ = C / (n : ℝ) := by
            push_cast
            have hpow : (n : ℝ) ^ (r - 2) = (n : ℝ) ^ (r - 3) * (n : ℝ) := by
              rw [← pow_succ]; congr 1; omega
            rw [hpow]
            have hne : (n : ℝ) ^ (r - 3) ≠ 0 := pow_ne_zero _ hn_pos.ne'
            field_simp
    · change ∑ e ∈ E_xy, w_hyp e ≤ C / (n : ℝ)
      rw [Finset.not_nonempty_iff_eq_empty.mp hEne]; simp only [Finset.sum_empty]; positivity
  have hℱ_sub : ∀ s : Fin K_test, ℱ s ⊆ X := fun s ↦ by
    dsimp only [ℱ]
    split_ifs
    · exact Finset.empty_subset _
    · exact Finset.filter_subset _ _
  have hedge_eq : ∀ {i j : Fin r} (_ : i ≠ j) {u v : Fin n} {x : Sym2 (Fin r × Fin n)},
      (i, u) ∈ x → (j, v) ∈ x → x = s((i, u), (j, v)) := by
    intro i j hij u v x h1 h2
    induction x with | _ a b =>
    rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h2' | h2'
    · exact (hij (congrArg Prod.fst h2').symm).elim
    · rw [h2']
    · rw [h2']; exact Sym2.eq_swap
    · exact (hij (congrArg Prod.fst h2').symm).elim
  have hℱ_card : ∀ s : Fin K_test, ((ℱ s).card : ℝ) ≤ (n : ℝ) := fun s ↦ by
    dsimp only [ℱ]
    split_ifs with heq
    · simp
    · have hsub : G.edgeFinset.filter
          (fun x ↦ ((eTest s).1, (eTest s).2.2) ∈ x ∧
            ∃ v : Fin n, ((eTest s).2.1, v) ∈ x) ⊆
          Finset.univ.image
            (fun v : Fin n ↦ s(((eTest s).1, (eTest s).2.2), ((eTest s).2.1, v))) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, h1, v, h2⟩
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (hedge_eq heq h1 h2).symm⟩
      have hnat : (G.edgeFinset.filter
          (fun x ↦ ((eTest s).1, (eTest s).2.2) ∈ x ∧
            ∃ v : Fin n, ((eTest s).2.1, v) ∈ x)).card ≤ n :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hnat
  have hℱ_inter : ∀ s e, (inc e ∩ ℱ s).card ≤ 1 := fun s e ↦ by
    dsimp only [ℱ]
    split_ifs with heq
    · simp
    · refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      rcases Finset.mem_inter.mp hx₁ with ⟨hi₁, hf₁⟩
      rcases Finset.mem_inter.mp hx₂ with ⟨hi₂, hf₂⟩
      rcases Finset.mem_filter.mp hf₁ with ⟨_, hu₁, v₁, hv₁⟩
      rcases Finset.mem_filter.mp hf₂ with ⟨_, hu₂, v₂, hv₂⟩
      have hv₁K : ((eTest s).2.1, v₁) ∈ (eK e).1 ∩ multipartitePart r n (eTest s).2.1 :=
        Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hi₁).2 _ hv₁, mem_multipartitePart_iff.mpr rfl⟩
      have hv₂K : ((eTest s).2.1, v₂) ∈ (eK e).1 ∩ multipartitePart r n (eTest s).2.1 :=
        Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hi₂).2 _ hv₂, mem_multipartitePart_iff.mpr rfl⟩
      have hv_eq : v₁ = v₂ := (Prod.mk.inj (Finset.card_le_one.mp
        (hdiv.1.card_inter_part_eq_one (eK e).2 (eTest s).2.1).le _ hv₁K _ hv₂K)).2
      subst hv_eq
      exact (hedge_eq heq hu₁ hv₁).trans (hedge_eq heq hu₂ hv₂).symm
  obtain ⟨ℳ, hℳ_disj, hℳ_cov⟩ := hNibble X inc w_hyp ℱ
    (γ := C / (n : ℝ)) (N_S := (n : ℝ))
    hn_nib (by positivity) (by
      have : (n : ℝ) * (C / (n : ℝ)) = C := mul_div_cancel₀ C hn_pos.ne'
      rw [this]; exact le_max_left _ _)
    hXK (fun e ↦ Finset.filter_subset _ _) hinc_card (fun e ↦ hw0 (eK e).1) hw_le_γ
    hdeg_hyp hcodeg_hyp hℱ_sub hℱ_card hℱ_inter
  let D : SimpleGraph (Fin r × Fin n) := ℳ.sup (fun e ↦ cliqueGraph (eK e).1)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun e _ u v huv ↦ ?_
    rcases cliqueGraph_adj.mp huv with ⟨hne, huK, hvK⟩
    exact (mem_cliqueFinset_iff.mp (eK e).2).1 huK hvK hne
  · refine hasPureCliqueDecomp_finsetSup ℳ (fun e ↦ cliqueGraph (eK e).1) ?_ ?_
    · intro e _
      exact hasPureCliqueDecomp_cliqueGraph (mem_cliqueFinset_iff.mp (eK e).2).2
    · intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [SimpleGraph.disjoint_left]
      intro u v huv₁ huv₂
      rcases cliqueGraph_adj.mp huv₁ with ⟨huv_ne, hu₁, hv₁⟩
      rcases cliqueGraph_adj.mp huv₂ with ⟨_, hu₂, hv₂⟩
      have hadj : G.Adj u v := (mem_cliqueFinset_iff.mp (eK e₁).2).1 hu₁ hv₁ huv_ne
      have h1 : s(u, v) ∈ inc e₁ := Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hadj, fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      have h2 : s(u, v) ∈ inc e₂ := Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hadj, fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      exact Finset.disjoint_left.mp (hℳ_disj e₁ he₁ e₂ he₂ hne) h1 h2
  · intro _ i j hji u
    let s := eTest.symm (i, j, u)
    have hcard_le : (G \ D).crossDegree (multipartitePart r n j) (i, u) ≤
        ((ℱ s).filter (fun x ↦ ∀ e ∈ ℳ, x ∉ inc e)).card := by
      refine Finset.card_le_card_of_injOn (fun w ↦ s((i, u), w)) ?_ ?_
      · intro w hw
        rcases (mem_crossNeighbors_iff (G \ D) (multipartitePart r n j) (i, u) w).mp hw with
          ⟨hwj, hadj, hnotD⟩
        rcases w with ⟨j', v⟩
        rcases (mem_multipartitePart_iff.mp hwj).symm with rfl
        refine Finset.mem_filter.mpr ⟨?_, fun e he hmem ↦ hnotD ?_⟩
        · have hs : eTest s = (i, j, u) := eTest.apply_symm_apply _
          dsimp only [ℱ]
          rw [hs]
          simp only [hji.symm, ite_false]
          exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,
            Sym2.mem_mk_left _ _, v, Sym2.mem_mk_right _ _⟩
        · have hcl : cliqueGraph (eK e).1 ≤ D :=
            Finset.le_sup (f := fun e ↦ cliqueGraph (eK e).1) he
          refine hcl (cliqueGraph_adj.mpr ⟨G.ne_of_adj hadj,
            (Finset.mem_filter.mp hmem).2 _ (Sym2.mem_mk_left _ _),
            (Finset.mem_filter.mp hmem).2 _ (Sym2.mem_mk_right _ _)⟩)
      · intro w₁ hw₁ w₂ hw₂ heq
        have hadj₁ : G.Adj (i, u) w₁ :=
          ((mem_crossNeighbors_iff (G \ D) (multipartitePart r n j) (i, u) w₁).mp hw₁).2.1
        have hne₁ : (i, u) ≠ w₁ := G.ne_of_adj hadj₁
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact (hne₁ h.symm).elim
    exact le_trans (by exact_mod_cast hcard_le) (hℳ_cov s)

end

end SimpleGraph
