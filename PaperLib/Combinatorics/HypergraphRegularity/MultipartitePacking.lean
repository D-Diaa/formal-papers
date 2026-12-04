/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold

import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteBalance
import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteTiling

/-!
# Spread-Out Almost-Exact Fractional `K_r`-Packings

Constructs spread-out almost-exact fractional `K_r`-packings above the asymptotic fractional
threshold `δ*_{K_r} + η` by averaging balanced pullbacks over random vertex samples.

## Main declaration

* `SimpleGraph.exists_spread_fractional_clique_packing`: fractional `K_r`-packing with clique
  weights bounded by `C / n^{r - 2}` and every edge weight in `[1 - ε₀, 1]`.
-/

namespace SimpleGraph

section Helpers

private lemma sum_prodDistWeight_fin_sum {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (hw1 : ∀ b, ∑ y : Fin n, w b y = 1) (g : Fin m → Fin n → ℝ) :
    ∑ ψ : Fin m → Fin n, prodDistWeight w ψ * (∑ b : Fin m, g b (ψ b)) =
      ∑ b : Fin m, ∑ y : Fin n, w b y * g b y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let h (k : Fin m) (y : Fin n) : ℝ := if k = b then w b y * g b y else w k y
  have hterm : ∀ ψ : Fin m → Fin n,
      prodDistWeight w ψ * g b (ψ b) = ∏ k : Fin m, h k (ψ k) := fun ψ ↦ by
    simp only [prodDistWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ w k (ψ k)) (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ h k (ψ k)) (Finset.mem_univ b)]
    have hrest : ∏ k ∈ Finset.univ.erase b, h k (ψ k) =
        ∏ k ∈ Finset.univ.erase b, w k (ψ k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [h, (Finset.mem_erase.mp hk).1]
    rw [hrest]; simp only [h, ite_true]; ring
  simp_rw [hterm, (Fintype.prod_sum h).symm]
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ y : Fin n, h k y) (Finset.mem_univ b)]
  have hrest : ∏ k ∈ Finset.univ.erase b, ∑ y : Fin n, h k y = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      simpa [h, hkb] using hw1 k
  rw [hrest, mul_one]
  simp [h]

private lemma card_bad_row_le {r m n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmε : 2 / ε ≤ (m : ℝ))
    (i j : Fin r) (x : Fin n) (pin : Option (Fin m × Fin n)) :
    let Ωj : Finset (Fin m → Fin n) := match pin with
      | none => Finset.univ
      | some (b₀, y₀) => Finset.univ.filter fun ψ ↦ ψ b₀ = y₀
    let degG : ℝ := (G.crossDegree (multipartitePart r n j) (i, x) : ℝ)
    let f : (Fin m → Fin n) → ℝ := fun ψ ↦
      ∑ b : Fin m, if G.Adj (i, x) (j, ψ b) then (1 : ℝ) else 0
    ((Ωj.filter fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|).card : ℝ) ≤
      2 * Real.exp (- ε ^ 2 * (m : ℝ) / 20) * (Ωj.card : ℝ) := by
  classical
  intro Ωj degG f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hmε
  let w : Fin m → Fin n → ℝ := fun b y ↦ match pin with
    | none => (1 : ℝ) / (n : ℝ)
    | some (b₀, y₀) => if b = b₀ then (if y = y₀ then 1 else 0) else (1 : ℝ) / (n : ℝ)
  have hw0 : ∀ b y, 0 ≤ w b y := fun b y ↦ by
    cases pin with
    | none => dsimp only [w]; positivity
    | some p => dsimp only [w]; split_ifs <;> positivity
  have hw1 : ∀ b, ∑ y : Fin n, w b y = 1 := fun b ↦ by
    cases pin with
    | none =>
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    | some p =>
      rcases p with ⟨b₀, y₀⟩
      dsimp only [w]
      split_ifs with hbb
      · simp
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hΩj_card_pos : (0 : ℝ) < (Ωj.card : ℝ) := by
    have hnat : 0 < Ωj.card := by
      cases pin with
      | none =>
        change 0 < (Finset.univ : Finset (Fin m → Fin n)).card
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
      | some p =>
        rcases p with ⟨b₀, y₀⟩
        exact Finset.card_pos.mpr
          ⟨(fun _ : Fin m ↦ y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast hnat
  have hprod_eq : ∀ ψ : Fin m → Fin n,
      prodDistWeight w ψ = if ψ ∈ Ωj then (1 : ℝ) / (Ωj.card : ℝ) else 0 := by
    have hzero : ∀ ψ, ψ ∉ Ωj → prodDistWeight w ψ = 0 := fun ψ hnot ↦ by
      cases pin with
      | none => exact (hnot (Finset.mem_univ ψ)).elim
      | some p =>
        rcases p with ⟨b₀, y₀⟩
        have hne : ψ b₀ ≠ y₀ := by simpa [Ωj] using hnot
        simp only [prodDistWeight_def]
        exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [w, hne])
    have hsame : ∀ ψ₁ ∈ Ωj, ∀ ψ₂ ∈ Ωj, prodDistWeight w ψ₁ = prodDistWeight w ψ₂ := by
      intro ψ₁ h1 ψ₂ h2
      simp only [prodDistWeight_def]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      dsimp only [w]
      cases pin with
      | none => rfl
      | some p =>
        rcases p with ⟨b₀, y₀⟩
        dsimp only [Ωj] at h1 h2
        dsimp only
        by_cases hbb : b = b₀
        · subst hbb
          have hp1 : ψ₁ b = y₀ := (Finset.mem_filter.mp h1).2
          have hp2 : ψ₂ b = y₀ := (Finset.mem_filter.mp h2).2
          simp [hp1, hp2]
        · simp [hbb]
    intro ψ
    split_ifs with hψ
    · have hsum1 : ∑ ψ' ∈ Ωj, prodDistWeight w ψ' = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ Ωj) (fun ψ' _ hnot ↦ hzero ψ' hnot)]
        exact sum_prodDistWeight hw1
      have hsum2 : ∑ ψ' ∈ Ωj, prodDistWeight w ψ' = (Ωj.card : ℝ) * prodDistWeight w ψ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun ψ' hψ' ↦ hsame ψ' hψ' ψ hψ
      exact eq_one_div_of_mul_eq_one_right (hsum2.symm.trans hsum1)
    · exact hzero ψ hψ
  let μ : ℝ := ∑ ψ : Fin m → Fin n, prodDistWeight w ψ * f ψ
  have hμ_close : |μ - (m : ℝ) * degG / (n : ℝ)| ≤ 1 := by
    have hμ_eq : μ = ∑ b : Fin m, ∑ y : Fin n,
        w b y * (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0) :=
      sum_prodDistWeight_fin_sum w hw1 (fun _ y ↦ if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)
    have hfree_val : (∑ y : Fin n, ((1 : ℝ) / (n : ℝ)) *
        (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)) = degG / (n : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
      have hcard : (Finset.univ.filter fun y : Fin n ↦ G.Adj (i, x) (j, y)).card =
          G.crossDegree (multipartitePart r n j) (i, x) := by
        rw [crossDegree_def]
        refine Finset.card_bij (fun y _ ↦ (j, y))
          (fun y hy ↦ (mem_crossNeighbors_iff _ _ _ _).mpr
            ⟨mem_multipartitePart_iff.mpr rfl, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
          (fun v hv ↦ ?_)
        rcases (mem_crossNeighbors_iff _ _ _ _).mp hv with ⟨hvj, hadj⟩
        rcases v with ⟨j', y⟩
        have hj' : j' = j := mem_multipartitePart_iff.mp hvj
        subst hj'
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      rw [hcard]; dsimp only [degG]; ring
    have hdeg_le : degG ≤ (n : ℝ) := by
      have hc : G.crossDegree (multipartitePart r n j) (i, x) ≤ n :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_multipartitePart r n j)
      dsimp only [degG]; exact_mod_cast hc
    have hfrac_le : degG / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hdeg_le
    have hfrac_nonneg : 0 ≤ degG / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    rw [hμ_eq]
    cases pin with
    | none =>
      have hsum : (∑ b : Fin m, ∑ y : Fin n, w b y *
          (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)) = (m : ℝ) * degG / (n : ℝ) := by
        have h1 : ∀ b : Fin m, (∑ y : Fin n, w b y *
            (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)) = degG / (n : ℝ) := fun _ ↦ hfree_val
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsum, sub_self, abs_zero]; norm_num
    | some p =>
      rcases p with ⟨b₀, y₀⟩
      have htarget : (m : ℝ) * degG / (n : ℝ) = ∑ _ : Fin m, degG / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [htarget, ← Finset.sum_sub_distrib, Finset.sum_eq_single b₀]
      · have hval : (∑ y : Fin n, w b₀ y * (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)) =
            if G.Adj (i, x) (j, y₀) then 1 else 0 := by
          rw [Finset.sum_eq_single y₀]
          · simp [w]
          · intro y _ hy; simp [w, hy]
          · intro h; exact (h (Finset.mem_univ y₀)).elim
        rw [hval]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      · intro b _ hne
        have : (∑ y : Fin n, w b y * (if G.Adj (i, x) (j, y) then (1 : ℝ) else 0)) =
            degG / (n : ℝ) := by simpa [w, hne] using hfree_val
        rw [this, sub_self]
      · intro h; exact (h (Finset.mem_univ b₀)).elim
  have hu_pos : 0 < ε * (m : ℝ) / 2 := by positivity
  have h1_le_u : 1 ≤ ε * (m : ℝ) / 2 := by
    have : 2 ≤ ε * (m : ℝ) := (div_le_iff₀' hε0).mp hmε
    linarith
  have hsub : (Ωj.filter fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|) ⊆
      Finset.univ.filter (fun ψ ↦ ε * (m : ℝ) / 2 ≤ |f ψ - μ|) := by
    intro ψ hψ
    have hcond := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htri : |f ψ - (m : ℝ) * degG / (n : ℝ)| ≤
        |f ψ - μ| + |μ - (m : ℝ) * degG / (n : ℝ)| := by
      have := abs_add_le (f ψ - μ) (μ - (m : ℝ) * degG / (n : ℝ))
      simpa only [sub_add_sub_cancel] using this
    linarith
  have htail := prodDist_abs_tail hw0 hw1 f (fun _ ↦ Finset.univ) (fun _ ↦ 1)
    (b := 1) (V := (m : ℝ)) (u := ε * (m : ℝ) / 2)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num)
    (by simp [hw1]) hu_pos
    (fun b ψ y y' ↦ by
      dsimp only [f]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
      · simp only [Function.update_self]; split_ifs <;> norm_num
      · intro k _ hkb; simp [Function.update_of_ne hkb]
      · intro h; exact (h (Finset.mem_univ b)).elim)
    (fun _ _ _ _ ha _ ↦ (ha (Finset.mem_univ _)).elim)
    (by positivity)
  have hLHS : ((Ωj.filter fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|).card : ℝ) /
      (Ωj.card : ℝ) ≤
      ∑ ψ ∈ Finset.univ.filter (fun ψ ↦ ε * (m : ℝ) / 2 ≤ |f ψ - μ|), prodDistWeight w ψ := by
    calc ((Ωj.filter fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|).card : ℝ) /
          (Ωj.card : ℝ)
        = ∑ ψ ∈ Ωj.filter (fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|),
            prodDistWeight w ψ := by
          have h1 : ∀ ψ ∈ Ωj.filter (fun ψ ↦ ε * (m : ℝ) ≤ |f ψ - (m : ℝ) * degG / (n : ℝ)|),
              prodDistWeight w ψ = (1 : ℝ) / (Ωj.card : ℝ) := fun ψ hψ ↦ by
            rw [hprod_eq ψ]; simp [(Finset.mem_filter.mp hψ).1]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ ↦ ε * (m : ℝ) / 2 ≤ |f ψ - μ|),
            prodDistWeight w ψ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ψ _ _ ↦ prodDistWeight_nonneg hw0 ψ
  have hexp_le : Real.exp (-(ε * (m : ℝ) / 2) ^ 2 / (4 * (m : ℝ) + 2 * 1 * (ε * (m : ℝ) / 2))) ≤
      Real.exp (-ε ^ 2 * (m : ℝ) / 20) := by
    refine Real.exp_le_exp.mpr ?_
    have hden1 : 0 < 4 * (m : ℝ) + 2 * 1 * (ε * (m : ℝ) / 2) := by positivity
    have hden2 : 4 * (m : ℝ) + 2 * 1 * (ε * (m : ℝ) / 2) ≤ 5 * (m : ℝ) := by nlinarith
    have hdiv : (ε * (m : ℝ) / 2) ^ 2 / (5 * (m : ℝ)) ≤
        (ε * (m : ℝ) / 2) ^ 2 / (4 * (m : ℝ) + 2 * 1 * (ε * (m : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden2
    have heq : (ε * (m : ℝ) / 2) ^ 2 / (5 * (m : ℝ)) = ε ^ 2 * (m : ℝ) / 20 := by
      field_simp; ring
    have hneg : - ((ε * (m : ℝ) / 2) ^ 2 / (4 * (m : ℝ) + 2 * 1 * (ε * (m : ℝ) / 2))) ≤
        - (ε ^ 2 * (m : ℝ) / 20) := by linarith
    simpa [neg_div] using hneg
  exact (div_le_iff₀ hΩj_card_pos).mp (hLHS.trans (htail.trans (by linarith)))

private def pullbackGraph {r m n : ℕ} (G : SimpleGraph (Fin r × Fin n))
    (φ : Fin r → Fin m → Fin n) : SimpleGraph (Fin r × Fin m) where
  Adj x y := x.1 ≠ y.1 ∧ G.Adj (x.1, φ x.1 x.2) (y.1, φ y.1 y.2)
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, G.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma pullbackGraph_deg_eq {r m n : ℕ} (G : SimpleGraph (Fin r × Fin n))
    [DecidableRel G.Adj] (φ : Fin r → Fin m → Fin n) [DecidableRel (pullbackGraph G φ).Adj]
    (i j : Fin r) (a : Fin m) (hij : i ≠ j) :
    ((pullbackGraph G φ).crossDegree (multipartitePart r m j) (i, a) : ℝ) =
      ∑ b : Fin m, if G.Adj (i, φ i a) (j, φ j b) then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole, crossDegree_def]
  congr 1
  refine Finset.card_bij (fun v _ ↦ v.2) (fun v hv ↦ ?_)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · rcases (mem_crossNeighbors_iff _ _ _ _).mp hv with ⟨hvj, _, hadj⟩
    have hfst : v.1 = j := mem_multipartitePart_iff.mp hvj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases v with ⟨j', b⟩; dsimp only at hfst; subst hfst; exact hadj
  · have hf1 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hv₁).1
    have hf2 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hv₂).1
    exact Prod.ext (hf1.trans hf2.symm) heq
  · exact ⟨(j, b), (mem_crossNeighbors_iff _ _ _ _).mpr
      ⟨mem_multipartitePart_iff.mpr rfl, hij, (Finset.mem_filter.mp hb).2⟩, rfl⟩

private lemma exists_good_pullback_packing {r m n M Δ : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hm_pos : 1 ≤ m) (hM_pos : 1 ≤ M) (hΔ_pos : 1 ≤ Δ)
    {c η ε_var : ℝ} (hη : 0 < η)
    (hΔ_ge : 2 * ε_var * (m : ℝ) ≤ (Δ : ℝ)) (hΔ_le : (Δ : ℝ) ≤ 2 * ε_var * (m : ℝ) + 2)
    (hm_big : M * (20 * (17 * Δ + 1)) ≤ m)
    (hm_200 : 200 ≤ m) (hεv_m : 40 * ε_var * (m : ℝ) + 40 ≤ (1 / 2 : ℝ) * (m : ℝ))
    (hgap : c * (m : ℝ) + 35 * ε_var * (m : ℝ) + 35 ≤
      (fractionalCliqueDecompThreshold r + η) * (m : ℝ))
    (hfrac_m : ∀ (H : SimpleGraph (Fin r × Fin m)) [DecidableRel H.Adj],
      H.IsCliqueDivisibleMultipartite (multipartitePart r m) →
      c * (m : ℝ) ≤ (H.multipartiteMinDegree (multipartitePart r m) : ℝ) →
      H.HasFractionalCliqueDecomposition r)
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj]
    (hdiv : G.IsCliqueDivisibleMultipartite (multipartitePart r n))
    (hmin : (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (φ : Fin r → Fin m → Fin n) [DecidableRel (pullbackGraph G φ).Adj]
    (hGood : ∀ i j a, i ≠ j →
      |((pullbackGraph G φ).crossDegree (multipartitePart r m j) (i, a) : ℝ) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)| <
        ε_var * (m : ℝ)) :
    ∃ wφ : Finset (Fin r × Fin m) → ℝ,
      (∀ K, 0 ≤ wφ K) ∧
      (∀ K, K ∉ (pullbackGraph G φ).cliqueFinset r → wφ K = 0) ∧
      (∀ e ∈ (pullbackGraph G φ).edgeFinset,
        1 - 1 / (M : ℝ) ≤
          ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wφ K ∧
        ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wφ K ≤ 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hδstar_34 : (3 / 4 : ℝ) ≤ fractionalCliqueDecompThreshold r := by
    have h1 := one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
    have h2 : (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith)
    linarith
  let P := pullbackGraph G φ
  let D : Fin r → Fin m → Fin r → ℕ :=
    fun i a j ↦ P.crossDegree (multipartitePart r m j) (i, a)
  have hD_lo_R : ∀ i j a, i ≠ j →
      (fractionalCliqueDecompThreshold r + η - ε_var) * (m : ℝ) ≤ (D i a j : ℝ) := by
    intro i j a hij
    have hnb := hGood i j a hij
    have hdegG : G.multipartiteMinDegree (multipartitePart r n) ≤
        G.crossDegree (multipartitePart r n j) (i, φ i a) :=
      (le_multipartiteMinDegree_iff_of_card_eq (by omega) G
        (card_multipartitePart r n) (multipartiteMinDegree_le_of_card_eq G
          (card_multipartitePart r n))).mp le_rfl i j hij (i, φ i a)
        (mem_multipartitePart_iff.mpr rfl)
    have hG : (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
        (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) :=
      hmin.trans (by exact_mod_cast hdegG)
    have hscaled : (fractionalCliqueDecompThreshold r + η) * (m : ℝ) ≤
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have := mul_le_mul_of_nonneg_left hG hm_rpos.le
      linarith
    have hnb' : |(D i a j : ℝ) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)| <
        ε_var * (m : ℝ) := by
      convert hnb using 4
    linarith [(abs_sub_lt_iff.mp hnb').2]
  have hP_part : P.IsMultipartiteWith (multipartitePart r m) :=
    isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
  have hP_min : 13 * m ≤ 20 * P.multipartiteMinDegree (multipartitePart r m) := by
    have hge : ∀ i j, i ≠ j → ∀ v ∈ multipartitePart r m i,
        (13 * m + 19) / 20 ≤ P.crossDegree (multipartitePart r m j) v := by
      intro i j hij ⟨i', a⟩ hv
      rcases (mem_multipartitePart_iff.mp hv).symm with rfl
      have h1 := hD_lo_R i j a hij
      have h2 : (13 : ℝ) / 20 * (m : ℝ) ≤ (D i a j : ℝ) := by nlinarith
      have h3 : 13 * m ≤ 20 * D i a j := by
        have : ((13 * m : ℕ) : ℝ) ≤ ((20 * D i a j : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      change (13 * m + 19) / 20 ≤ D i a j
      omega
    have hk_le : (13 * m + 19) / 20 ≤ m := by omega
    have hle := (le_multipartiteMinDegree_iff_of_card_eq (by omega) P
      (card_multipartitePart r m) hk_le).mpr hge
    omega
  have hbal_D : ∀ i j, i ≠ j → ∑ a : Fin m, D i a j + 0 = ∑ b : Fin m, D j b i + 0 := by
    intro i j hij
    simp only [add_zero, D]
    have h1 : ∑ v ∈ multipartitePart r m i, P.crossDegree (multipartitePart r m j) v =
        ∑ a : Fin m, P.crossDegree (multipartitePart r m j) (i, a) := by
      rw [multipartitePart_def, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    have h2 : ∑ v ∈ multipartitePart r m j, P.crossDegree (multipartitePart r m i) v =
        ∑ b : Fin m, P.crossDegree (multipartitePart r m i) (j, b) := by
      rw [multipartitePart_def, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    rw [← h1, ← h2]
    exact sum_crossDegree_symm P (multipartitePart r m i) (multipartitePart r m j)
  have hdiff_D : ∀ i a j k, j ≠ i → k ≠ i → D i a j ≤ D i a k + Δ := by
    intro i a j k hji hki
    have hnb1 : |(D i a j : ℝ) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)| <
        ε_var * (m : ℝ) := by convert hGood i j a (Ne.symm hji) using 4
    have hnb2 : |(D i a k : ℝ) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n k) (i, φ i a) : ℝ) / (n : ℝ)| <
        ε_var * (m : ℝ) := by convert hGood i k a (Ne.symm hki) using 4
    have heqG : G.crossDegree (multipartitePart r n j) (i, φ i a) =
        G.crossDegree (multipartitePart r n k) (i, φ i a) :=
      hdiv.2 i j k (Ne.symm hji) (Ne.symm hki) (i, φ i a) (mem_multipartitePart_iff.mpr rfl)
    have hR : (D i a j : ℝ) ≤ (D i a k : ℝ) + (Δ : ℝ) := by
      rw [heqG] at hnb1
      linarith [(abs_sub_lt_iff.mp hnb1).1, (abs_sub_lt_iff.mp hnb2).2]
    exact_mod_cast hR
  have hDlo_D : ∀ i a j, j ≠ i → 20 * Δ ≤ D i a j := by
    intro i a j hji
    suffices hR : ((20 * Δ : ℕ) : ℝ) ≤ (D i a j : ℝ) by exact_mod_cast hR
    have h1 := hD_lo_R i j a (Ne.symm hji)
    have h2 : (20 : ℝ) * (Δ : ℝ) ≤ 40 * ε_var * (m : ℝ) + 40 := by linarith
    have h4 : (1 / 2 : ℝ) * (m : ℝ) ≤ (D i a j : ℝ) := by nlinarith
    push_cast; linarith
  have hcond_bal :
      (m - P.multipartiteMinDegree (multipartitePart r m) + M * (15 * Δ + 2 * Δ)) *
        (15 * Δ + 2 * Δ) <
      (P.multipartiteMinDegree (multipartitePart r m) - M * (15 * Δ + 2 * Δ)) * (15 * Δ) := by
    let dG := P.multipartiteMinDegree (multipartitePart r m)
    have hdG_min : 13 * m ≤ 20 * dG := hP_min
    have hdG_le_m : dG ≤ m := multipartiteMinDegree_le_of_card_eq P (card_multipartitePart r m)
    have hMU_le_m : 20 * (M * (15 * Δ + 2 * Δ)) ≤ m := by
      calc 20 * (M * (15 * Δ + 2 * Δ)) = M * (20 * (17 * Δ)) := by ring
        _ ≤ M * (20 * (17 * Δ + 1)) := Nat.mul_le_mul_left M (by omega)
        _ ≤ m := hm_big
    have hLHS20 : 20 * (m - dG + M * (15 * Δ + 2 * Δ)) ≤ 8 * m := by
      rw [mul_add, Nat.mul_sub_left_distrib]
      omega
    have hRHS20 : 12 * m ≤ 20 * (dG - M * (15 * Δ + 2 * Δ)) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have h1 : 20 * ((m - dG + M * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ)) ≤ 136 * (m * Δ) := by
      calc 20 * ((m - dG + M * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ))
          = (20 * (m - dG + M * (15 * Δ + 2 * Δ))) * (17 * Δ) := by ring
        _ ≤ (8 * m) * (17 * Δ) := Nat.mul_le_mul_right (17 * Δ) hLHS20
        _ = 136 * (m * Δ) := by ring
    have h2 : 180 * (m * Δ) ≤ 20 * ((dG - M * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by
      calc 180 * (m * Δ) = (12 * m) * (15 * Δ) := by ring
        _ ≤ (20 * (dG - M * (15 * Δ + 2 * Δ))) * (15 * Δ) :=
          Nat.mul_le_mul_right (15 * Δ) hRHS20
        _ = 20 * ((dG - M * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by ring
    have hmΔ : 1 ≤ m * Δ := Nat.mul_pos hm_pos hΔ_pos
    have hlt : 20 * ((m - dG + M * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ)) <
        20 * ((dG - M * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨F, hF_le, hF_disj, hF_deg, hF_bal⟩ :=
    PaperLib.SimpleGraph.exists_disjoint_balancing_subgraphs (M := M) (Δ := Δ) (L := 15 * Δ)
      (dG := P.multipartiteMinDegree (multipartitePart r m)) hr P le_rfl D (fun _ ↦ 0)
      hbal_D hdiff_D (fun i a j hji ↦ by have := hDlo_D i a j hji; omega) hcond_bal
  have hfrac_s : ∀ s : Fin M, (P \ F s).HasFractionalCliqueDecomposition r := by
    intro s
    refine hfrac_m (P \ F s) ?_ ?_
    · refine ⟨isMultipartiteWith_of_not_adj_fst_eq (fun _ _ heq hadj ↦ hadj.1.1 heq),
        fun i j k hij hik ⟨i', a⟩ hv ↦ ?_⟩
      rcases (mem_multipartitePart_iff.mp hv).symm with rfl
      rw [crossDegree_sdiff_of_le (hF_le s), crossDegree_sdiff_of_le (hF_le s)]
      exact hF_bal s i a j k (Ne.symm hij) (Ne.symm hik)
    · have hge : ∀ i j, i ≠ j → ∀ v ∈ multipartitePart r m i,
          Nat.ceil (c * (m : ℝ)) ≤ (P \ F s).crossDegree (multipartitePart r m j) v := by
        intro i j hij ⟨i', a⟩ hv
        rcases (mem_multipartitePart_iff.mp hv).symm with rfl
        rw [crossDegree_sdiff_of_le (hF_le s)]
        refine Nat.ceil_le.mpr ?_
        have h1 := hD_lo_R i j a hij
        have h2 := (hF_deg s i a j (Ne.symm hij)).2
        have hle := (hF_deg s i a j (Ne.symm hij)).1
        have hsub_cast : ((D i a j - (F s).crossDegree (multipartitePart r m j) (i, a) : ℕ) : ℝ) =
            (D i a j : ℝ) - ((F s).crossDegree (multipartitePart r m j) (i, a) : ℝ) :=
          Nat.cast_sub hle
        change c * (m : ℝ) ≤
          ((D i a j - (F s).crossDegree (multipartitePart r m j) (i, a) : ℕ) : ℝ)
        rw [hsub_cast]
        have hF_R : ((F s).crossDegree (multipartitePart r m j) (i, a) : ℝ) ≤
            34 * ε_var * (m : ℝ) + 35 := by
          have : ((F s).crossDegree (multipartitePart r m j) (i, a) : ℝ) ≤
              17 * (Δ : ℝ) + 1 := by
            exact_mod_cast h2.trans (by omega : 15 * Δ + 2 * Δ ≤ 17 * Δ + 1)
          linarith
        linarith
      have hceil_le : Nat.ceil (c * (m : ℝ)) ≤ m := by
        refine Nat.ceil_le.mpr ?_
        have h0 : P.crossDegree (multipartitePart r m ⟨1, by omega⟩)
            (⟨0, by omega⟩, ⟨0, by omega⟩) ≤ m :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_multipartitePart r m _)
        have h1 := hD_lo_R ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
        have h2 : (D ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast h0
        have hεv_nonneg : 0 ≤ ε_var * (m : ℝ) := by
          have := hGood ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
          linarith [abs_nonneg ((P.crossDegree (multipartitePart r m ⟨1, by omega⟩)
            (⟨0, by omega⟩, ⟨0, by omega⟩) : ℝ) - (m : ℝ) *
            (G.crossDegree (multipartitePart r n ⟨1, by omega⟩)
              (⟨0, by omega⟩, φ ⟨0, by omega⟩ ⟨0, by omega⟩) : ℝ) / (n : ℝ))]
        linarith
      have hmin_nat := (le_multipartiteMinDegree_iff_of_card_eq (by omega) (P \ F s)
        (card_multipartitePart r m) hceil_le).mpr hge
      exact (Nat.le_ceil _).trans (by exact_mod_cast hmin_nat)
  choose ws hws using hfrac_s
  let wφ (K : Finset (Fin r × Fin m)) : ℝ := (1 / (M : ℝ)) * ∑ s : Fin M, ws s K
  have hcl_sub : ∀ s : Fin M, (P \ F s).cliqueFinset r ⊆ P.cliqueFinset r := fun s K hK ↦ by
    rw [mem_cliqueFinset_iff] at hK ⊢
    exact ⟨hK.1.mono sdiff_le, hK.2⟩
  refine ⟨wφ, fun K ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ (hws s).1 K),
    fun K hnot ↦ ?_, fun e he ↦ ?_⟩
  · dsimp only [wφ]
    rw [Finset.sum_eq_zero fun s _ ↦ (hws s).2.1 K (fun h ↦ hnot (hcl_sub s h)), mul_zero]
  · have hsum_swap : ∑ K ∈ (P.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wφ K =
        (1 / (M : ℝ)) * ∑ s : Fin M,
          ∑ K ∈ (P.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), ws s K := by
      dsimp only [wφ]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm_s : ∀ s : Fin M,
        ∑ K ∈ (P.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), ws s K =
          if e ∈ (P \ F s).edgeFinset then 1 else 0 := fun s ↦ by
      have hfilt_eq : ∑ K ∈ (P.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), ws s K =
          ∑ K ∈ ((P \ F s).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), ws s K := by
        refine (Finset.sum_subset (Finset.filter_subset_filter _ (hcl_sub s)) ?_).symm
        intro K hK hnot
        refine (hws s).2.1 K fun hcl ↦ hnot ?_
        exact Finset.mem_filter.mpr ⟨hcl, (Finset.mem_filter.mp hK).2⟩
      rw [hfilt_eq]
      split_ifs with hes
      · exact (hws s).2.2 e
          ((@mem_edgeFinset _ (P \ F s) e (P \ F s).fintypeEdgeSet).mpr (mem_edgeFinset.mp hes))
      · refine Finset.sum_eq_zero fun K hK ↦ ?_
        exfalso
        rcases Finset.mem_filter.mp hK with ⟨hKcl, heK⟩
        induction e with | _ u v =>
        have hne : u ≠ v := P.ne_of_adj (mem_edgeFinset.mp he)
        have hadj := (mem_cliqueFinset_iff.mp hKcl).1
          (heK u (Sym2.mem_mk_left _ _)) (heK v (Sym2.mem_mk_right _ _)) hne
        exact hes (mem_edgeFinset.mpr hadj)
    rw [hsum_swap]
    simp_rw [hterm_s]
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    constructor
    · have hbad_le1 : (Finset.univ.filter fun s : Fin M ↦ e ∉ (P \ F s).edgeFinset).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
        by_contra hne
        induction e with | _ u v =>
        have hadj_pull : P.Adj u v := mem_edgeFinset.mp he
        have h1 : (F s₁).Adj u v := by
          by_contra hnot
          exact (Finset.mem_filter.mp hs₁).2 (mem_edgeFinset.mpr ⟨hadj_pull, hnot⟩)
        have h2 : (F s₂).Adj u v := by
          by_contra hnot
          exact (Finset.mem_filter.mp hs₂).2 (mem_edgeFinset.mpr ⟨hadj_pull, hnot⟩)
        exact (disjoint_iff_not_adj.mp (hF_disj s₁ s₂ hne)) u v ⟨h1, h2⟩
      have hgood_ge : M - 1 ≤ (Finset.univ.filter fun s : Fin M ↦
          e ∈ (P \ F s).edgeFinset).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
          (p := fun s ↦ e ∈ (P \ F s).edgeFinset)
        rw [Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [Finset.sum_boole]
      have hR : (M : ℝ) - 1 ≤
          ((Finset.univ.filter fun s : Fin M ↦ e ∈ (P \ F s).edgeFinset).card : ℝ) := by
        have h1 : ((M - 1 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hgood_ge
        rwa [Nat.cast_sub hM_pos, Nat.cast_one] at h1
      have hmul := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      have heq : (1 / (M : ℝ)) * ((M : ℝ) - 1) = 1 - 1 / (M : ℝ) := by field_simp
      linarith
    · have hleM : (∑ s : Fin M, if e ∈ (P \ F s).edgeFinset then (1 : ℝ) else 0) ≤ (M : ℝ) := by
        calc ∑ s : Fin M, (if e ∈ (P \ F s).edgeFinset then (1 : ℝ) else 0)
            ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> norm_num
          _ = (M : ℝ) := by simp
      calc (1 / (M : ℝ)) * _ ≤ (1 / (M : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hleM (by positivity)
        _ = 1 := one_div_mul_cancel hM_rpos.ne'

private lemma card_pinned_phi {r m n : ℕ} {i₀ j₀ : Fin r} (hi0j0 : i₀ ≠ j₀)
    (a₀ b₀ : Fin m) (u₀ v₀ : Fin n) :
    (Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦
      φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀).card = n ^ (r * m - 2) := by
  classical
  let Rest := {p : Fin r × Fin m // p ≠ (i₀, a₀) ∧ p ≠ (j₀, b₀)}
  have hcard_Rest : Fintype.card Rest = r * m - 2 := by
    rw [Fintype.card_subtype]
    have hne_pair : (i₀, a₀) ≠ (j₀, b₀) := fun h ↦ hi0j0 (Prod.mk.inj h).1
    have hcomp : (Finset.univ.filter fun p : Fin r × Fin m ↦
        p ≠ (i₀, a₀) ∧ p ≠ (j₀, b₀)) = Finset.univ \ {(i₀, a₀), (j₀, b₀)} := by
      ext p; simp [not_or]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Finset.card_pair hne_pair]
  have hbij : (Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦
      φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀).card = Fintype.card (Rest → Fin n) := by
    refine Finset.card_bij (fun φ _ p ↦ φ p.1.1 p.1.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun φ₁ h1 φ₂ h2 heq ↦ ?_) (fun g _ ↦ ?_)
    · funext i b
      by_cases h1p : (i, b) = (i₀, a₀)
      · rcases Prod.mk.inj h1p with ⟨rfl, rfl⟩
        exact (Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm
      · by_cases h2p : (i, b) = (j₀, b₀)
        · rcases Prod.mk.inj h2p with ⟨rfl, rfl⟩
          exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
        · exact congrFun heq ⟨(i, b), h1p, h2p⟩
    · refine ⟨fun i b ↦
        if h1 : (i, b) = (i₀, a₀) then u₀
        else if h2 : (i, b) = (j₀, b₀) then v₀
        else g ⟨(i, b), h1, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hi0j0.symm]⟩, ?_⟩
      funext ⟨⟨i, b⟩, h1, h2⟩; simp [h1, h2]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, hcard_Rest]

private lemma card_bad_pinned_phi_le {r m n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj]
    {ε_var ε₁ : ℝ} (hεv0 : 0 < ε_var) (hεv1 : ε_var ≤ 1) (hmε : 2 / ε_var ≤ (m : ℝ))
    (hexp_bad : 2 * (r : ℝ) ^ 2 * (m : ℝ) * Real.exp (-ε_var ^ 2 * (m : ℝ) / 20) ≤ ε₁ / 8)
    {i₀ j₀ : Fin r} (hi0j0 : i₀ ≠ j₀) (a₀ b₀ : Fin m) (u₀ v₀ : Fin n) :
    let Ω := Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦ φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀
    let Bad (φ : Fin r → Fin m → Fin n) : Prop :=
      ∃ i j a, i ≠ j ∧
        ε_var * (m : ℝ) ≤
          |(∑ b : Fin m, if G.Adj (i, φ i a) (j, φ j b) then (1 : ℝ) else 0) -
            (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)|
    ((Ω.filter Bad).card : ℝ) ≤ (ε₁ / 8) * (n : ℝ) ^ (r * m - 2) := by
  classical
  intro Ω Bad
  let BadDeg (φ : Fin r → Fin m → Fin n) (i j : Fin r) (a : Fin m) : Prop :=
    ε_var * (m : ℝ) ≤
      |(∑ b : Fin m, if G.Adj (i, φ i a) (j, φ j b) then (1 : ℝ) else 0) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)|
  have hsingle : ∀ i j a, i ≠ j →
      ((Ω.filter fun φ ↦ BadDeg φ i j a).card : ℝ) ≤
        2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (n : ℝ) ^ (r * m - 2) := by
    intro i j a hij
    let pin : Option (Fin m × Fin n) :=
      if j = i₀ then some (a₀, u₀) else if j = j₀ then some (b₀, v₀) else none
    let Ωj : Finset (Fin m → Fin n) := match pin with
      | none => Finset.univ
      | some (b, y) => Finset.univ.filter fun ψ ↦ ψ b = y
    let Ωrest : Finset ({k : Fin r // k ≠ j} → Fin m → Fin n) :=
      Finset.univ.filter fun ρ ↦
        (∀ h : i₀ ≠ j, ρ ⟨i₀, h⟩ a₀ = u₀) ∧ (∀ h : j₀ ≠ j, ρ ⟨j₀, h⟩ b₀ = v₀)
    let splitEquiv : (Fin r → Fin m → Fin n) ≃
        (Fin m → Fin n) × ({k : Fin r // k ≠ j} → Fin m → Fin n) :=
      { toFun := fun φ ↦ (φ j, fun k ↦ φ k.1)
        invFun := fun p k ↦ if h : k = j then p.1 else p.2 ⟨k, h⟩
        left_inv := fun φ ↦ by
          funext k b; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨ψ, ρ⟩ ↦ Prod.ext (by funext b; simp)
          (by funext ⟨k, hk⟩ b; simp [hk]) }
    have hΩ_bij : Ω.card = Ωrest.card * Ωj.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun φ _ ↦ ((splitEquiv φ).2, (splitEquiv φ).1))
        (fun φ hφ ↦ ?_)
        (fun φ₁ _ φ₂ _ h ↦ splitEquiv.injective (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
        (fun ⟨ρ, ψ⟩ hp ↦ ?_)
      · rcases Finset.mem_filter.mp hφ with ⟨_, h1, h2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ ↦ h1, fun _ ↦ h2⟩, ?_⟩
        dsimp only [Ωj, pin]
        by_cases hj1 : j = i₀
        · subst hj1; simp [splitEquiv, h1]
        · by_cases hj2 : j = j₀
          · subst hj2; simp [splitEquiv, hj1, h2]
          · simp [hj1, hj2]
      · rcases Finset.mem_product.mp hp with ⟨hρ, hψ⟩
        rcases Finset.mem_filter.mp hρ with ⟨_, hρ1, hρ2⟩
        refine ⟨splitEquiv.symm (ψ, ρ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          by simp⟩
        · by_cases hj1 : j = i₀
          · subst hj1; simp only [Ωj, pin, ite_true] at hψ
            simpa [splitEquiv] using (Finset.mem_filter.mp hψ).2
          · simpa [splitEquiv, Ne.symm hj1] using hρ1 (Ne.symm hj1)
        · by_cases hj2 : j = j₀
          · subst hj2; simp only [Ωj, pin, hi0j0.symm, ite_false, ite_true] at hψ
            simpa [splitEquiv] using (Finset.mem_filter.mp hψ).2
          · simpa [splitEquiv, Ne.symm hj2] using hρ2 (Ne.symm hj2)
    have hfilt_card : (Ω.filter fun φ ↦ BadDeg φ i j a).card =
        ∑ ρ ∈ Ωrest, (Ωj.filter fun ψ ↦
          ε_var * (m : ℝ) ≤ |(∑ b : Fin m,
            if G.Adj (i, ρ ⟨i, hij⟩ a) (j, ψ b) then (1 : ℝ) else 0) -
            (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, ρ ⟨i, hij⟩ a) : ℝ) /
              (n : ℝ)|).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun φ _ ↦ ⟨(splitEquiv φ).2, (splitEquiv φ).1⟩)
        (fun φ hφ ↦ ?_) (fun φ₁ _ φ₂ _ h ↦ ?_) (fun ⟨ρ, ψ⟩ hp ↦ ?_)
      · rcases Finset.mem_filter.mp hφ with ⟨hΩm, hbad⟩
        rcases Finset.mem_filter.mp hΩm with ⟨_, h1, h2⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ ↦ h1, fun _ ↦ h2⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · dsimp only [Ωj, pin]
          by_cases hj1 : j = i₀
          · subst hj1; simp [splitEquiv, h1]
          · by_cases hj2 : j = j₀
            · subst hj2; simp [splitEquiv, hj1, h2]
            · simp [hj1, hj2]
        · simpa only [BadDeg, splitEquiv, Equiv.coe_fn_mk] using hbad
      · have hfst : (splitEquiv φ₁).2 = (splitEquiv φ₂).2 := congrArg Sigma.fst h
        have hsnd : (splitEquiv φ₁).1 = (splitEquiv φ₂).1 :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        exact splitEquiv.injective (Prod.ext hsnd hfst)
      · rcases Finset.mem_sigma.mp hp with ⟨hρ, hψ⟩
        rcases Finset.mem_filter.mp hρ with ⟨_, hρ1, hρ2⟩
        rcases Finset.mem_filter.mp hψ with ⟨hψΩ, hbad⟩
        let φ := splitEquiv.symm (ψ, ρ)
        refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          ?_⟩, by simp [φ]⟩
        · by_cases hj1 : j = i₀
          · subst hj1; simp only [Ωj, pin, ite_true] at hψΩ
            simpa [φ, splitEquiv] using (Finset.mem_filter.mp hψΩ).2
          · simpa [φ, splitEquiv, Ne.symm hj1] using hρ1 (Ne.symm hj1)
        · by_cases hj2 : j = j₀
          · subst hj2; simp only [Ωj, pin, hi0j0.symm, ite_false, ite_true] at hψΩ
            simpa [φ, splitEquiv] using (Finset.mem_filter.mp hψΩ).2
          · simpa [φ, splitEquiv, Ne.symm hj2] using hρ2 (Ne.symm hj2)
        · simpa [BadDeg, φ, splitEquiv, hij] using hbad
    rw [hfilt_card, Nat.cast_sum]
    calc ∑ ρ ∈ Ωrest, ((Ωj.filter fun ψ ↦ _).card : ℝ)
        ≤ ∑ _ ∈ Ωrest, 2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (Ωj.card : ℝ) :=
          Finset.sum_le_sum fun ρ _ ↦
            card_bad_row_le hn G hεv0 hεv1 hmε i j (ρ ⟨i, hij⟩ a) pin
      _ = 2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * ((Ωrest.card * Ωj.card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ = 2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (n : ℝ) ^ (r * m - 2) := by
          rw [← hΩ_bij, card_pinned_phi hi0j0 a₀ b₀ u₀ v₀]; push_cast; rfl
  let Triples := (Finset.univ : Finset (Fin r × Fin r × Fin m)).filter fun t ↦ t.1 ≠ t.2.1
  have hsub : (Ω.filter Bad) ⊆
      Triples.biUnion fun t ↦ Ω.filter fun φ ↦ BadDeg φ t.1 t.2.1 t.2.2 := by
    intro φ hφ
    rcases Finset.mem_filter.mp hφ with ⟨hΩm, i, j, a, hij, hbad⟩
    exact Finset.mem_biUnion.mpr ⟨(i, j, a),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨hΩm, hbad⟩⟩
  have hcard_le : ((Ω.filter Bad).card : ℝ) ≤
      ∑ t ∈ Triples, ((Ω.filter fun φ ↦ BadDeg φ t.1 t.2.1 t.2.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hTriples_card : (Triples.card : ℝ) ≤ (r : ℝ) ^ 2 * (m : ℝ) := by
    have hle : Triples.card ≤ r * r * m := by
      calc Triples.card ≤ (Finset.univ : Finset (Fin r × Fin r × Fin m)).card :=
            Finset.card_filter_le _ _
        _ = r * (r * m) := by simp
        _ = r * r * m := by ring
    have hR : (Triples.card : ℝ) ≤ ((r * r * m : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at hR; linarith
  calc ((Ω.filter Bad).card : ℝ)
      ≤ ∑ t ∈ Triples, 2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (n : ℝ) ^ (r * m - 2) :=
        hcard_le.trans (Finset.sum_le_sum fun t ht ↦
          hsingle t.1 t.2.1 t.2.2 (Finset.mem_filter.mp ht).2)
    _ = (Triples.card : ℝ) *
          (2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (n : ℝ) ^ (r * m - 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r : ℝ) ^ 2 * (m : ℝ)) *
          (2 * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) * (n : ℝ) ^ (r * m - 2)) :=
        mul_le_mul_of_nonneg_right hTriples_card (by positivity)
    _ = (2 * (r : ℝ) ^ 2 * (m : ℝ) * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20)) *
          (n : ℝ) ^ (r * m - 2) := by ring
    _ ≤ (ε₁ / 8) * (n : ℝ) ^ (r * m - 2) :=
        mul_le_mul_of_nonneg_right hexp_bad (by positivity)

end Helpers

public section

/-- **Spread-out almost-exact fractional `K_r`-packing**: above `δ*_{K_r} + η`, every
`K_r`-divisible balanced `r`-partite graph `G` admits a fractional `K_r`-packing with clique
weights bounded by `C / n^{r - 2}` and every edge covered with total weight in `[1 - ε₀, 1]`. -/
theorem exists_spread_fractional_clique_packing {r : ℕ} (hr : 3 ≤ r)
    {η ε₀ : ℝ} (hη : 0 < η) (hε₀ : 0 < ε₀) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
          G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
          (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
            (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
          ∃ w : Finset (Fin r × Fin n) → ℝ,
            (∀ K, 0 ≤ w K) ∧
            (∀ K, K ∉ G.cliqueFinset r → w K = 0) ∧
            (∀ K, w K ≤ C / (n : ℝ) ^ (r - 2)) ∧
            (∀ e ∈ G.edgeFinset,
              1 - ε₀ ≤ ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), w K ∧
              ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), w K ≤ 1) := by
  classical
  let ε₁ : ℝ := min ε₀ (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (by norm_num)
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hS_ne : {c : ℝ | IsAsymptoticFractionalCliqueDecompBound r c}.Nonempty :=
    ⟨1, isAsymptoticFractionalCliqueDecompBound_one (by omega)⟩
  obtain ⟨c, ⟨_, N_frac, hN_frac⟩, hc_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (show fractionalCliqueDecompThreshold r <
      fractionalCliqueDecompThreshold r + η / 2 by linarith)
  let δ_gap : ℝ := fractionalCliqueDecompThreshold r + η - c
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  obtain ⟨M, hM_pos, hM_inv⟩ : ∃ M : ℕ, 1 ≤ M ∧ (1 : ℝ) / (M : ℝ) ≤ ε₁ / 4 := by
    refine ⟨Nat.ceil (4 / ε₁) + 1, by omega, ?_⟩
    have h1 : 4 / ε₁ ≤ ((Nat.ceil (4 / ε₁) + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (4 / ε₁) ≤ Nat.ceil (4 / ε₁) + 1))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ hε₁_pos).mp h1]
  let ε_var : ℝ := min (δ_gap / 100) (1 / (3000 * (M : ℝ)))
  have hεv_pos : 0 < ε_var := lt_min (by positivity) (by positivity)
  have hεv_δ : ε_var ≤ δ_gap / 100 := min_le_left _ _
  have hεv_M : ε_var ≤ 1 / (3000 * (M : ℝ)) := min_le_right _ _
  have hεv_le1 : ε_var ≤ 1 := hεv_M.trans (by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 3000 * M))
  obtain ⟨N_exp, hN_exp⟩ := exists_poly_exp_lt 1 (c := ε_var ^ 2 / 20)
    (ε := ε₁ / (16 * (r : ℝ) ^ 2)) (by positivity) (by positivity)
  obtain ⟨m, hm_frac, hm_exp, hm_ε, hm_δ, hm_M⟩ :
      ∃ m : ℕ, N_frac ≤ m ∧ N_exp ≤ m ∧ 2 / ε_var ≤ (m : ℝ) ∧
        70 / δ_gap ≤ (m : ℝ) ∧ 1000 * M + 200 ≤ m := by
    refine ⟨max (max N_frac N_exp) (max (max (Nat.ceil (2 / ε_var) + 1)
      (Nat.ceil (70 / δ_gap) + 1)) (1000 * M + 200)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), ?_, ?_,
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
    · exact (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (by omega : Nat.ceil (2 / ε_var) ≤ Nat.ceil (2 / ε_var) + 1)
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
    · exact (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (by omega : Nat.ceil (70 / δ_gap) ≤ Nat.ceil (70 / δ_gap) + 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨Δ, hΔ_pos, hΔ_ge, hΔ_le⟩ :
      ∃ Δ : ℕ, 1 ≤ Δ ∧ 2 * ε_var * (m : ℝ) ≤ (Δ : ℝ) ∧ (Δ : ℝ) ≤ 2 * ε_var * (m : ℝ) + 2 := by
    refine ⟨Nat.ceil (2 * ε_var * (m : ℝ)) + 1, by omega,
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (2 * ε_var * (m : ℝ)) ≤ Nat.ceil (2 * ε_var * (m : ℝ)) + 1)), ?_⟩
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * ε_var * (m : ℝ) by positivity)
    push_cast; linarith
  have hMεm : (M : ℝ) * ε_var ≤ 1 / 3000 := by
    have := mul_le_mul_of_nonneg_left hεv_M (Nat.cast_nonneg M)
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    calc (M : ℝ) * ε_var ≤ (M : ℝ) * (1 / (3000 * (M : ℝ))) := this
      _ = 1 / 3000 := by field_simp
  have hm_big_bal : M * (20 * (17 * Δ + 1)) ≤ m := by
    suffices hR : ((M * (20 * (17 * Δ + 1)) : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hR
    push_cast
    have h1 : (M : ℝ) * (20 * (17 * (Δ : ℝ) + 1)) ≤
        (M : ℝ) * (20 * (17 * (2 * ε_var * (m : ℝ) + 2) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
    have h2 : (M : ℝ) * (20 * (17 * (2 * ε_var * (m : ℝ) + 2) + 1)) =
        680 * ((M : ℝ) * ε_var) * (m : ℝ) + 700 * (M : ℝ) := by ring
    have h3 : 680 * ((M : ℝ) * ε_var) * (m : ℝ) ≤ (680 / 3000 : ℝ) * (m : ℝ) := by nlinarith
    have h4 : (1000 * (M : ℝ) + 200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_M
    linarith
  have hεv_m_bd : 40 * ε_var * (m : ℝ) + 40 ≤ (1 / 2 : ℝ) * (m : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have h4 : 40 * ε_var * (m : ℝ) ≤ (40 / 3000 : ℝ) * (m : ℝ) := by nlinarith
    have h5 : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 200 ≤ m)
    linarith
  have hgap_m : c * (m : ℝ) + 35 * ε_var * (m : ℝ) + 35 ≤
      (fractionalCliqueDecompThreshold r + η) * (m : ℝ) := by
    have h35 : (35 : ℝ) ≤ (δ_gap / 2) * (m : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hm_δ; linarith
    dsimp only [δ_gap] at hεv_δ h35
    nlinarith
  have hexp_bad : 2 * (r : ℝ) ^ 2 * (m : ℝ) * Real.exp (- ε_var ^ 2 * (m : ℝ) / 20) ≤ ε₁ / 8 := by
    have h1 := hN_exp m hm_exp
    simp only [pow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2)
    have heq1 : - (ε_var ^ 2 / 20) * (m : ℝ) = - ε_var ^ 2 * (m : ℝ) / 20 := by ring
    have heq2 : 2 * (r : ℝ) ^ 2 * (ε₁ / (16 * (r : ℝ) ^ 2)) = ε₁ / 8 := by field_simp; ring
    linarith [heq1 ▸ hmul, heq2]
  refine ⟨(m : ℝ) ^ (r - 2), 1, by positivity, fun {n} hn G _ hdiv hmin ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let Good (φ : Fin r → Fin m → Fin n) : Prop :=
    ∀ i j a, i ≠ j →
      |(∑ b : Fin m, if G.Adj (i, φ i a) (j, φ j b) then (1 : ℝ) else 0) -
        (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) / (n : ℝ)| <
        ε_var * (m : ℝ)
  have hGood_pack : ∀ φ, Good φ →
      ∃ wφ : Finset (Fin r × Fin m) → ℝ,
        (∀ K, 0 ≤ wφ K) ∧
        (∀ K, K ∉ (pullbackGraph G φ).cliqueFinset r → wφ K = 0) ∧
        (∀ e ∈ (pullbackGraph G φ).edgeFinset,
          1 - 1 / (M : ℝ) ≤
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wφ K ∧
          ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wφ K ≤ 1) :=
    fun φ hG ↦ exists_good_pullback_packing hr hn hm_pos hM_pos hΔ_pos hη hΔ_ge hΔ_le
      hm_big_bal (by omega) hεv_m_bd hgap_m (fun H _ hd hm' ↦ hN_frac m hm_frac H hd hm')
      G hdiv hmin φ (fun i j a hij ↦ by
        rw [pullbackGraph_deg_eq G φ i j a hij]; exact hG i j a hij)
  let wBase (φ : Fin r → Fin m → Fin n) : Finset (Fin r × Fin m) → ℝ :=
    if h : Good φ then (hGood_pack φ h).choose else fun _ ↦ 0
  have hwBase_nonneg : ∀ φ K, 0 ≤ wBase φ K := fun φ K ↦ by
    dsimp only [wBase]; split_ifs with h
    · exact (hGood_pack φ h).choose_spec.1 K
    · exact le_rfl
  have hwBase_zero : ∀ φ K, K ∉ (pullbackGraph G φ).cliqueFinset r → wBase φ K = 0 :=
    fun φ K hnot ↦ by
      dsimp only [wBase]; split_ifs with h
      · exact (hGood_pack φ h).choose_spec.2.1 K hnot
      · rfl
  have hwBase_edge : ∀ φ, Good φ → ∀ e ∈ (pullbackGraph G φ).edgeFinset,
      1 - 1 / (M : ℝ) ≤
        ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wBase φ K ∧
      ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), wBase φ K ≤ 1 :=
    fun φ hGood e he ↦ by
      simpa only [wBase, hGood, dite_true] using (hGood_pack φ hGood).choose_spec.2.2 e he
  have hwBase_le1 : ∀ φ K, wBase φ K ≤ 1 := fun φ K ↦ by
    by_cases hG : Good φ
    · by_cases hcl : K ∈ (pullbackGraph G φ).cliqueFinset r
      · have hpart_pull : (pullbackGraph G φ).IsMultipartiteWith (multipartitePart r m) :=
          isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
        rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hcl ⟨0, by omega⟩) with
          ⟨x₀, hx₀⟩
        rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hcl ⟨1, by omega⟩) with
          ⟨x₁, hx₁⟩
        have hx0m := Finset.mem_inter.mp (hx₀ ▸ Finset.mem_singleton_self x₀)
        have hx1m := Finset.mem_inter.mp (hx₁ ▸ Finset.mem_singleton_self x₁)
        have hne : x₀ ≠ x₁ := fun heq ↦ by
          have h0 := mem_multipartitePart_iff.mp hx0m.2
          have h1 := mem_multipartitePart_iff.mp (heq ▸ hx1m.2)
          have : (0 : ℕ) = 1 := congrArg Fin.val (h0.symm.trans h1)
          omega
        have hadj := (mem_cliqueFinset_iff.mp hcl).1 hx0m.1 hx1m.1 hne
        have he : s(x₀, x₁) ∈ (pullbackGraph G φ).edgeFinset := mem_edgeFinset.mpr hadj
        have hKmem : K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
            (fun K ↦ ∀ v ∈ s(x₀, x₁), v ∈ K) :=
          Finset.mem_filter.mpr ⟨hcl, fun v hv ↦
            (Sym2.mem_iff.mp hv).elim (· ▸ hx0m.1) (· ▸ hx1m.1)⟩
        exact (Finset.single_le_sum (fun K' _ ↦ hwBase_nonneg φ K') hKmem).trans
          (hwBase_edge φ hG s(x₀, x₁) he).2
      · rw [hwBase_zero φ K hcl]; norm_num
    · simp [wBase, hG]
  let Φ (φ : Fin r → Fin m → Fin n) (x : Fin r × Fin m) : Fin r × Fin n := (x.1, φ x.1 x.2)
  have hΦ_clique : ∀ φ K, K ∈ (pullbackGraph G φ).cliqueFinset r →
      K.image (Φ φ) ∈ G.cliqueFinset r := by
    intro φ K hK
    have hpart_pull : (pullbackGraph G φ).IsMultipartiteWith (multipartitePart r m) :=
      isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
    have hinj : Set.InjOn (Φ φ) (K : Set (Fin r × Fin m)) := by
      intro x hx y hy heq
      have hfst : x.1 = y.1 := (Prod.mk.inj heq).1
      rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hK x.1) with ⟨z, hz⟩
      have hx_eq : x = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_inter.mpr
        ⟨hx, mem_multipartitePart_iff.mpr rfl⟩)
      have hy_eq : y = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_inter.mpr
        ⟨hy, mem_multipartitePart_iff.mpr hfst.symm⟩)
      exact hx_eq.trans hy_eq.symm
    rw [mem_cliqueFinset_iff] at hK ⊢
    refine ⟨fun u hu v hv hne ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨x, hxK, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hyK, rfl⟩
      exact (hK.1 hxK hyK fun h ↦ hne (congrArg (Φ φ) h)).2
    · rw [Finset.card_image_of_injOn hinj, hK.2]
  let denom : ℝ := (m : ℝ) ^ 2 * (n : ℝ) ^ (r * m - 2)
  have hdenom_pos : 0 < denom := by positivity
  let w (K' : Finset (Fin r × Fin n)) : ℝ :=
    (1 / denom) * ∑ φ : Fin r → Fin m → Fin n,
      ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'), wBase φ K
  refine ⟨w, fun K' ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun φ _ ↦
      Finset.sum_nonneg fun K _ ↦ hwBase_nonneg φ K),
    fun K' hnot ↦ ?_, fun K' ↦ ?_, fun e he ↦ ?_⟩
  · dsimp only [w]
    rw [Finset.sum_eq_zero fun φ _ ↦ Finset.sum_eq_zero fun K hK ↦ ?_, mul_zero]
    rcases Finset.mem_filter.mp hK with ⟨hKcl, hKimg⟩
    exact (hnot (hKimg ▸ hΦ_clique φ K hKcl)).elim
  · by_cases hK' : K' ∈ G.cliqueFinset r
    · have huniq : ∀ i : Fin r, ∃ u : Fin n, K' ∩ multipartitePart r n i = {(i, u)} := fun i ↦ by
        rcases Finset.card_eq_one.mp (hdiv.1.card_inter_part_eq_one hK' i) with ⟨⟨i', u⟩, hu⟩
        have hi' : i' = i := mem_multipartitePart_iff.mp
          (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self (i', u))).2
        subst hi'; exact ⟨u, hu⟩
      choose uK huK using huniq
      let K_of (a : Fin r → Fin m) : Finset (Fin r × Fin m) :=
        Finset.univ.image fun i : Fin r ↦ (i, a i)
      have hsum_le : ∑ φ : Fin r → Fin m → Fin n,
          ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
            wBase φ K ≤
          ∑ a : Fin r → Fin m,
            ((Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦
              ∀ i, φ i (a i) = uK i).card : ℝ) := by
        have hinner : ∀ φ : Fin r → Fin m → Fin n,
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
              wBase φ K ≤
            ∑ a : Fin r → Fin m, if ∀ i, φ i (a i) = uK i then (1 : ℝ) else 0 := fun φ ↦ by
          have hsub : ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K') ⊆
              (Finset.univ.filter fun a : Fin r → Fin m ↦ ∀ i, φ i (a i) = uK i).image K_of := by
            intro K hK
            rcases Finset.mem_filter.mp hK with ⟨hKcl, hKimg⟩
            have hpart_pull : (pullbackGraph G φ).IsMultipartiteWith (multipartitePart r m) :=
              isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
            have ha_ex : ∀ i : Fin r, ∃ a : Fin m, K ∩ multipartitePart r m i = {(i, a)} :=
              fun i ↦ by
                rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hKcl i) with
                  ⟨⟨i', a⟩, ha⟩
                have hi' : i' = i := mem_multipartitePart_iff.mp
                  (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self (i', a))).2
                subst hi'; exact ⟨a, ha⟩
            choose a ha using ha_ex
            have hK_eq : K = K_of a := by
              ext ⟨i, x⟩
              simp only [K_of, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · intro hmem
                have hi := Finset.mem_singleton.mp
                  (ha i ▸ Finset.mem_inter.mpr ⟨hmem, mem_multipartitePart_iff.mpr rfl⟩)
                exact ⟨i, hi.symm⟩
              · rintro ⟨j, heq⟩
                exact heq ▸ (Finset.mem_inter.mp (ha j ▸ Finset.mem_singleton_self _)).1
            refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
              hK_eq.symm⟩
            have hmemK : (i, a i) ∈ K :=
              (Finset.mem_inter.mp (ha i ▸ Finset.mem_singleton_self _)).1
            have hmemK' : (i, φ i (a i)) ∈ K' :=
              hKimg ▸ Finset.mem_image_of_mem (Φ φ) hmemK
            have heq := Finset.mem_singleton.mp
              (huK i ▸ Finset.mem_inter.mpr ⟨hmemK', mem_multipartitePart_iff.mpr rfl⟩)
            exact (Prod.mk.inj heq).2
          calc ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
                wBase φ K
              ≤ ∑ _ ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
                  (1 : ℝ) := Finset.sum_le_sum fun K _ ↦ hwBase_le1 φ K
            _ = (((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K')).card :=
                by simp
            _ ≤ ((Finset.univ.filter fun a : Fin r → Fin m ↦
                  ∀ i, φ i (a i) = uK i).image K_of).card :=
                Nat.cast_le.mpr (Finset.card_le_card hsub)
            _ ≤ (Finset.univ.filter fun a : Fin r → Fin m ↦ ∀ i, φ i (a i) = uK i).card :=
                Nat.cast_le.mpr Finset.card_image_le
            _ = ∑ a : Fin r → Fin m, if ∀ i, φ i (a i) = uK i then (1 : ℝ) else 0 := by
                rw [Finset.sum_boole]
        calc ∑ φ : Fin r → Fin m → Fin n, _
            ≤ ∑ φ : Fin r → Fin m → Fin n,
                ∑ a : Fin r → Fin m, if ∀ i, φ i (a i) = uK i then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun φ _ ↦ hinner φ
          _ = ∑ a : Fin r → Fin m,
                ∑ φ : Fin r → Fin m → Fin n, if ∀ i, φ i (a i) = uK i then (1 : ℝ) else 0 :=
              Finset.sum_comm
          _ = _ := by simp_rw [Finset.sum_boole]
      have hcard_a : ∀ a : Fin r → Fin m,
          (Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦ ∀ i, φ i (a i) = uK i).card =
            n ^ (r * m - r) := fun a ↦ by
        let Rest := {p : Fin r × Fin m // p.2 ≠ a p.1}
        have hcard_Rest : Fintype.card Rest = r * m - r := by
          rw [Fintype.card_subtype]
          have h2 : (Finset.univ.filter fun p : Fin r × Fin m ↦ p.2 = a p.1).card = r := by
            have hbi : (Finset.univ.filter fun p : Fin r × Fin m ↦ p.2 = a p.1) =
                Finset.univ.image (fun i : Fin r ↦ (i, a i)) := by
              ext ⟨i, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image]
              exact ⟨fun h ↦ ⟨i, Prod.ext rfl h.symm⟩, fun ⟨j, hj⟩ ↦ by
                rcases Prod.mk.inj hj with ⟨rfl, h2⟩; exact h2.symm⟩
            rw [hbi, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin r × Fin m))) (p := fun p ↦ p.2 = a p.1)
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h2] at htot
          simp_rw [ne_eq]
          omega
        have hbij : (Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦
            ∀ i, φ i (a i) = uK i).card = Fintype.card (Rest → Fin n) := by
          refine Finset.card_bij (fun φ _ p ↦ φ p.1.1 p.1.2)
            (fun _ _ ↦ Finset.mem_univ _) (fun φ₁ h1 φ₂ h2 heq ↦ ?_) (fun g _ ↦ ?_)
          · funext i b
            by_cases hba : b = a i
            · subst hba
              exact ((Finset.mem_filter.mp h1).2 i).trans ((Finset.mem_filter.mp h2).2 i).symm
            · exact congrFun heq ⟨(i, b), hba⟩
          · refine ⟨fun i b ↦ if h : b = a i then uK i else g ⟨(i, b), h⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩, ?_⟩
            funext ⟨⟨i, b⟩, hne⟩; simp [hne]
        rw [hbij, Fintype.card_fun, Fintype.card_fin, hcard_Rest]
      have hnum_le : ∑ φ : Fin r → Fin m → Fin n,
          ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
            wBase φ K ≤ (m : ℝ) ^ r * (n : ℝ) ^ (r * m - r) := by
        refine hsum_le.trans ?_
        simp_rw [hcard_a]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      have hdiv_eq : (1 / denom) * ((m : ℝ) ^ r * (n : ℝ) ^ (r * m - r)) =
          (m : ℝ) ^ (r - 2) / (n : ℝ) ^ (r - 2) := by
        dsimp only [denom]
        have hrm1 : r * m - r + (r - 2) = r * m - 2 := by
          have : r ≤ r * m := Nat.le_mul_of_pos_right r hm_pos
          omega
        have hm_r : (m : ℝ) ^ r = (m : ℝ) ^ 2 * (m : ℝ) ^ (r - 2) := by
          rw [← pow_add, show 2 + (r - 2) = r by omega]
        have hn_r : (n : ℝ) ^ (r * m - 2) = (n : ℝ) ^ (r * m - r) * (n : ℝ) ^ (r - 2) := by
          rw [← pow_add, hrm1]
        rw [hm_r, hn_r]
        have hm2_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_rpos.ne'
        have hn_ne : (n : ℝ) ^ (r * m - r) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        have hnr2_ne : (n : ℝ) ^ (r - 2) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        field_simp
      calc w K' ≤ (1 / denom) * ((m : ℝ) ^ r * (n : ℝ) ^ (r * m - r)) :=
            mul_le_mul_of_nonneg_left hnum_le (by positivity)
        _ = (m : ℝ) ^ (r - 2) / (n : ℝ) ^ (r - 2) := hdiv_eq
    · have hw0 : w K' = 0 := by
        dsimp only [w]
        rw [Finset.sum_eq_zero fun φ _ ↦ Finset.sum_eq_zero fun K hK ↦ ?_, mul_zero]
        rcases Finset.mem_filter.mp hK with ⟨hKcl, hKimg⟩
        exact (hK' (hKimg ▸ hΦ_clique φ K hKcl)).elim
      rw [hw0]; positivity
  · induction e with | _ u v =>
    rcases u with ⟨i₀, u₀⟩
    rcases v with ⟨j₀, v₀⟩
    have hadj_G : G.Adj (i₀, u₀) (j₀, v₀) := mem_edgeFinset.mp he
    have hi0j0 : i₀ ≠ j₀ := fun heq ↦
      hdiv.1.2.2 i₀ (i₀, u₀) (mem_multipartitePart_iff.mpr rfl) (j₀, v₀)
        (mem_multipartitePart_iff.mpr heq.symm) hadj_G
    have hsum_edge : ∑ K' ∈ (G.cliqueFinset r).filter
          (fun K' ↦ ∀ z ∈ s((i₀, u₀), (j₀, v₀)), z ∈ K'), w K' =
        (1 / denom) * ∑ a₀ : Fin m, ∑ b₀ : Fin m,
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦ φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
      dsimp only [w]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hphi_eq : ∀ φ : Fin r → Fin m → Fin n,
          ∑ K' ∈ (G.cliqueFinset r).filter (fun K' ↦ ∀ z ∈ s((i₀, u₀), (j₀, v₀)), z ∈ K'),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
              wBase φ K =
          ∑ a₀ : Fin m, ∑ b₀ : Fin m,
            if φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀ then
              ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K
            else 0 := fun φ ↦ by
        have hpart_pull : (pullbackGraph G φ).IsMultipartiteWith (multipartitePart r m) :=
          isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
        let S_e := ((pullbackGraph G φ).cliqueFinset r).filter
          (fun K ↦ ∀ z ∈ s((i₀, u₀), (j₀, v₀)), z ∈ K.image (Φ φ))
        have hLHS : ∑ K' ∈ (G.cliqueFinset r).filter
              (fun K' ↦ ∀ z ∈ s((i₀, u₀), (j₀, v₀)), z ∈ K'),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter (fun K ↦ K.image (Φ φ) = K'),
              wBase φ K = ∑ K ∈ S_e, wBase φ K := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun K ↦ K.image (Φ φ)) (s := S_e)
            (t := (G.cliqueFinset r).filter (fun K' ↦ ∀ z ∈ s((i₀, u₀), (j₀, v₀)), z ∈ K'))]
          · refine Finset.sum_congr rfl fun K' hK' ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext K; simp only [S_e, Finset.mem_filter]
            exact ⟨fun ⟨hKcl, hEq⟩ ↦ ⟨⟨hKcl, hEq.symm ▸ (Finset.mem_filter.mp hK').2⟩, hEq⟩,
              fun ⟨⟨hKcl, _⟩, hEq⟩ ↦ ⟨hKcl, hEq⟩⟩
          · intro K hK
            rcases Finset.mem_filter.mp hK with ⟨hKcl, hmem⟩
            exact Finset.mem_filter.mpr ⟨hΦ_clique φ K hKcl, hmem⟩
        have hRHS : ∑ a₀ : Fin m, ∑ b₀ : Fin m,
            (if φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀ then
              ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K
            else 0) = ∑ K ∈ S_e, wBase φ K := by
          let Pset := (Finset.univ : Finset (Fin m × Fin m)).filter
            fun p ↦ φ i₀ p.1 = u₀ ∧ φ j₀ p.2 = v₀
          have h1 : (∑ a₀ : Fin m, ∑ b₀ : Fin m,
              if φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀ then
                ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                  (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K
              else 0) =
              ∑ p ∈ Pset, ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, p.1), (j₀, p.2)), z ∈ K), wBase φ K := by
            rw [← Fintype.sum_prod_type', Finset.sum_filter]
          rw [h1, ← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext K
            simp only [Finset.mem_biUnion, Pset, Finset.mem_filter, Finset.mem_univ, true_and, S_e]
            constructor
            · rintro ⟨⟨a₀, b₀⟩, ⟨ha0, hb0⟩, hKcl, hmem⟩
              refine ⟨hKcl, fun z hz ↦ ?_⟩
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact Finset.mem_image.mpr
                  ⟨(i₀, a₀), hmem _ (Sym2.mem_mk_left _ _), Prod.ext rfl ha0⟩
              · exact Finset.mem_image.mpr
                  ⟨(j₀, b₀), hmem _ (Sym2.mem_mk_right _ _), Prod.ext rfl hb0⟩
            · rintro ⟨hKcl, hmem⟩
              rcases Finset.mem_image.mp (hmem _ (Sym2.mem_mk_left _ _)) with ⟨⟨i₁, a₀⟩, haK, haeq⟩
              rcases Finset.mem_image.mp (hmem _ (Sym2.mem_mk_right _ _)) with ⟨⟨j₁, b₀⟩, hbK, hbeq⟩
              rcases Prod.mk.inj haeq with ⟨rfl, ha0⟩
              rcases Prod.mk.inj hbeq with ⟨rfl, hb0⟩
              exact ⟨(a₀, b₀), ⟨ha0, hb0⟩, hKcl, fun z hz ↦
                (Sym2.mem_iff.mp hz).elim (· ▸ haK) (· ▸ hbK)⟩
          · intro p₁ _ p₂ _ hne
            refine Finset.disjoint_left.mpr fun K hK1 hK2 ↦ hne ?_
            have hKcl := (Finset.mem_filter.mp hK1).1
            rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hKcl i₀) with ⟨x₀, hx₀⟩
            rcases Finset.card_eq_one.mp (hpart_pull.card_inter_part_eq_one hKcl j₀) with ⟨y₀, hy₀⟩
            have ha1 := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp hK1).2 _ (Sym2.mem_mk_left _ _),
                mem_multipartitePart_iff.mpr rfl⟩)
            have ha2 := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp hK2).2 _ (Sym2.mem_mk_left _ _),
                mem_multipartitePart_iff.mpr rfl⟩)
            have hb1 := Finset.mem_singleton.mp (hy₀ ▸ Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp hK1).2 _ (Sym2.mem_mk_right _ _),
                mem_multipartitePart_iff.mpr rfl⟩)
            have hb2 := Finset.mem_singleton.mp (hy₀ ▸ Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp hK2).2 _ (Sym2.mem_mk_right _ _),
                mem_multipartitePart_iff.mpr rfl⟩)
            exact Prod.ext (Prod.mk.inj (ha1.trans ha2.symm)).2
              (Prod.mk.inj (hb1.trans hb2.symm)).2
        exact hLHS.trans hRHS.symm
      simp_rw [hphi_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hsum_edge]
    constructor
    · have hinner_ge : ∀ a₀ b₀ : Fin m,
          (1 - ε₁) * (n : ℝ) ^ (r * m - 2) ≤
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦
              φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
              ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
        intro a₀ b₀
        let Ω := Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦ φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀
        have hbad_eq : (Ω.filter fun φ ↦ ¬ Good φ) = Ω.filter (fun φ ↦
            ∃ i j a, i ≠ j ∧
              ε_var * (m : ℝ) ≤
                |(∑ b : Fin m, if G.Adj (i, φ i a) (j, φ j b) then (1 : ℝ) else 0) -
                  (m : ℝ) * (G.crossDegree (multipartitePart r n j) (i, φ i a) : ℝ) /
                    (n : ℝ)|) := by
          ext φ; simp only [Finset.mem_filter, Good, not_forall, not_lt, exists_prop]
        have hbad := card_bad_pinned_phi_le hn G hεv_pos hεv_le1 hm_ε hexp_bad hi0j0 a₀ b₀ u₀ v₀
        dsimp only at hbad
        rw [← hbad_eq] at hbad
        have hgood_card : (1 - ε₁ / 8) * (n : ℝ) ^ (r * m - 2) ≤
            ((Ω.filter Good).card : ℝ) := by
          have htot := Finset.card_filter_add_card_filter_not (s := Ω) (p := Good)
          have htotR : ((Ω.filter Good).card : ℝ) + ((Ω.filter fun φ ↦ ¬ Good φ).card : ℝ) =
              (n : ℝ) ^ (r * m - 2) := by
            have := congrArg (Nat.cast (R := ℝ)) htot
            rw [Nat.cast_add, card_pinned_phi hi0j0 a₀ b₀ u₀ v₀, Nat.cast_pow] at this
            exact this
          linarith
        have hterm_ge : ∀ φ ∈ Ω.filter Good,
            1 - 1 / (M : ℝ) ≤
              ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
          intro φ hφ
          rcases Finset.mem_filter.mp hφ with ⟨hΩm, hG⟩
          rcases (Finset.mem_filter.mp hΩm).2 with ⟨ha0, hb0⟩
          have he_pull : s((i₀, a₀), (j₀, b₀)) ∈ (pullbackGraph G φ).edgeFinset :=
            mem_edgeFinset.mpr ⟨hi0j0, by rw [ha0, hb0]; exact hadj_G⟩
          exact (hwBase_edge φ hG _ he_pull).1
        have hsum1 : ((Ω.filter Good).card : ℝ) * (1 - 1 / (M : ℝ)) ≤
            ∑ φ ∈ Ω, ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
          calc ((Ω.filter Good).card : ℝ) * (1 - 1 / (M : ℝ))
              = ∑ _ ∈ Ω.filter Good, (1 - 1 / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ φ ∈ Ω.filter Good, ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                  (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K :=
                Finset.sum_le_sum hterm_ge
            _ ≤ ∑ φ ∈ Ω, ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                  (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun φ _ _ ↦
                  Finset.sum_nonneg fun K _ ↦ hwBase_nonneg φ K
        have hM_ge0 : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
          have : 1 / (M : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hM_pos)]; exact_mod_cast hM_pos
          linarith
        have hprod_ge : (1 - ε₁) * (n : ℝ) ^ (r * m - 2) ≤
            (1 - ε₁ / 8) * (n : ℝ) ^ (r * m - 2) * (1 - 1 / (M : ℝ)) := by
          have hcoef : 1 - ε₁ ≤ (1 - ε₁ / 8) * (1 - 1 / (M : ℝ)) := by nlinarith
          have := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (r * m - 2))
          linarith
        exact hprod_ge.trans ((mul_le_mul_of_nonneg_right hgood_card hM_ge0).trans hsum1)
      have htot_ge : (1 - ε₁) * denom ≤
          ∑ a₀ : Fin m, ∑ b₀ : Fin m,
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦
              φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
              ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
                (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
        calc (1 - ε₁) * denom
            = ∑ _ : Fin m, ∑ _ : Fin m, (1 - ε₁) * (n : ℝ) ^ (r * m - 2) := by
              simp [denom]; ring
          _ ≤ _ := Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun b₀ _ ↦ hinner_ge a₀ b₀
      have h1 : 1 - ε₁ ≤ (1 / denom) * ∑ a₀ : Fin m, ∑ b₀ : Fin m,
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦
            φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K := by
        have := mul_le_mul_of_nonneg_left htot_ge (by positivity : (0 : ℝ) ≤ 1 / denom)
        have hcancel : (1 / denom) * ((1 - ε₁) * denom) = 1 - ε₁ := by
          field_simp [hdenom_pos.ne']
        linarith
      linarith
    · have hinner_le : ∀ a₀ b₀ : Fin m,
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦
            φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K ≤
          (n : ℝ) ^ (r * m - 2) := by
        intro a₀ b₀
        let Ω := Finset.univ.filter fun φ : Fin r → Fin m → Fin n ↦ φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀
        calc ∑ φ ∈ Ω, ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K
            ≤ ∑ _ ∈ Ω, (1 : ℝ) := by
              refine Finset.sum_le_sum fun φ hφ ↦ ?_
              by_cases hG : Good φ
              · rcases (Finset.mem_filter.mp hφ).2 with ⟨ha0, hb0⟩
                have he_pull : s((i₀, a₀), (j₀, b₀)) ∈ (pullbackGraph G φ).edgeFinset :=
                  mem_edgeFinset.mpr ⟨hi0j0, by rw [ha0, hb0]; exact hadj_G⟩
                exact (hwBase_edge φ hG _ he_pull).2
              · simp [wBase, hG]
          _ = (Ω.card : ℝ) := by simp
          _ = (n : ℝ) ^ (r * m - 2) := by rw [card_pinned_phi hi0j0 a₀ b₀ u₀ v₀]; push_cast; rfl
      have htot_le : ∑ a₀ : Fin m, ∑ b₀ : Fin m,
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin m → Fin n ↦
            φ i₀ a₀ = u₀ ∧ φ j₀ b₀ = v₀),
            ∑ K ∈ ((pullbackGraph G φ).cliqueFinset r).filter
              (fun K ↦ ∀ z ∈ s((i₀, a₀), (j₀, b₀)), z ∈ K), wBase φ K ≤ denom := by
        calc _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, (n : ℝ) ^ (r * m - 2) :=
              Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun b₀ _ ↦ hinner_le a₀ b₀
          _ = denom := by simp [denom]; ring
      calc (1 / denom) * _ ≤ (1 / denom) * denom :=
            mul_le_mul_of_nonneg_left htot_le (by positivity)
        _ = 1 := one_div_mul_cancel hdenom_pos.ne'

end

end SimpleGraph
