module

public import PaperLib.Probability.GenericChaining.BernsteinChaining

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Additive Two-Distance Bernstein Generic Chaining (Finite Index Sets)

This module formalizes Talagrand's **additive** two-distance Bernstein generic chaining tail
inequality on finite nonempty index sets `T`, where the deviation parameter `u > 0` multiplies
only the diameters `Δ₁, Δ₂` rather than the generic chaining functionals `γ₁` and `γ₂`:
`μ.real {ω | 64 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω - X t₀ ω|} ≤`
`4 * exp (-u)`.

It provides base-point and symmetric pairwise tail bounds (both linear in `(u, √u)` and squared in
`(u^2, u)`), non-centered single-variable supremum tail bounds via base-point splitting, and a
sub-Gaussian specialization (`HasSubgaussianMGF`).

## Main declarations

- `ProbabilityTheory.bernstein_chaining_additive_tail_base_lt`,
  `ProbabilityTheory.bernstein_chaining_additive_tail_base_sq_lt`,
  `ProbabilityTheory.bernstein_chaining_additive_tail_lt`,
  `ProbabilityTheory.bernstein_chaining_additive_tail_sq_lt`:
  finite-set additive two-distance Bernstein chaining tail inequalities.
- `ProbabilityTheory.bernstein_chaining_additive_sup_tail_lt_of_base_tail`,
  `ProbabilityTheory.bernstein_chaining_additive_sup_tail_lt_of_base_ae_zero`:
  non-centered finite-set supremum tail bounds via base-point splitting.
- `ProbabilityTheory.bernstein_chaining_subgaussian_additive_tail_base_lt`,
  `ProbabilityTheory.bernstein_chaining_subgaussian_additive_tail_lt`:
  finite-set sub-Gaussian (`HasSubgaussianMGF`) additive tail inequalities.
- `ProbabilityTheory.exists_additive_bernstein_chaining_finset_witness`,
  `ProbabilityTheory.exists_not_additive_bernstein_tail_fin2`:
  positive and negative non-vacuity witnesses on `Fin 2 → ℝ`.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section ChainingHelpers

private lemma pseudometric_nonneg_of_finset {α : Type*} {T : Set α} {d : α → α → ℝ}
    (hdiag : ∀ x ∈ T, d x x = 0) (hsymm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) : 0 ≤ d x y := by
  have h1 := htri x hx y hy x hx; rw [hdiag x hx, hsymm y hy x hx] at h1; linarith

private lemma biInf_ofReal_eq_finset_inf' {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) :
    (⨅ s ∈ S, ENNReal.ofReal (f s)) = ENNReal.ofReal (S.inf' hS f) := by
  apply le_antisymm
  · obtain ⟨s, hs, hsmin⟩ := S.exists_mem_eq_inf' hS f; rw [hsmin]; exact iInf₂_le s hs
  · exact le_iInf₂ fun s hs ↦ ENNReal.ofReal_le_ofReal (Finset.inf'_le f hs)

private lemma nearest_partial_sum_le {α : Type*} {T : Finset α} {d : α → α → ℝ}
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq (T : Set α) S) {e M : ℝ} (hM : 0 ≤ M)
    {t : α} {p : ℕ → α} (hp_nn : ∀ m, 0 ≤ d t (p m))
    (hp_min : ∀ m, ∀ s ∈ S m, d t (p m) ≤ d t s)
    (hsum : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / e)) *
        (⨅ s ∈ S n, ENNReal.ofReal (d t s)) ≤ ENNReal.ofReal M) (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / e) * d t (p m) ≤ M := by
  have h1 : ENNReal.ofReal (∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / e) * d t (p m)) ≤
      ENNReal.ofReal M := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (by positivity) (hp_nn m)]
    refine (sum_le_tsum (Finset.range N)).trans ((tsum_le_tsum fun m ↦ ?_).trans hsum)
    rw [ENNReal.ofReal_mul (by positivity), biInf_ofReal_eq_finset_inf' (hS.nonempty m)]
    exact mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Finset.le_inf' (hS.nonempty m) _ (hp_min m))) _
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

private noncomputable def addPsi {α : Type*} (d₁ d₂ : α → α → ℝ)
    (k : ℕ) (a b x : α) : ℝ :=
  24 * (2 : ℝ) ^ k * d₁ x a + 24 * (2 : ℝ) ^ ((k : ℝ) / 2) * d₂ x b

private noncomputable def addTailThresh {α : Type*} (d₁ d₂ : α → α → ℝ)
    (n : ℕ) (x y : α) : ℝ :=
  (2 : ℝ) ^ (n + 3) * d₁ x y + Real.sqrt ((2 : ℝ) ^ (n + 3)) * d₂ x y

private lemma addChaining_terminal_zero {α : Type*} {T : Finset α} {d₁ d₂ : α → α → ℝ}
    (hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    {p q ch : ℕ → α → α} (hpT : ∀ k t, p k t ∈ T) (hqT : ∀ k t, q k t ∈ T)
    (hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁)
    (hq_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂)
    (hch_min : ∀ m, ∀ t ∈ T,
      addPsi d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤ addPsi d₁ d₂ m (p m t) (q m t) t) :
    ∃ N : ℕ, ∀ t ∈ T, d₁ t (ch N t) = 0 ∧ d₂ t (ch N t) = 0 := by
  classical
  let posDists : Finset ℝ :=
    ((T ×ˢ T).image (fun xy ↦ d₁ xy.1 xy.2) ∪ (T ×ˢ T).image (fun xy ↦ d₂ xy.1 xy.2)).filter
      (fun x ↦ 0 < x)
  let δ : ℝ := if hne : posDists.Nonempty then posDists.min' hne else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem posDists hne)).2
    · norm_num
  have hgap : ∀ {v : ℝ}, 0 ≤ v → (0 < v → v ∈ posDists) → v < δ → v = 0 := by
    intro v hnn hmem hlt; by_contra hne0
    have hmem' := hmem (lt_of_le_of_ne hnn (Ne.symm hne0))
    have hmin : δ ≤ v := by
      simp only [δ, show posDists.Nonempty from ⟨v, hmem'⟩, ↓reduceDIte]
      exact Finset.min'_le _ _ hmem'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M₁ + M₂) / δ + 1)
  refine ⟨2 * N₀ + 1, fun t ht ↦ ?_⟩; set m : ℕ := 2 * N₀
  have hm_ge : (M₁ + M₂) / δ < (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have h1 : (2 : ℝ) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ N₀ := by
      rw [show ((m : ℝ) / 2) = (N₀ : ℝ) by dsimp only [m]; push_cast; ring, Real.rpow_natCast]
    have h2 : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hm_ge1 : (M₁ + M₂) / δ < (2 : ℝ) ^ m := hm_ge.trans_le <| by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp_lt : d₁ t (p m t) < δ := by
    have h1 := (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (by positivity) (hd₁_nn t ht _ (hpT k t)))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hp_sum t ht (m + 1))
    have := (div_lt_iff₀ hδ_pos).mp hm_ge1; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  have hq_lt : d₂ t (q m t) < δ := by
    have h1 := (Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * d₂ t (q k t))
      (fun k _ ↦ mul_nonneg (by positivity) (hd₂_nn t ht _ (hqT k t)))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hq_sum t ht (m + 1))
    have := (div_lt_iff₀ hδ_pos).mp hm_ge
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m : ℝ) / 2)]
  have hp0 : d₁ t (p m t) = 0 := hgap (hd₁_nn t ht _ (hpT m t))
    (fun hpos ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(t, p m t), Finset.mem_product.mpr ⟨ht, hpT m t⟩, rfl⟩), hpos⟩) hp_lt
  have hq0 : d₂ t (q m t) = 0 := hgap (hd₂_nn t ht _ (hqT m t))
    (fun hpos ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(t, q m t), Finset.mem_product.mpr ⟨ht, hqT m t⟩, rfl⟩), hpos⟩) hq_lt
  have hmin_psi : addPsi d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤ 0 := by
    simpa [addPsi, hp0, hq0] using hch_min m t ht
  have hrep_T : ch (m + 1) t ∈ T := hchT (m + 1) t ht
  have hrep_d1_nn := hd₁_nn _ hrep_T _ (hpT m t); have hrep_d2_nn := hd₂_nn _ hrep_T _ (hqT m t)
  have hc1_pos : 0 < 24 * (2 : ℝ) ^ m := by positivity
  have hc2_pos : 0 < 24 * (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
  have hrep_d1 : d₁ (ch (m + 1) t) (p m t) = 0 := by dsimp only [addPsi] at hmin_psi; nlinarith
  have hrep_d2 : d₂ (ch (m + 1) t) (q m t) = 0 := by dsimp only [addPsi] at hmin_psi; nlinarith
  exact ⟨le_antisymm ((hd₁_tri t ht _ (hpT m t) _ hrep_T).trans_eq
      (by rw [hd₁_symm _ (hpT m t) _ hrep_T, hp0, hrep_d1, add_zero])) (hd₁_nn t ht _ hrep_T),
    le_antisymm ((hd₂_tri t ht _ (hqT m t) _ hrep_T).trans_eq
      (by rw [hd₂_symm _ (hqT m t) _ hrep_T, hq0, hrep_d2, add_zero])) (hd₂_nn t ht _ hrep_T)⟩

private lemma addChaining_cards_le {α : Type*} [DecidableEq α] {T : Finset α}
    {S₁ S₂ : ℕ → Finset α} (hS₁ : ∀ m, (S₁ m).card ≤ 2 ^ (2 ^ m))
    (hS₂ : ∀ m, (S₂ m).card ≤ 2 ^ (2 ^ m)) {p q : ℕ → α → α} (ch : ℕ → α → α)
    (hp : ∀ k t, p k t ∈ S₁ k) (hq : ∀ k t, q k t ∈ S₂ k) {t₀ : α}
    (hch0 : ∀ t ∈ T, ch 0 t = t₀)
    (hch_rep : ∀ m, ∃ f : α × α → α, ∀ t ∈ T, ch (m + 1) t = f (p m t, q m t)) :
    (∀ k, (T.image (ch k)).card ≤ 2 ^ (2 ^ k)) ∧
      (∀ n, (T.image (fun t ↦ (ch (n + 1) t, ch n t))).card ≤ 2 ^ (2 ^ (n + 2))) := by
  have himg_card : ∀ k : ℕ, (T.image (ch k)).card ≤ 2 ^ (2 ^ k) := fun k ↦ by
    cases k with
    | zero =>
      have hsub : T.image (ch 0) ⊆ ({t₀} : Finset α) := fun x hx ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx; simp [hch0 t ht]
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ m =>
      obtain ⟨f, hf⟩ := hch_rep m
      have hsub : T.image (ch (m + 1)) ⊆ (S₁ m ×ˢ S₂ m).image f := fun x hx ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr
          ⟨(p m t, q m t), Finset.mem_product.mpr ⟨hp m t, hq m t⟩, (hf t ht).symm⟩
      calc (T.image (ch (m + 1))).card
          ≤ (S₁ m ×ˢ S₂ m).card := (Finset.card_le_card hsub).trans Finset.card_image_le
        _ = (S₁ m).card * (S₂ m).card := Finset.card_product _ _
        _ ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := Nat.mul_le_mul (hS₁ m) (hS₂ m)
        _ = 2 ^ (2 ^ (m + 1)) := by rw [← pow_add, ← two_mul, ← pow_succ']
  refine ⟨himg_card, fun n ↦ ?_⟩
  have hsub : T.image (fun t ↦ (ch (n + 1) t, ch n t)) ⊆
      T.image (ch (n + 1)) ×ˢ T.image (ch n) := fun xy hxy ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxy
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩
  calc (T.image (fun t ↦ (ch (n + 1) t, ch n t))).card
      ≤ (T.image (ch (n + 1)) ×ˢ T.image (ch n)).card := Finset.card_le_card hsub
    _ = (T.image (ch (n + 1))).card * (T.image (ch n)).card := Finset.card_product _ _
    _ ≤ 2 ^ (2 ^ (n + 1)) * 2 ^ (2 ^ n) := Nat.mul_le_mul (himg_card (n + 1)) (himg_card n)
    _ = 2 ^ (2 ^ (n + 1) + 2 ^ n) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ (n + 2)) := Nat.pow_le_pow_right (by decide) <| by
        have hle2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_two]; omega

private lemma sum_weighted_adj_le (N : ℕ) {w a : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Finset.range N, w n * (a (n + 1) + a n) ≤
      w 0 * a 0 + ∑ m ∈ Finset.range N, (w m + w (m + 1)) * a (m + 1) := by
  have h0 : ∑ n ∈ Finset.range (N + 1), w n * a n =
      w 0 * a 0 + ∑ m ∈ Finset.range N, w (m + 1) * a (m + 1) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  have hshift : ∑ n ∈ Finset.range N, w n * a n ≤
      w 0 * a 0 + ∑ m ∈ Finset.range N, w (m + 1) * a (m + 1) := by
    rw [← h0, Finset.sum_range_succ]; linarith [mul_nonneg (hw N) (ha N)]
  calc ∑ n ∈ Finset.range N, w n * (a (n + 1) + a n)
      = (∑ m ∈ Finset.range N, w m * a (m + 1)) + ∑ n ∈ Finset.range N, w n * a n := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (∑ m ∈ Finset.range N, w m * a (m + 1)) +
          (w 0 * a 0 + ∑ m ∈ Finset.range N, w (m + 1) * a (m + 1)) := by gcongr
    _ = w 0 * a 0 + ∑ m ∈ Finset.range N, (w m + w (m + 1)) * a (m + 1) := by
        rw [← add_assoc, add_comm (∑ m ∈ Finset.range N, _), add_assoc, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma addChaining_tail_thresh_sum_le {α : Type*} {T : Finset α} {d₁ d₂ : α → α → ℝ}
    (hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    {p q ch : ℕ → α → α} (hpT : ∀ k t, p k t ∈ T) (hqT : ∀ k t, q k t ∈ T)
    (hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T) {t₀ t₁₀ t₂₀ : α}
    (ht₀ : t₀ ∈ T) (ht₁₀ : t₁₀ ∈ T) (ht₂₀ : t₂₀ ∈ T)
    (hch0 : ∀ t ∈ T, ch 0 t = t₀) (hp0 : ∀ x, p 0 x = t₁₀) (hq0 : ∀ x, q 0 x = t₂₀)
    {M₁ M₂ : ℝ} (hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁)
    (hq_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂)
    (hch_min : ∀ m, ∀ t ∈ T,
      addPsi d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤ addPsi d₁ d₂ m (p m t) (q m t) t)
    (k_star N : ℕ) {t : α} (ht : t ∈ T) :
    ∑ n ∈ Finset.Ico k_star N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
      64 * (M₁ + M₂) := by
  have hIco_le : ∑ n ∈ Finset.Ico k_star N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
      ∑ n ∈ Finset.range N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) fun n _ _ ↦ add_nonneg
        (mul_nonneg (by positivity) (hd₁_nn _ (hchT (n + 1) t ht) _ (hchT n t ht)))
        (mul_nonneg (Real.sqrt_nonneg _) (hd₂_nn _ (hchT (n + 1) t ht) _ (hchT n t ht)))
  let a : ℕ → ℝ := fun k ↦ d₁ t (ch k t); let b : ℕ → ℝ := fun k ↦ d₂ t (ch k t)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ hd₁_nn t ht _ (hchT k t ht)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ hd₂_nn t ht _ (hchT k t ht)
  let w₁ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 3)
  let w₂ : ℕ → ℝ := fun n ↦ 3 * (2 : ℝ) ^ ((n : ℝ) / 2)
  have hsqrt_le : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ (n + 3)) ≤ w₂ n := fun n ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by dsimp only [w₂]; positivity, ?_⟩
    have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; simp [Real.rpow_natCast]
    dsimp only [w₂]; rw [mul_pow, hsq, show (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n by
      rw [pow_add]; norm_num; ring]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have hstep : ∀ n : ℕ, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
      w₁ n * (a (n + 1) + a n) + w₂ n * (b (n + 1) + b n) := fun n ↦ by
    have hd1 : d₁ (ch (n + 1) t) (ch n t) ≤ a (n + 1) + a n := by
      simpa [a, hd₁_symm _ (hchT (n + 1) t ht) t ht] using
        hd₁_tri _ (hchT (n + 1) t ht) t ht _ (hchT n t ht)
    have hd2 : d₂ (ch (n + 1) t) (ch n t) ≤ b (n + 1) + b n := by
      simpa [b, hd₂_symm _ (hchT (n + 1) t ht) t ht] using
        hd₂_tri _ (hchT (n + 1) t ht) t ht _ (hchT n t ht)
    exact add_le_add (mul_le_mul_of_nonneg_left hd1 (pow_nonneg zero_le_two _))
      (mul_le_mul (hsqrt_le n) hd2 (hd₂_nn _ (hchT (n + 1) t ht) _ (hchT n t ht))
        (by dsimp only [w₂]; positivity))
  have hsum₁ : ∑ n ∈ Finset.range N, w₁ n * (a (n + 1) + a n) ≤
      8 * a 0 + ∑ m ∈ Finset.range N, 24 * (2 : ℝ) ^ m * a (m + 1) := by
    have hw1 : w₁ 0 = 8 := by simp [w₁]; norm_num
    have hw1_step : ∀ m : ℕ, w₁ m + w₁ (m + 1) = 24 * (2 : ℝ) ^ m := fun m ↦ by
      dsimp only [w₁]; rw [pow_add, pow_add]; norm_num; ring
    simpa [hw1, hw1_step] using
      sum_weighted_adj_le N (w := w₁) (fun _ ↦ pow_nonneg zero_le_two _) ha_nn
  have hsum₂ : ∑ n ∈ Finset.range N, w₂ n * (b (n + 1) + b n) ≤
      3 * b 0 + ∑ m ∈ Finset.range N, 24 * (2 : ℝ) ^ ((m : ℝ) / 2) * b (m + 1) := by
    have hw2_step : ∀ m : ℕ, w₂ m + w₂ (m + 1) ≤ 24 * (2 : ℝ) ^ ((m : ℝ) / 2) := fun m ↦ by
      have hsucc : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm,
          ← Real.sqrt_eq_rpow]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      have hwpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
      dsimp only [w₂]; rw [hsucc]; nlinarith
    have hbase := sum_weighted_adj_le N (w := w₂)
      (fun _ ↦ mul_nonneg (by norm_num) (by positivity)) hb_nn
    rw [show w₂ 0 = 3 by simp [w₂]] at hbase
    exact hbase.trans (add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hw2_step m) (hb_nn (m + 1))))
  have hcell : ∀ m : ℕ, 24 * (2 : ℝ) ^ m * a (m + 1) + 24 * (2 : ℝ) ^ ((m : ℝ) / 2) * b (m + 1) ≤
      48 * ((2 : ℝ) ^ m * d₁ t (p m t)) + 48 * ((2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t)) :=
    fun m ↦ by
      have htri1 : a (m + 1) ≤ d₁ t (p m t) + d₁ (ch (m + 1) t) (p m t) := by
        simpa [a, hd₁_symm _ (hpT m t) _ (hchT (m + 1) t ht)] using
          hd₁_tri t ht _ (hpT m t) _ (hchT (m + 1) t ht)
      have htri2 : b (m + 1) ≤ d₂ t (q m t) + d₂ (ch (m + 1) t) (q m t) := by
        simpa [b, hd₂_symm _ (hqT m t) _ (hchT (m + 1) t ht)] using
          hd₂_tri t ht _ (hqT m t) _ (hchT (m + 1) t ht)
      have hmin_psi := hch_min m t ht; dsimp only [addPsi] at hmin_psi
      have ha1 := mul_le_mul_of_nonneg_left htri1 (by positivity : 0 ≤ 24 * (2 : ℝ) ^ m)
      have hb1 := mul_le_mul_of_nonneg_left htri2 (by positivity : 0 ≤ 24 * (2 : ℝ) ^ ((m : ℝ) / 2))
      linarith
  have ha0 : a 0 ≤ 2 * M₁ := by
    have h1 : d₁ t t₁₀ ≤ M₁ := by simpa [hp0 t] using hp_sum t ht 1
    have h2 : d₁ t₀ t₁₀ ≤ M₁ := by simpa [hp0 t₀] using hp_sum t₀ ht₀ 1
    have h3 : d₁ t t₀ ≤ d₁ t t₁₀ + d₁ t₀ t₁₀ := by
      simpa [hd₁_symm t₁₀ ht₁₀ t₀ ht₀] using hd₁_tri t ht t₁₀ ht₁₀ t₀ ht₀
    dsimp only [a]; rw [hch0 t ht]; linarith
  have hb0 : b 0 ≤ 2 * M₂ := by
    have h1 : d₂ t t₂₀ ≤ M₂ := by simpa [hq0 t] using hq_sum t ht 1
    have h2 : d₂ t₀ t₂₀ ≤ M₂ := by simpa [hq0 t₀] using hq_sum t₀ ht₀ 1
    have h3 : d₂ t t₀ ≤ d₂ t t₂₀ + d₂ t₀ t₂₀ := by
      simpa [hd₂_symm t₂₀ ht₂₀ t₀ ht₀] using hd₂_tri t ht t₂₀ ht₂₀ t₀ ht₀
    dsimp only [b]; rw [hch0 t ht]; linarith
  have hM₂_nn : 0 ≤ M₂ := by linarith [hb_nn 0, hb0]
  calc ∑ n ∈ Finset.Ico k_star N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t)
      ≤ ∑ n ∈ Finset.range N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) := hIco_le
    _ ≤ (∑ n ∈ Finset.range N, w₁ n * (a (n + 1) + a n)) +
          ∑ n ∈ Finset.range N, w₂ n * (b (n + 1) + b n) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun n _ ↦ hstep n
    _ ≤ (8 * a 0 + ∑ m ∈ Finset.range N, 24 * (2 : ℝ) ^ m * a (m + 1)) +
          (3 * b 0 + ∑ m ∈ Finset.range N, 24 * (2 : ℝ) ^ ((m : ℝ) / 2) * b (m + 1)) :=
        add_le_add hsum₁ hsum₂
    _ = 8 * a 0 + 3 * b 0 + ∑ m ∈ Finset.range N,
          (24 * (2 : ℝ) ^ m * a (m + 1) + 24 * (2 : ℝ) ^ ((m : ℝ) / 2) * b (m + 1)) := by
        rw [Finset.sum_add_distrib]; ring
    _ ≤ 8 * (2 * M₁) + 3 * (2 * M₂) + ∑ m ∈ Finset.range N,
          (48 * ((2 : ℝ) ^ m * d₁ t (p m t)) + 48 * ((2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t))) :=
        add_le_add (add_le_add (by linarith) (by linarith)) (Finset.sum_le_sum fun m _ ↦ hcell m)
    _ = 16 * M₁ + 6 * M₂ + 48 * (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t)) +
          48 * (∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 16 * M₁ + 6 * M₂ + 48 * M₁ + 48 * M₂ := by gcongr; exacts [hp_sum t ht N, hq_sum t ht N]
    _ ≤ 64 * (M₁ + M₂) := by linarith

private lemma nat_add_two_le_two_pow_succ (j : ℕ) : j + 2 ≤ 2 ^ (j + 1) := by
  induction j with | zero => decide | succ j ih => rw [pow_succ, mul_two]; omega

private lemma addChaining_tail_union_sum {k₀ N : ℕ} {u : ℝ} (hu : 1 ≤ u)
    (hu_lt : u < (2 : ℝ) ^ (k₀ + 1)) :
    ∑ n ∈ Finset.Ico k₀ N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
        Real.exp (-((2 : ℝ) ^ (n + 3))) ≤ 2 * Real.exp (-u) := by
  rcases le_or_gt N k₀ with hNk | hkN
  · rw [Finset.Ico_eq_empty (not_lt.mpr hNk), Finset.sum_empty]; positivity
  rw [Finset.sum_Ico_eq_sum_range]; have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hterm : ∀ j : ℕ,
      (2 : ℝ) * (2 : ℝ) ^ (2 ^ (k₀ + j + 2)) * Real.exp (-((2 : ℝ) ^ (k₀ + j + 3))) ≤
        2 * Real.exp (-u) * (Real.exp (-1)) ^ (j + 1) := fun j ↦ by
    set m : ℕ := k₀ + j + 2
    have hpow_exp : (2 : ℝ) ^ (2 ^ m) = Real.exp ((2 ^ m : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ m)), Real.log_pow]
      push_cast; rfl
    have hexp_mul : (2 : ℝ) ^ (2 ^ m) * Real.exp (-((2 : ℝ) ^ (m + 1))) =
        Real.exp (-((2 - Real.log 2) * (2 : ℝ) ^ m)) := by
      rw [hpow_exp, ← Real.exp_add, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ']]
      congr 1; ring
    have hexp1 : Real.exp (-((2 - Real.log 2) * (2 : ℝ) ^ m)) ≤ Real.exp (-((2 : ℝ) ^ m)) :=
      Real.exp_le_exp.mpr <| by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    have hj_pow : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) - 1 := by
      have h : ((j + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast nat_add_two_le_two_pow_succ j
      push_cast at h ⊢; linarith
    have hm_lower : u + ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hm_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ (k₀ + 1) * (2 : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      have hj_u : ((j + 1 : ℕ) : ℝ) ≤ u * ((2 : ℝ) ^ (j + 1) - 1) :=
        hj_pow.trans <| (one_mul _).symm.trans_le <| mul_le_mul_of_nonneg_right hu
          (by linarith [hj_pow, show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity])
      calc u + ((j + 1 : ℕ) : ℝ) ≤ u + u * ((2 : ℝ) ^ (j + 1) - 1) := add_le_add le_rfl hj_u
        _ = u * (2 : ℝ) ^ (j + 1) := by ring
        _ ≤ (2 : ℝ) ^ (k₀ + 1) * (2 : ℝ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_right hu_lt.le (by positivity)
        _ = (2 : ℝ) ^ m := hm_eq.symm
    have hexp2 : Real.exp (-((2 : ℝ) ^ m)) ≤ Real.exp (-u) * (Real.exp (-1)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      linarith
    rw [mul_assoc, show k₀ + j + 3 = m + 1 by omega, hexp_mul]
    exact (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) zero_le_two).trans_eq (by ring)
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hge0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  calc ∑ j ∈ Finset.range (N - k₀), (2 : ℝ) * (2 : ℝ) ^ (2 ^ (k₀ + j + 2)) *
          Real.exp (-((2 : ℝ) ^ (k₀ + j + 3)))
      ≤ ∑ j ∈ Finset.range (N - k₀), 2 * Real.exp (-u) * (Real.exp (-1)) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 2 * Real.exp (-u) * Real.exp (-1) * ∑ j ∈ Finset.range (N - k₀), (Real.exp (-1)) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    _ ≤ 2 * Real.exp (-u) * Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
        gcongr
        exact ((summable_geometric_of_lt_one hge0 hlt1).sum_le_tsum (Finset.range (N - k₀))
          fun _ _ ↦ pow_nonneg hge0 _).trans_eq (tsum_geometric_of_lt_one hge0 hlt1)
    _ ≤ 2 * Real.exp (-u) := by
        have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hfrac : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith), Real.exp_neg]
          have hle : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he2.le
          linarith
        nlinarith [Real.exp_pos (-u)]

private lemma bernstein_chaining_additive_core_base {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Finset α} (hT : T.Nonempty) {t₀ : α} (ht₀ : t₀ ∈ T)
    {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {S₁ S₂ : ℕ → Finset α}
    (hS₁ : IsAdmissibleSeq (T : Set α) S₁) (hS₂ : IsAdmissibleSeq (T : Set α) S₂)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hsum₁ : ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
        (⨅ s ∈ S₁ n, ENNReal.ofReal (d₁ t s)) ≤ ENNReal.ofReal M₁)
    (hsum₂ : ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ s ∈ S₂ n, ENNReal.ofReal (d₂ t s)) ≤ ENNReal.ofReal M₂)
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 64 * (M₁ + M₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} ≤ 4 * Real.exp (-u) := by
  classical
  have hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y :=
    fun x hx y hy ↦ pseudometric_nonneg_of_finset hd₁_diag hd₁_symm hd₁_tri hx hy
  have hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y :=
    fun x hx y hy ↦ pseudometric_nonneg_of_finset hd₂_diag hd₂_symm hd₂_tri hx hy
  obtain ⟨t₁₀, ht₁₀_eq⟩ := Finset.card_eq_one.mp hS₁.card_zero
  obtain ⟨t₂₀, ht₂₀_eq⟩ := Finset.card_eq_one.mp hS₂.card_zero
  have hex_p := fun (k : ℕ) (t : α) ↦ (S₁ k).exists_min_image (fun s ↦ d₁ t s) (hS₁.nonempty k)
  have hex_q := fun (k : ℕ) (t : α) ↦ (S₂ k).exists_min_image (fun s ↦ d₂ t s) (hS₂.nonempty k)
  let p : ℕ → α → α := fun k t ↦ (hex_p k t).choose
  let q : ℕ → α → α := fun k t ↦ (hex_q k t).choose
  have hp_mem : ∀ k t, p k t ∈ S₁ k := fun k t ↦ (hex_p k t).choose_spec.1
  have hq_mem : ∀ k t, q k t ∈ S₂ k := fun k t ↦ (hex_q k t).choose_spec.1
  have hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁ := by
    intro t ht N
    simpa only [div_one, Real.rpow_natCast] using nearest_partial_sum_le hS₁ hM₁
      (fun m ↦ hd₁_nn t ht _ (hS₁.subset m (hp_mem m t)))
      (fun m ↦ (hex_p m t).choose_spec.2) (hsum₁ t ht) N
  have hq_sum : ∀ t ∈ T, ∀ N,
      ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂ := fun t ht N ↦
    nearest_partial_sum_le hS₂ hM₂ (fun m ↦ hd₂_nn t ht _ (hS₂.subset m (hq_mem m t)))
      (fun m ↦ (hex_q m t).choose_spec.2) (hsum₂ t ht) N
  let cell : ℕ → α → α → Finset α := fun k a b ↦ T.filter (fun x ↦ p k x = a ∧ q k x = b)
  let rep : ℕ → α → α → α := fun k a b ↦ if hne : (cell k a b).Nonempty then
    ((cell k a b).exists_min_image (addPsi d₁ d₂ k a b) hne).choose else t₀
  let ch : ℕ → α → α := fun k t ↦ match k with | 0 => t₀ | m + 1 => rep m (p m t) (q m t)
  have hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T := fun k t ht ↦ by
    cases k with | zero => exact ht₀ | succ m =>
      have hne : (cell m (p m t) (q m t)).Nonempty := ⟨t, by simp [cell, ht]⟩
      simp only [ch, rep, hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp
        (((cell m (p m t) (q m t)).exists_min_image _ hne).choose_spec.1)).1
  have hch_min : ∀ m, ∀ t ∈ T,
      addPsi d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤ addPsi d₁ d₂ m (p m t) (q m t) t :=
    fun m t ht ↦ by
      have htcell : t ∈ cell m (p m t) (q m t) := by simp [cell, ht]
      have hne : (cell m (p m t) (q m t)).Nonempty := ⟨t, htcell⟩
      simp only [ch, rep, hne, ↓reduceDIte]
      exact ((cell m (p m t) (q m t)).exists_min_image _ hne).choose_spec.2 t htcell
  obtain ⟨N, hchN_zero⟩ := addChaining_terminal_zero hd₁_nn hd₁_symm hd₁_tri hd₂_nn hd₂_symm
    hd₂_tri (fun k t ↦ hS₁.subset k (hp_mem k t)) (fun k t ↦ hS₂.subset k (hq_mem k t))
    hchT hM₁ hM₂ hp_sum hq_sum hch_min
  obtain ⟨hhead_card, hpairs_card⟩ := addChaining_cards_le (T := T) hS₁.card_le hS₂.card_le ch
    hp_mem hq_mem (fun _ _ ↦ rfl) (fun m ↦ ⟨fun ab ↦ rep m ab.1 ab.2, fun _ _ ↦ rfl⟩)
  let k₀ : ℕ := Nat.log 2 (Nat.floor u); let k_star : ℕ := min k₀ N
  have hsum_thresh : ∀ t ∈ T,
      ∑ n ∈ Finset.Ico k_star N, addTailThresh d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
        64 * (M₁ + M₂) := fun t ht ↦
    addChaining_tail_thresh_sum_le hd₁_nn hd₁_symm hd₁_tri hd₂_nn hd₂_symm hd₂_tri
      (fun k t ↦ hS₁.subset k (hp_mem k t)) (fun k t ↦ hS₂.subset k (hq_mem k t)) hchT
      (t₁₀ := t₁₀) (t₂₀ := t₂₀) ht₀ (hS₁.subset 0 (by simp [ht₁₀_eq]))
      (hS₂.subset 0 (by simp [ht₂₀_eq])) (fun _ _ ↦ rfl)
      (fun x ↦ by simpa [ht₁₀_eq] using hp_mem 0 x)
      (fun x ↦ by simpa [ht₂₀_eq] using hq_mem 0 x) hp_sum hq_sum hch_min k_star N ht
  let headPts : Finset α := T.image (ch k_star)
  let headThresh : α → ℝ := fun z ↦ 2 * u * d₁ z t₀ + Real.sqrt (2 * u) * d₂ z t₀
  let pairs : ℕ → Finset (α × α) := fun n ↦ T.image (fun t ↦ (ch (n + 1) t, ch n t))
  let badEnd : Set Ω := ⋃ t ∈ T, {ω | X t ω ≠ X (ch N t) ω}
  let badHead : Set Ω := ⋃ z ∈ headPts, {ω | headThresh z < |X z ω - X t₀ ω|}
  let badTail : Set Ω := ⋃ n ∈ Finset.Ico k_star N, ⋃ xy ∈ pairs n,
    {ω | addTailThresh d₁ d₂ n xy.1 xy.2 < |X xy.1 ω - X xy.2 ω|}
  have hbad_sub :
      {ω | 64 * (M₁ + M₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} ⊆ badEnd ∪ (badHead ∪ badTail) := by
    intro ω hω; by_contra hnot
    have hsup_le : T.sup' hT (fun t ↦ |X t ω - X t₀ ω|) ≤
        64 * (M₁ + M₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) := Finset.sup'_le hT _ fun t ht ↦ by
      have heqN : X t ω = X (ch N t) ω := by
        by_contra hne; exact hnot (Or.inl (Set.mem_biUnion ht hne))
      have htel_tail : X (ch N t) ω - X (ch k_star t) ω =
          ∑ n ∈ Finset.Ico k_star N, (X (ch (n + 1) t) ω - X (ch n t) ω) := by
        have h1 := Finset.sum_range_add_sum_Ico (fun n ↦ X (ch (n + 1) t) ω - X (ch n t) ω)
          (min_le_right k₀ N)
        rw [Finset.sum_range_sub (fun k ↦ X (ch k t) ω) k_star,
          Finset.sum_range_sub (fun k ↦ X (ch k t) ω) N] at h1; linarith
      have hsplit : X t ω - X t₀ ω = (X (ch k_star t) ω - X t₀ ω) +
          ∑ n ∈ Finset.Ico k_star N, (X (ch (n + 1) t) ω - X (ch n t) ω) := by
        rw [heqN, ← htel_tail]; ring
      have hhead_le : |X (ch k_star t) ω - X t₀ ω| ≤ 2 * (u * Δ₁ + Real.sqrt u * Δ₂) := by
        have hle1 : |X (ch k_star t) ω - X t₀ ω| ≤ headThresh (ch k_star t) := le_of_not_gt fun h ↦
          hnot (Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_image_of_mem (ch k_star) ht) h)))
        have hsqrt2u : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
          rw [Real.sqrt_mul zero_le_two]
          have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
          nlinarith [Real.sqrt_nonneg u]
        have h1 : 2 * u * d₁ (ch k_star t) t₀ ≤ 2 * u * Δ₁ :=
          mul_le_mul_of_nonneg_left (hΔ₁ (ch k_star t) (hchT k_star t ht)) (by positivity)
        have h2 : Real.sqrt (2 * u) * d₂ (ch k_star t) t₀ ≤ 2 * Real.sqrt u * Δ₂ :=
          mul_le_mul hsqrt2u (hΔ₂ (ch k_star t) (hchT k_star t ht))
            (hd₂_nn (ch k_star t) (hchT k_star t ht) t₀ ht₀) (by positivity)
        dsimp only [headThresh] at hle1; linarith
      have htail_le :
          |∑ n ∈ Finset.Ico k_star N, (X (ch (n + 1) t) ω - X (ch n t) ω)| ≤ 64 * (M₁ + M₂) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun n hn ↦ le_of_not_gt fun hlt ↦ hnot (Or.inr (Or.inr
            (Set.mem_biUnion hn (Set.mem_biUnion (Finset.mem_image_of_mem _ ht) hlt))))).trans
            (hsum_thresh t ht)
      calc |X t ω - X t₀ ω|
          = |(X (ch k_star t) ω - X t₀ ω) +
              ∑ n ∈ Finset.Ico k_star N, (X (ch (n + 1) t) ω - X (ch n t) ω)| := by rw [hsplit]
        _ ≤ |X (ch k_star t) ω - X t₀ ω| +
              |∑ n ∈ Finset.Ico k_star N, (X (ch (n + 1) t) ω - X (ch n t) ω)| := abs_add_le _ _
        _ ≤ 64 * (M₁ + M₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) := by linarith
    exact not_lt_of_ge hsup_le hω
  have hbadEnd_zero : μ.real badEnd = 0 := by
    have hnull : μ badEnd = 0 := (measure_biUnion_null_iff T.countable_toSet).mpr fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hchN_zero t ht
      exact ae_iff.mp (hX.ae_eq_of_dist_eq_zero ht (hchT N t ht) h1 h2)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hbern_step : ∀ {x y : α} {r τ : ℝ}, x ∈ T → y ∈ T → 0 < r →
      τ = r * d₁ x y + Real.sqrt r * d₂ x y →
      μ.real {ω | τ < |X x ω - X y ω|} ≤ 2 * Real.exp (-r) := by
    intro x y r τ hxT hyT hr_pos hτ
    have hd1_nn' := hd₁_nn x hxT y hyT; have hd2_nn' := hd₂_nn x hxT y hyT
    by_cases hτ0 : τ = 0
    · have h1z : d₁ x y = 0 := by
        rw [hτ] at hτ0; nlinarith [mul_nonneg (Real.sqrt_nonneg r) hd2_nn']
      have h2z : d₂ x y = 0 := by rw [hτ] at hτ0; nlinarith [Real.sqrt_pos.mpr hr_pos]
      have hnull : μ {ω | τ < |X x ω - X y ω|} = 0 := by
        refine measure_mono_null (t := {ω | X x ω ≠ X y ω}) (fun ω hω ↦ ?_)
          (ae_iff.mp (hX.ae_eq_of_dist_eq_zero hxT hyT h1z h2z))
        have hω' : τ < |X x ω - X y ω| := hω; rw [hτ0] at hω'; exact sub_ne_zero.mp (abs_pos.mp hω')
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
    · have hτ_pos : 0 < τ := lt_of_le_of_ne (by rw [hτ]; positivity) (Ne.symm hτ0)
      have hsub_ev : {ω | τ < |X x ω - X y ω|} ⊆ {ω | τ ≤ |X x ω - X y ω|} :=
        fun _ (hω : _ < _) ↦ hω.le
      refine (measureReal_mono hsub_ev).trans
        ((hasBernsteinIncrements_def.mp hX) x hxT y hyT τ hτ_pos r hr_pos.le ?_ ?_)
      · rw [hτ]; linarith [mul_nonneg (Real.sqrt_nonneg r) hd2_nn']
      · have hsq : r * d₂ x y ^ 2 = (Real.sqrt r * d₂ x y) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr_pos.le]
        rw [hsq, hτ]
        exact pow_le_pow_left₀ (by positivity) (by linarith [mul_nonneg hr_pos.le hd1_nn']) 2
  have hbadHead_le : μ.real badHead ≤ 2 * Real.exp (-u) := by
    have hfloor_pos : 1 ≤ Nat.floor u := Nat.le_floor (by simpa using hu)
    have hpow_le_u : (2 ^ k₀ : ℝ) ≤ u :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
        (2 ^ k₀ : ℝ) ≤ (Nat.floor u : ℝ)).trans (Nat.floor_le (by linarith))
    have hcard_exp : (headPts.card : ℝ) ≤ Real.exp (u * Real.log 2) := by
      have hcard_real : (headPts.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ k₀) := by
        exact_mod_cast (hhead_card k_star).trans (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (min_le_left k₀ N)))
      have hexp_eq : (2 : ℝ) ^ (2 ^ k₀) = Real.exp ((2 ^ k₀ : ℝ) * Real.log 2) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k₀)), Real.log_pow]
        push_cast; rfl
      rw [hexp_eq] at hcard_real
      exact hcard_real.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hpow_le_u (Real.log_nonneg one_le_two)))
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc μ.real badHead
        ≤ ∑ z ∈ headPts, μ.real {ω | headThresh z < |X z ω - X t₀ ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ headPts, (2 * Real.exp (-(2 * u))) := Finset.sum_le_sum fun z hz ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          exact hbern_step (hchT k_star t ht) ht₀ (by positivity) rfl
      _ = (headPts.card : ℝ) * (2 * Real.exp (-(2 * u))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (u * Real.log 2) * (2 * Real.exp (-(2 * u))) :=
          mul_le_mul_of_nonneg_right hcard_exp (by positivity)
      _ = 2 * Real.exp (u * Real.log 2 - 2 * u) := by
          rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]; congr 1; ring_nf
      _ ≤ 2 * Real.exp (-u) := by gcongr; nlinarith
  have hbadTail_le : μ.real badTail ≤ 2 * Real.exp (-u) := by
    have hu_lt : u < (2 : ℝ) ^ (k₀ + 1) := (Nat.lt_floor_add_one u).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor u))
    have hIco_sub : ∀ n ∈ Finset.Ico k_star N, k₀ ≤ n := fun n hn ↦ by
      have hk_lt : k_star < N := lt_of_le_of_lt (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
      have hk_eq : k_star = k₀ := min_eq_left (by
        by_contra hlt; push Not at hlt; simp [k_star, hlt.le] at hk_lt)
      linarith [(Finset.mem_Ico.mp hn).1, hk_eq]
    calc μ.real badTail
        ≤ ∑ n ∈ Finset.Ico k_star N, μ.real (⋃ xy ∈ pairs n,
            {ω | addTailThresh d₁ d₂ n xy.1 xy.2 < |X xy.1 ω - X xy.2 ω|}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ n ∈ Finset.Ico k_star N, ∑ xy ∈ pairs n,
            μ.real {ω | addTailThresh d₁ d₂ n xy.1 xy.2 < |X xy.1 ω - X xy.2 ω|} :=
          Finset.sum_le_sum fun n _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ n ∈ Finset.Ico k_star N, ∑ _xy ∈ pairs n, (2 * Real.exp (-((2 : ℝ) ^ (n + 3)))) :=
          Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun xy hxy ↦ by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxy
            exact hbern_step (hchT (n + 1) t ht) (hchT n t ht) (by positivity) rfl
      _ = ∑ n ∈ Finset.Ico k_star N,
            ((pairs n).card : ℝ) * (2 * Real.exp (-((2 : ℝ) ^ (n + 3)))) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico k_star N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
            Real.exp (-((2 : ℝ) ^ (n + 3))) := Finset.sum_le_sum fun n _ ↦ by
          have hc : ((pairs n).card : ℝ) ≤ (2 : ℝ) ^ (2 ^ (n + 2)) := by
            exact_mod_cast hpairs_card n
          nlinarith [Real.exp_pos (-((2 : ℝ) ^ (n + 3)))]
      _ ≤ ∑ n ∈ Finset.Ico k₀ N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
            Real.exp (-((2 : ℝ) ^ (n + 3))) := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_Ico.mpr ⟨hIco_sub n hn, (Finset.mem_Ico.mp hn).2⟩)
          (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * Real.exp (-u) := addChaining_tail_union_sum hu hu_lt
  calc μ.real {ω | 64 * (M₁ + M₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)}
      ≤ μ.real (badEnd ∪ (badHead ∪ badTail)) := measureReal_mono hbad_sub
    _ ≤ μ.real badEnd + μ.real (badHead ∪ badTail) := measureReal_union_le _ _
    _ ≤ 0 + (μ.real badHead + μ.real badTail) := by
        rw [hbadEnd_zero]; gcongr; exact measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-u) := by linarith

end ChainingHelpers

section FiniteAdditiveChaining

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Finset α} {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}

section FiniteHypotheses

variable (hT : T.Nonempty)
  (hd₁_diag : ∀ x ∈ T, d₁ x x = 0) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
  (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
  (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
  (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
  (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)

include hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX

/-- **Talagrand's additive two-distance Bernstein generic chaining tail inequality (base-point
form, strict, all `u > 0`)**:
`μ.real {ω | 64 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω - X t₀ ω|}`
`≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_additive_tail_base_lt {t₀ : α} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} ≤ 4 * Real.exp (-u) := by
  set γ₁ := gammaFunctional 1 (T : Set α) d₁; set γ₂ := gammaFunctional 2 (T : Set α) d₂
  set B : ℝ := 64 * (γ₁ + γ₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂)
  set Z : Ω → ℝ := fun ω ↦ T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)
  by_cases hu1 : u < 1
  · have hprob : μ.real {ω | B < Z ω} ≤ 1 := measureReal_le_one
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp (-1) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he3
    linarith
  · push Not at hu1
    have hfin₁ := ennrealGamma_finset_ne_top 1 T hd₁_diag
    have hfin₂ := ennrealGamma_finset_ne_top 2 T hd₂_diag
    have hcov : {ω | B < Z ω} = ⋃ k : ℕ, {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω} := by
      ext ω; simp only [mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ by
        linarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity]⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω - B := by simpa [one_div, Nat.cast_add] using hk
      exact ⟨k, by linarith⟩
    have hstep : ∀ k : ℕ, μ.real {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω} ≤ 4 * Real.exp (-u) :=
      fun k ↦ by
        set δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹; set ε : ℝ := δ / 128
        have hε_pos : 0 < ε := by positivity
        obtain ⟨S₁, hS₁, hsum₁⟩ :=
          exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₁ hε_pos
        obtain ⟨S₂, hS₂, hsum₂⟩ :=
          exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₂ hε_pos
        have hcore := bernstein_chaining_additive_core_base hT ht₀ hd₁_diag hd₁_symm hd₁_tri
          hd₂_diag hd₂_symm hd₂_tri hX hΔ₁ hΔ₂ hS₁ hS₂
          (add_nonneg (gammaFunctional_nonneg 1 _ _) hε_pos.le)
          (add_nonneg (gammaFunctional_nonneg 2 _ _) hε_pos.le) hsum₁ hsum₂ hu1
        have hle_thresh :
            64 * ((γ₁ + ε) + (γ₂ + ε)) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) = B + δ := by
          dsimp only [B, ε]; ring
        rwa [hle_thresh] at hcore
    have hmono : Monotone (fun k : ℕ ↦ {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω}) :=
      fun i j hij ω (hω : _ < _) ↦ by
        change B + ((j + 1 : ℕ) : ℝ)⁻¹ < Z ω
        have hinv : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ((i + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        linarith
    have hle_enn : μ {ω | B < Z ω} ≤ ENNReal.ofReal (4 * Real.exp (-u)) := by
      rw [hcov]
      refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ) hmono)
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hstep k)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Squared-parameter additive base-point tail inequality (all `u > 0`)**:
`μ.real {ω | 64 * (γ₁ + γ₂) + 2 * (u^2 * Δ₁ + u * Δ₂) < sup_{t ∈ T} |X t ω - X t₀ ω|}`
`≤ 4 * exp (-u^2)`. -/
theorem bernstein_chaining_additive_tail_base_sq_lt {t₀ : α} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          2 * (u ^ 2 * Δ₁ + u * Δ₂) <
        T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} ≤ 4 * Real.exp (-(u ^ 2)) := by
  simpa only [Real.sqrt_sq hu.le] using bernstein_chaining_additive_tail_base_lt hT
    hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX ht₀ hΔ₁ hΔ₂ (sq_pos_of_pos hu)

/-- **Talagrand's additive two-distance Bernstein generic chaining tail inequality (symmetric
pairwise form, strict, all `u > 0`)**:
`μ.real {ω | 128 * (γ₁ + γ₂) + 4 * (u * Δ₁ + √u * Δ₂) < sup_{s, t ∈ T} |X s ω - X t ω|}`
`≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_additive_tail_lt
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ Δ₁)
    (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤ 4 * Real.exp (-u) := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hsub :
      {ω | 128 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
            4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          T.sup' ⟨t₀, ht₀⟩ (fun s ↦ T.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X s ω - X t ω|))} ⊆
        {ω | 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
            2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          T.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X t ω - X t₀ ω|)} := fun ω (hω : _ < _) ↦ by
    have hle : T.sup' ⟨t₀, ht₀⟩ (fun s ↦ T.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X s ω - X t ω|)) ≤
        2 * T.sup' ⟨t₀, ht₀⟩ (fun r ↦ |X r ω - X t₀ ω|) :=
      Finset.sup'_le ⟨t₀, ht₀⟩ _ fun s hs ↦ Finset.sup'_le ⟨t₀, ht₀⟩ _ fun t ht ↦ by
        have htri : |X s ω - X t ω| ≤ |X s ω - X t₀ ω| + |X t ω - X t₀ ω| := by
          simpa [abs_sub_comm (X t₀ ω)] using abs_sub_le (X s ω) (X t₀ ω) (X t ω)
        linarith [Finset.le_sup' (f := fun r ↦ |X r ω - X t₀ ω|) hs,
          Finset.le_sup' (f := fun r ↦ |X r ω - X t₀ ω|) ht]
    change _ < _; linarith
  exact (measureReal_mono hsub).trans
    (bernstein_chaining_additive_tail_base_lt ⟨t₀, ht₀⟩ hd₁_diag hd₁_symm hd₁_tri
      hd₂_diag hd₂_symm hd₂_tri hX ht₀ (fun t ht ↦ hΔ₁ t ht t₀ ht₀)
      (fun t ht ↦ hΔ₂ t ht t₀ ht₀) hu)

/-- **Squared-parameter additive symmetric pairwise tail inequality (all `u > 0`)**:
`μ.real {ω | 128 * (γ₁ + γ₂) + 4 * (u^2 * Δ₁ + u * Δ₂) < sup_{s, t ∈ T} |X s ω - X t ω|}`
`≤ 4 * exp (-u^2)`. -/
theorem bernstein_chaining_additive_tail_sq_lt
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ Δ₁)
    (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          4 * (u ^ 2 * Δ₁ + u * Δ₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤ 4 * Real.exp (-(u ^ 2)) := by
  simpa only [Real.sqrt_sq hu.le] using bernstein_chaining_additive_tail_lt hT
    hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX hΔ₁ hΔ₂ (sq_pos_of_pos hu)

/-- **Non-centered finite-set supremum tail bound via base-point splitting**: if `t₀ ∈ T` satisfies
`μ.real {ω | r₀ < |X t₀ ω|} ≤ p₀`, then
`μ.real {ω | r₀ + 64 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω|}`
`≤ p₀ + 4 * exp (-u)`. -/
theorem bernstein_chaining_additive_sup_tail_lt_of_base_tail {t₀ : α} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {r₀ p₀ : ℝ} (hbase : μ.real {ω | r₀ < |X t₀ ω|} ≤ p₀) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | r₀ + 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        T.sup' hT (fun t ↦ |X t ω|)} ≤ p₀ + 4 * Real.exp (-u) := by
  set B : ℝ := 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
    2 * (u * Δ₁ + Real.sqrt u * Δ₂)
  rw [← show r₀ + B = r₀ + 64 * (gammaFunctional 1 (T : Set α) d₁ +
      gammaFunctional 2 (T : Set α) d₂) + 2 * (u * Δ₁ + Real.sqrt u * Δ₂) by dsimp only [B]; ring]
  have hsub : {ω | r₀ + B < T.sup' hT (fun t ↦ |X t ω|)} ⊆
      {ω | r₀ < |X t₀ ω|} ∪ {ω | B < T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} := fun ω hω ↦ by
    by_contra hnot
    have h1 : |X t₀ ω| ≤ r₀ := le_of_not_gt fun h ↦ hnot (Or.inl h)
    have h2 : T.sup' hT (fun t ↦ |X t ω - X t₀ ω|) ≤ B := le_of_not_gt fun h ↦ hnot (Or.inr h)
    have h3 : T.sup' hT (fun t ↦ |X t ω|) ≤ r₀ + B := Finset.sup'_le hT _ fun t ht ↦ by
      have htri : |X t ω| ≤ |X t ω - X t₀ ω| + |X t₀ ω| := by
        simpa using abs_add_le (X t ω - X t₀ ω) (X t₀ ω)
      linarith [Finset.le_sup' (f := fun s ↦ |X s ω - X t₀ ω|) ht]
    exact not_lt_of_ge h3 hω
  have hsplit : μ.real {ω | r₀ + B < T.sup' hT (fun t ↦ |X t ω|)} ≤
      μ.real {ω | r₀ < |X t₀ ω|} + μ.real {ω | B < T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [bernstein_chaining_additive_tail_base_lt hT hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX ht₀ hΔ₁ hΔ₂ hu]

/-- **Zero-anchored finite-set supremum tail bound**: if `t₀ ∈ T` satisfies `X t₀ =ᵐ[μ] 0`, then
`μ.real {ω | 64 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_additive_sup_tail_lt_of_base_ae_zero {t₀ : α} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    (hX₀ : X t₀ =ᵐ[μ] 0) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 64 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        T.sup' hT (fun t ↦ |X t ω|)} ≤ 4 * Real.exp (-u) := by
  have hbase : μ.real {ω | (0 : ℝ) < |X t₀ ω|} ≤ 0 := by
    have hnull : μ {ω | (0 : ℝ) < |X t₀ ω|} = 0 :=
      measure_mono_null (t := {ω | X t₀ ω ≠ 0}) (fun _ hω ↦ abs_pos.mp hω) (ae_iff.mp hX₀)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  simpa only [zero_add] using bernstein_chaining_additive_sup_tail_lt_of_base_tail
    hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX ht₀ hΔ₁ hΔ₂ hbase hu

end FiniteHypotheses

end FiniteAdditiveChaining

section FiniteSubgaussianAndWitnesses

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma gammaFunctional_one_zero_finset {T : Set α} :
    gammaFunctional 1 T (fun _ _ ↦ 0) = 0 := by
  simpa using gammaFunctional_const_mul (p := 1) (T := T) (d := fun _ _ ↦ (0 : ℝ)) (c := 0) le_rfl

/-- **Sub-Gaussian additive generic chaining tail inequality (finite `T`, base-point form)**:
`μ.real {ω | 64 * γ_2(T, d₂) + 2 * √u * Δ₂ < sup_{t ∈ T} |X t ω - X t₀ ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_subgaussian_additive_tail_base_lt
    {T : Finset α} (hT : T.Nonempty) {t₀ : α} (ht₀ : t₀ ∈ T)
    {d₂ : α → α → ℝ} {X : α → Ω → ℝ} (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hsg : ∀ s ∈ T, ∀ t ∈ T,
      HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) ⟨d₂ s t ^ 2 / 2, by positivity⟩ μ)
    {Δ₂ : ℝ} (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 64 * gammaFunctional 2 (T : Set α) d₂ + 2 * Real.sqrt u * Δ₂ <
        T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)} ≤ 4 * Real.exp (-u) := by
  simpa [gammaFunctional_one_zero_finset, mul_assoc] using
    bernstein_chaining_additive_tail_base_lt hT
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri (hasBernsteinIncrements_of_hasSubgaussianMGF
        (fun x hx y hy ↦ pseudometric_nonneg_of_finset hd₂_diag hd₂_symm hd₂_tri hx hy) hsg)
      ht₀ (Δ₁ := 0) (fun _ _ ↦ le_rfl) hΔ₂ hu

/-- **Sub-Gaussian additive generic chaining tail inequality (finite `T`, symmetric pairwise)**:
`μ.real {ω | 128 * γ_2(T, d₂) + 4 * √u * Δ₂ < sup_{s, t ∈ T} |X s ω - X t ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_subgaussian_additive_tail_lt
    {T : Finset α} (hT : T.Nonempty) {d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hsg : ∀ s ∈ T, ∀ t ∈ T,
      HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) ⟨d₂ s t ^ 2 / 2, by positivity⟩ μ)
    {Δ₂ : ℝ} (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * gammaFunctional 2 (T : Set α) d₂ + 4 * Real.sqrt u * Δ₂ <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤ 4 * Real.exp (-u) := by
  simpa [gammaFunctional_one_zero_finset, mul_assoc] using
    bernstein_chaining_additive_tail_lt hT
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri (hasBernsteinIncrements_of_hasSubgaussianMGF
        (fun x hx y hy ↦ pseudometric_nonneg_of_finset hd₂_diag hd₂_symm hd₂_tri hx hy) hsg)
      (Δ₁ := 0) (fun _ _ _ _ ↦ le_rfl) hΔ₂ hu

private lemma hasBernsteinIncrements_coord0_stdGaussian (T : Set (Fin 2 → ℝ)) :
    HasBernsteinIncrements (gaussianReal 0 1) T
      (fun x y ↦ |x 1 - y 1|) (fun x y ↦ Real.sqrt 2 * |x 0 - y 0|)
      (fun t ω ↦ ω * t 0) := by
  have hsg : HasBernsteinIncrements (gaussianReal 0 1) T
      (fun _ _ ↦ 0) (fun x y ↦ Real.sqrt 2 * |x 0 - y 0|) (fun t ω ↦ ω * t 0) := by
    refine hasBernsteinIncrements_of_hasSubgaussianMGF (fun _ _ _ _ ↦ by positivity) ?_
    intro s _ t _
    have hsub : (fun ω : ℝ ↦ ω * s 0 - ω * t 0) = fun ω ↦ (s 0 - t 0) * ω := by ext ω; ring
    have hid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
      ⟨fun u ↦ integrable_exp_mul_gaussianReal u, fun u ↦ by rw [mgf_id_gaussianReal]; simp⟩
    have hnn : (⟨(Real.sqrt 2 * |s 0 - t 0|) ^ 2 / 2, by positivity⟩ : ℝ≥0) =
        ⟨(s 0 - t 0) ^ 2, sq_nonneg _⟩ * 1 := by
      apply NNReal.eq; change (Real.sqrt 2 * |s 0 - t 0|) ^ 2 / 2 = (s 0 - t 0) ^ 2 * 1
      simp only [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
    rw [hsub, hnn]; exact hid.const_mul (s 0 - t 0)
  rw [hasBernsteinIncrements_def] at hsg ⊢
  intro s hs t ht u hu r hr _ hr2; exact hsg s hs t ht u hu r hr (by simp [hu.le]) hr2

private lemma fin2_d1_d2_tri (x y z : Fin 2 → ℝ) :
    |x 1 - z 1| ≤ |x 1 - y 1| + |y 1 - z 1| ∧
      Real.sqrt 2 * |x 0 - z 0| ≤ Real.sqrt 2 * |x 0 - y 0| + Real.sqrt 2 * |y 0 - z 0| :=
  ⟨abs_sub_le (x 1) (y 1) (z 1), by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le (x 0) (y 0) (z 0))
      (Real.sqrt_nonneg 2)⟩

/-- Positive non-vacuity witness on a finite subset of `Fin 2 → ℝ` with all four geometric
quantities strictly positive (`0 < γ₁, γ₂, Δ₁, Δ₂`) and the additive tail inequality satisfied
for all `u > 0`. -/
theorem exists_additive_bernstein_chaining_finset_witness :
    ∃ (T : Finset (Fin 2 → ℝ)) (hT : T.Nonempty) (d₁ d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (X : (Fin 2 → ℝ) → ℝ → ℝ) (Δ₁ Δ₂ : ℝ),
      HasBernsteinIncrements (gaussianReal 0 1) (T : Set (Fin 2 → ℝ)) d₁ d₂ X ∧
      0 < gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ ∧
      0 < gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂ ∧ 0 < Δ₁ ∧ 0 < Δ₂ ∧
      (∀ u > 0, (gaussianReal 0 1).real
        {ω | 128 * (gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ +
              gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂) +
            4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤ 4 * Real.exp (-u)) := by
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let T : Finset (Fin 2 → ℝ) := {0, e₀, e₁}; have hT : T.Nonempty := Finset.insert_nonempty _ _
  let d₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ |x 1 - y 1|
  let d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ Real.sqrt 2 * |x 0 - y 0|
  let X : (Fin 2 → ℝ) → ℝ → ℝ := fun t ω ↦ ω * t 0
  have hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x := fun _ _ _ _ ↦ abs_sub_comm _ _
  have hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x := fun _ _ _ _ ↦ by simp only [d₂, abs_sub_comm]
  have hbern := hasBernsteinIncrements_coord0_stdGaussian (T : Set (Fin 2 → ℝ))
  have hγ₁ : 0 < gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ := by
    have hdiam := dist_le_two_mul_gammaFunctional (p := 1) (T := (T : Set (Fin 2 → ℝ))) (d := d₁)
      (fun _ _ _ _ ↦ abs_nonneg _) hd₁_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri x y z).1)
      (ennrealGamma_finset_ne_top 1 T fun x _ ↦ by simp [d₁])
      (by simp [T]) (by simp [T]) (s := (0 : Fin 2 → ℝ)) (t := e₁)
    have hd : d₁ 0 e₁ = 1 := by simp [d₁, e₁]
    linarith
  have hγ₂ : 0 < gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂ := by
    have hdiam := dist_le_two_mul_gammaFunctional (p := 2) (T := (T : Set (Fin 2 → ℝ))) (d := d₂)
      (fun _ _ _ _ ↦ by positivity) hd₂_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri x y z).2)
      (ennrealGamma_finset_ne_top 2 T fun x _ ↦ by simp [d₂])
      (by simp [T]) (by simp [T]) (s := (0 : Fin 2 → ℝ)) (t := e₀)
    have hd : d₂ 0 e₀ = Real.sqrt 2 := by simp [d₂, e₀]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ (1 : ℝ) := fun s hs t ht ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> norm_num [d₁, e₀, e₁]
  have hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Real.sqrt 2 := fun s hs t ht ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp [d₂, e₀, e₁]
  refine ⟨T, hT, d₁, d₂, X, 1, Real.sqrt 2, hbern, hγ₁, hγ₂, zero_lt_one,
    Real.sqrt_pos.mpr zero_lt_two, fun u hu ↦ bernstein_chaining_additive_tail_lt hT
      (fun x _ ↦ by simp [d₁]) hd₁_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri x y z).1)
      (fun x _ ↦ by simp [d₂]) hd₂_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri x y z).2)
      hbern hΔ₁ hΔ₂ hu⟩

/-- Negative non-tautology witness on `Fin 2 → ℝ`: the deterministic process `X t _ = t 0` on
`T = {0, e₀}` with `d₁ = d₂ = 0` and `Δ₁ = Δ₂ = 0` fails `HasBernsteinIncrements` and violates
the additive chaining tail bound at `u = 2`. -/
theorem exists_not_additive_bernstein_tail_fin2 :
    ∃ (T : Finset (Fin 2 → ℝ)) (hT : T.Nonempty) (d₁ d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (X : (Fin 2 → ℝ) → ℝ → ℝ),
      ¬ HasBernsteinIncrements (gaussianReal 0 1) (T : Set (Fin 2 → ℝ)) d₁ d₂ X ∧
      ¬ ((gaussianReal 0 1).real
        {ω | 128 * (gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ +
              gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂) +
            4 * ((2 : ℝ) * 0 + Real.sqrt 2 * 0) <
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤ 4 * Real.exp (-2)) := by
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let T : Finset (Fin 2 → ℝ) := {0, e₀}; have hT : T.Nonempty := Finset.insert_nonempty _ _
  let d₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let X : (Fin 2 → ℝ) → ℝ → ℝ := fun t _ ↦ t 0
  refine ⟨T, hT, d₁, d₂, X, fun h ↦ ?_, fun hle ↦ ?_⟩
  · have hae := h.ae_eq_of_dist_eq_zero (s := (0 : Fin 2 → ℝ)) (t := e₀)
      (by simp [T]) (by simp [T]) rfl rfl
    have hmeas : (gaussianReal 0 1) {ω : ℝ | (0 : ℝ) ≠ 1} = 0 := by
      simpa [X, e₀] using ae_iff.mp hae
    have huniv : {ω : ℝ | (0 : ℝ) ≠ 1} = Set.univ := by ext; simp
    rw [huniv, measure_univ] at hmeas; exact one_ne_zero hmeas
  · have hγ1 : gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ = 0 := gammaFunctional_one_zero_finset
    have hγ2 : gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂ = 0 := by
      simpa [d₂] using gammaFunctional_const_mul (p := 2) (T := (T : Set (Fin 2 → ℝ)))
        (d := fun _ _ ↦ (0 : ℝ)) (c := 0) le_rfl
    have h0mem : (0 : Fin 2 → ℝ) ∈ T := by simp [T]
    have hemem : e₀ ∈ T := by simp [T]
    have huniv :
        {ω | 128 * (gammaFunctional 1 (T : Set (Fin 2 → ℝ)) d₁ +
            gammaFunctional 2 (T : Set (Fin 2 → ℝ)) d₂) +
          4 * ((2 : ℝ) * 0 + Real.sqrt 2 * 0) <
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hle1 : |X e₀ ω - X 0 ω| ≤ T.sup' hT (fun t ↦ |X e₀ ω - X t ω|) :=
        Finset.le_sup' (f := fun t ↦ |X e₀ ω - X t ω|) h0mem
      have hle2 : T.sup' hT (fun t ↦ |X e₀ ω - X t ω|) ≤
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) :=
        Finset.le_sup' (f := fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) hemem
      have hval : |X e₀ ω - X 0 ω| = 1 := by simp [X, e₀]
      rw [hγ1, hγ2]; linarith
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hle
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlt : 4 * Real.exp (-2) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]; exact hexp2
    linarith

end FiniteSubgaussianAndWitnesses

end ProbabilityTheory
