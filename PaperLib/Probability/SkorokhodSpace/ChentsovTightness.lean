module

public import PaperLib.Probability.SkorokhodSpace.ArzelaAscoli
public import PaperLib.Probability.SkorokhodSpace.SeparableMetric

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Chentsov Three-Point Maximal Inequality and Tightness on `SkorokhodSpace E`

This module develops Billingsley's metric-space three-point maximal inequality, right-continuous
step paths, Chentsov's tightness criterion, and non-vacuity/sharpness witnesses on
`ProbabilityTheory.SkorokhodSpace E` ($D([0, \infty), E)$) under standard Lean axioms:

1. **Billingsley's metric-space three-point maximal inequality**: proves
   `measureReal_threePointMax_metric_le` for processes in pseudometric Borel spaces via dyadic
   chaining and geometric level weights.
2. **Right-continuous step paths and Chentsov tightness**: defines `stepPathOfSeq`, establishes
   its measurability (`measurable_stepPathOfSeq`), bounds its three-point modulus
   (`skorokhodModulus3At_stepPathOfSeq_le`, `measureReal_skorokhodModulus3At_stepPath_le`), and
   proves `isTightMeasureSet_stepPath_of_chentsov` in compact metric Borel spaces.
3. **Non-vacuity and sharpness witnesses**: proves `exists_isCompact_skorokhodSpace_nontrivial`
   and `not_isTightMeasureSet_skorokhodSpace_rapid_jumps`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Billingsley's Metric-Space Three-Point Maximal Inequality -/

section ThreePointMaximal

private lemma dyadic_step_a {E : Type*} [PseudoMetricSpace E] (x : ℕ → E)
    {A M B : ℕ} {c₀ Stail : ℝ}
    (ih0 : ∀ t ∈ Set.Icc A M, min (dist (x t) (x A)) (dist (x M) (x t)) ≤ Stail)
    (ih1 : ∀ t ∈ Set.Icc M B, min (dist (x t) (x M)) (dist (x B) (x t)) ≤ Stail)
    (hj_mid : min (dist (x M) (x A)) (dist (x B) (x M)) ≤ c₀) :
    ∀ t ∈ Set.Icc A B, min (dist (x t) (x A)) (dist (x B) (x t)) ≤ c₀ + Stail := by
  have hc₀ : 0 ≤ c₀ := (le_min dist_nonneg dist_nonneg).trans hj_mid
  intro t ⟨htA, htB⟩
  rcases le_or_gt t M with htM | hMt
  · have ha := ih0 t ⟨htA, htM⟩
    rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
    · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
      rcases min_cases (dist (x t) (x A)) (dist (x M) (x t)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1] at ha
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_left _ _).trans
          (by linarith [dist_triangle (x t) (x M) (x A), dist_comm (x t) (x M)])
    · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
      rcases min_cases (dist (x t) (x A)) (dist (x M) (x t)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1] at ha
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith [dist_triangle (x B) (x M) (x t)])
  · have ha := ih1 t ⟨hMt.le, htB⟩
    rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
    · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
      rcases min_cases (dist (x t) (x M)) (dist (x B) (x t)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1] at ha
      · exact (min_le_left _ _).trans (by linarith [dist_triangle (x t) (x M) (x A)])
      · exact (min_le_right _ _).trans (by linarith)
    · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
      rcases min_cases (dist (x t) (x M)) (dist (x B) (x t)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1] at ha
      · exact (min_le_right _ _).trans
          (by linarith [dist_triangle (x B) (x M) (x t), dist_comm (x M) (x t)])
      · exact (min_le_right _ _).trans (by linarith)

private lemma dyadic_step_b {E : Type*} [PseudoMetricSpace E] (x : ℕ → E)
    {A M B : ℕ} {c₀ Stail : ℝ} (hc₀ : 0 ≤ c₀) (hAM : A ≤ M)
    (ih0_a : ∀ t ∈ Set.Icc A M, min (dist (x t) (x A)) (dist (x M) (x t)) ≤ Stail)
    (ih0_b : ∀ u v, A ≤ u → u ≤ v → v ≤ M →
      dist (x M) (x A) ≤ dist (x u) (x M) + dist (x A) (x v) + 2 * Stail)
    (ih1_a : ∀ t ∈ Set.Icc M B, min (dist (x t) (x M)) (dist (x B) (x t)) ≤ Stail)
    (ih1_b : ∀ u v, M ≤ u → u ≤ v → v ≤ B →
      dist (x B) (x M) ≤ dist (x u) (x B) + dist (x M) (x v) + 2 * Stail)
    (hj_mid : min (dist (x M) (x A)) (dist (x B) (x M)) ≤ c₀) :
    ∀ u v, A ≤ u → u ≤ v → v ≤ B →
      dist (x B) (x A) ≤ dist (x u) (x B) + dist (x A) (x v) + 2 * (c₀ + Stail) := by
  have hStail : 0 ≤ Stail := (le_min dist_nonneg dist_nonneg).trans (ih0_a A ⟨le_rfl, hAM⟩)
  intro u v huA huv hvB
  by_cases hcross : u ≤ M ∧ M ≤ v
  · rcases min_cases (dist (x M) (x A)) (dist (x B) (x M)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rw [h1] at hj_mid
    · have hu := ih0_a u ⟨huA, hcross.1⟩
      rcases min_cases (dist (x u) (x A)) (dist (x M) (x u)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h2] at hu
      · linarith [dist_triangle (x B) (x u) (x A), dist_comm (x B) (x u), hc₀, hStail,
          dist_nonneg (x := x A) (y := x v)]
      · linarith [dist_triangle4 (x B) (x u) (x M) (x A), dist_comm (x B) (x u),
          dist_comm (x u) (x M), hc₀, hStail, dist_nonneg (x := x A) (y := x v)]
    · have hv := ih1_a v ⟨hcross.2, hvB⟩
      rcases min_cases (dist (x v) (x M)) (dist (x B) (x v)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h2] at hv
      · linarith [dist_triangle4 (x B) (x M) (x v) (x A), dist_comm (x v) (x M),
          dist_comm (x v) (x A), hc₀, hStail, dist_nonneg (x := x u) (y := x B)]
      · linarith [dist_triangle (x B) (x v) (x A), dist_comm (x v) (x A), hc₀, hStail,
          dist_nonneg (x := x u) (y := x B)]
  · push Not at hcross
    rcases le_or_gt v M with hvM | hMv
    · have hb0 := ih0_b u v huA huv hvM
      rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
      · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
        have hu := ih0_a u ⟨huA, huv.trans hvM⟩
        rcases min_cases (dist (x u) (x A)) (dist (x M) (x u)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rw [h1] at hu
        · linarith [dist_triangle (x B) (x u) (x A), dist_comm (x u) (x B), hc₀, hStail,
            dist_nonneg (x := x A) (y := x v)]
        · linarith [dist_triangle4 (x B) (x u) (x M) (x A), dist_comm (x B) (x u),
            dist_comm (x u) (x M), hc₀, hStail, dist_nonneg (x := x A) (y := x v)]
      · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
        linarith [dist_triangle (x B) (x M) (x A), dist_triangle (x u) (x B) (x M),
          dist_comm (x B) (x M)]
    · have hMu : M < u := by by_contra! hle; exact lt_asymm hMv (hcross hle)
      have hb1 := ih1_b u v hMu.le huv hvB
      rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
      · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
        linarith [dist_triangle (x B) (x M) (x A), dist_triangle (x M) (x A) (x v),
          dist_comm (x M) (x A)]
      · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
        have hv := ih1_a v ⟨hMv.le, hvB⟩
        rcases min_cases (dist (x v) (x M)) (dist (x B) (x v)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rw [h1] at hv
        · linarith [dist_triangle4 (x B) (x M) (x v) (x A), dist_comm (x A) (x v),
            dist_comm (x v) (x M), hc₀, hStail, dist_nonneg (x := x u) (y := x B)]
        · linarith [dist_triangle (x B) (x v) (x A), dist_comm (x A) (x v), hc₀, hStail,
            dist_nonneg (x := x u) (y := x B)]

private lemma dyadic_step_c_left {E : Type*} [PseudoMetricSpace E] (x : ℕ → E)
    {A M B : ℕ} {c₀ Stail : ℝ} (hc₀ : 0 ≤ c₀)
    (part_a : ∀ t ∈ Set.Icc A B, min (dist (x t) (x A)) (dist (x B) (x t)) ≤ c₀ + Stail)
    (ih0_a : ∀ t ∈ Set.Icc A M, min (dist (x t) (x A)) (dist (x M) (x t)) ≤ Stail)
    (ih0_b : ∀ u v, A ≤ u → u ≤ v → v ≤ M →
      dist (x M) (x A) ≤ dist (x u) (x M) + dist (x A) (x v) + 2 * Stail)
    (ih1_a : ∀ t ∈ Set.Icc M B, min (dist (x t) (x M)) (dist (x B) (x t)) ≤ Stail)
    (hj_mid : min (dist (x M) (x A)) (dist (x B) (x M)) ≤ c₀)
    {i j k : ℕ} (hiA : A ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkB : k ≤ B)
    (hjM : j ≤ M) (hMk : M < k) :
    min (dist (x j) (x i)) (dist (x k) (x j)) ≤ 6 * (c₀ + Stail) := by
  have hi_a := ih0_a i ⟨hiA, hij.trans hjM⟩
  have hj_a := ih0_a j ⟨hiA.trans hij, hjM⟩
  have hk_a := ih1_a k ⟨hMk.le, hkB⟩
  have hStail : 0 ≤ Stail := (le_min dist_nonneg dist_nonneg).trans hi_a
  rcases min_cases (dist (x j) (x A)) (dist (x M) (x j)) with ⟨hj1, _⟩ | ⟨hj1, _⟩
  · rw [hj1] at hj_a
    rcases min_cases (dist (x i) (x A)) (dist (x M) (x i)) with ⟨hi1, _⟩ | ⟨hi1, _⟩
    · rw [hi1] at hi_a
      exact (min_le_left _ _).trans (by
        linarith [dist_triangle_right (x j) (x i) (x A), hc₀, hStail])
    · rw [hi1] at hi_a
      have hb0 := ih0_b i j hiA hij hjM
      exact (min_le_left _ _).trans (by
        linarith [dist_triangle4 (x j) (x A) (x M) (x i), dist_comm (x A) (x j),
          dist_comm (x i) (x M), dist_comm (x A) (x M), hc₀, hStail])
  · rw [hj1] at hj_a
    rcases min_cases (dist (x k) (x M)) (dist (x B) (x k)) with ⟨hk1, _⟩ | ⟨hk1, _⟩
    · rw [hk1] at hk_a
      exact (min_le_right _ _).trans (by
        linarith [dist_triangle (x k) (x M) (x j), hc₀, hStail])
    · rw [hk1] at hk_a
      rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
      · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
        rcases min_cases (dist (x i) (x A)) (dist (x M) (x i)) with ⟨hi1, _⟩ | ⟨hi1, _⟩
        · rw [hi1] at hi_a
          exact (min_le_left _ _).trans (by
            linarith [dist_triangle4 (x j) (x M) (x A) (x i), dist_comm (x j) (x M),
              dist_comm (x A) (x i), hc₀, hStail])
        · rw [hi1] at hi_a
          exact (min_le_left _ _).trans (by
            linarith [dist_triangle (x j) (x M) (x i), dist_comm (x j) (x M), hc₀, hStail])
      · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
        have hfull := part_a j ⟨hiA.trans hij, hjk.trans hkB⟩
        rcases min_cases (dist (x j) (x A)) (dist (x B) (x j)) with ⟨hja, _⟩ | ⟨hja, _⟩
        · rw [hja] at hfull
          rcases min_cases (dist (x i) (x A)) (dist (x M) (x i)) with ⟨hi1, _⟩ | ⟨hi1, _⟩
          · rw [hi1] at hi_a
            exact (min_le_left _ _).trans (by
              linarith [dist_triangle_right (x j) (x i) (x A), hc₀, hStail])
          · rw [hi1] at hi_a
            exact (min_le_left _ _).trans (by
              linarith [dist_triangle (x j) (x M) (x i), dist_comm (x j) (x M), hc₀, hStail])
        · rw [hja] at hfull
          exact (min_le_right _ _).trans (by
            linarith [dist_triangle (x k) (x B) (x j), dist_comm (x k) (x B), hc₀, hStail])

private lemma dyadic_step_c_right {E : Type*} [PseudoMetricSpace E] (x : ℕ → E)
    {A M B : ℕ} {c₀ Stail : ℝ} (hc₀ : 0 ≤ c₀)
    (ih0_a : ∀ t ∈ Set.Icc A M, min (dist (x t) (x A)) (dist (x M) (x t)) ≤ Stail)
    (ih1_a : ∀ t ∈ Set.Icc M B, min (dist (x t) (x M)) (dist (x B) (x t)) ≤ Stail)
    (ih1_b : ∀ u v, M ≤ u → u ≤ v → v ≤ B →
      dist (x B) (x M) ≤ dist (x u) (x B) + dist (x M) (x v) + 2 * Stail)
    (hj_mid : min (dist (x M) (x A)) (dist (x B) (x M)) ≤ c₀)
    {i j k : ℕ} (hiA : A ≤ i) (_hij : i ≤ j) (hjk : j ≤ k) (hkB : k ≤ B)
    (hiM : i < M) (hMj : M < j) :
    min (dist (x j) (x i)) (dist (x k) (x j)) ≤ 6 * (c₀ + Stail) := by
  have hi_a := ih0_a i ⟨hiA, hiM.le⟩
  have hj_a := ih1_a j ⟨hMj.le, hjk.trans hkB⟩
  have hk_a := ih1_a k ⟨(hMj.trans_le hjk).le, hkB⟩
  have hStail : 0 ≤ Stail := (le_min dist_nonneg dist_nonneg).trans hi_a
  rcases min_cases (dist (x j) (x M)) (dist (x B) (x j)) with ⟨hj1, _⟩ | ⟨hj1, _⟩
  · rw [hj1] at hj_a
    rcases min_cases (dist (x k) (x M)) (dist (x B) (x k)) with ⟨hk1, _⟩ | ⟨hk1, _⟩
    · rw [hk1] at hk_a
      exact (min_le_right _ _).trans (by
        linarith [dist_triangle_right (x k) (x j) (x M), hc₀, hStail])
    · rw [hk1] at hk_a
      rcases le_total (dist (x M) (x A)) (dist (x B) (x M)) with hle | hle
      · have hm : dist (x M) (x A) ≤ c₀ := (min_eq_left hle) ▸ hj_mid
        rcases min_cases (dist (x i) (x A)) (dist (x M) (x i)) with ⟨hi1, _⟩ | ⟨hi1, _⟩
        · rw [hi1] at hi_a
          exact (min_le_left _ _).trans (by
            linarith [dist_triangle4 (x j) (x M) (x A) (x i), dist_comm (x A) (x i),
              hc₀, hStail])
        · rw [hi1] at hi_a
          exact (min_le_left _ _).trans (by
            linarith [dist_triangle (x j) (x M) (x i), hc₀, hStail])
      · have hm : dist (x B) (x M) ≤ c₀ := (min_eq_right hle) ▸ hj_mid
        exact (min_le_right _ _).trans (by
          linarith [dist_triangle4 (x k) (x B) (x M) (x j), dist_comm (x k) (x B),
            dist_comm (x M) (x j), hc₀, hStail])
  · rw [hj1] at hj_a
    rcases min_cases (dist (x k) (x M)) (dist (x B) (x k)) with ⟨hk1, _⟩ | ⟨hk1, _⟩
    · rw [hk1] at hk_a
      have hb1 := ih1_b j k hMj.le hjk hkB
      exact (min_le_right _ _).trans (by
        linarith [dist_triangle4 (x k) (x M) (x B) (x j), dist_comm (x B) (x M),
          dist_comm (x B) (x j), dist_comm (x k) (x M), hc₀, hStail])
    · rw [hk1] at hk_a
      exact (min_le_right _ _).trans (by
        linarith [dist_triangle (x k) (x B) (x j), dist_comm (x k) (x B), hc₀, hStail])

private lemma dyadic_threePoint_bound {E : Type*} [PseudoMetricSpace E] (x : ℕ → E) {N : ℕ}
    {c : ℕ → ℝ} (hc_nn : ∀ l ∈ Finset.Icc 1 N, 0 ≤ c l)
    (hjump : ∀ l ∈ Finset.Icc 1 N, ∀ p < 2 ^ (l - 1),
      min (dist (x ((2 * p + 1) * 2 ^ (N - l))) (x (2 * p * 2 ^ (N - l))))
        (dist (x ((2 * p + 2) * 2 ^ (N - l))) (x ((2 * p + 1) * 2 ^ (N - l)))) ≤ c l) :
    ∀ K ≤ N, ∀ p < 2 ^ (N - K),
      (∀ t ∈ Set.Icc (p * 2 ^ K) ((p + 1) * 2 ^ K),
        min (dist (x t) (x (p * 2 ^ K))) (dist (x ((p + 1) * 2 ^ K)) (x t)) ≤
          ∑ l ∈ Finset.Icc (N - K + 1) N, c l) ∧
      (∀ u v, p * 2 ^ K ≤ u → u ≤ v → v ≤ (p + 1) * 2 ^ K →
        dist (x ((p + 1) * 2 ^ K)) (x (p * 2 ^ K)) ≤
          dist (x u) (x ((p + 1) * 2 ^ K)) + dist (x (p * 2 ^ K)) (x v) +
            2 * ∑ l ∈ Finset.Icc (N - K + 1) N, c l) ∧
      (∀ i j k, p * 2 ^ K ≤ i → i ≤ j → j ≤ k → k ≤ (p + 1) * 2 ^ K →
        min (dist (x j) (x i)) (dist (x k) (x j)) ≤
          6 * ∑ l ∈ Finset.Icc (N - K + 1) N, c l) := by
  intro K; induction K with
  | zero =>
    intro _ p _; simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt
      (Nat.lt_succ_self N), Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one]
    refine ⟨fun t ⟨ht1, ht2⟩ ↦ ?_, fun u v hu1 huv hv2 ↦ ?_, fun i j k hi hij hjk hk ↦ ?_⟩
    · rcases (by omega : t = p ∨ t = p + 1) with rfl | rfl <;> simp
    · rcases (by omega : u = p ∨ v = p + 1) with rfl | rfl <;> simp [dist_comm]
    · rcases (by omega : i = j ∨ j = k) with rfl | rfl <;> simp
  | succ K ih =>
    intro hK1 p hp
    have hexp : N - K = N - (K + 1) + 1 := by omega
    have hl₀ : N - K ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases ih (by omega) (2 * p) (by rw [hexp, pow_succ]; omega) with ⟨ih0_a, ih0_b, ih0_c⟩
    rcases ih (by omega) (2 * p + 1) (by rw [hexp, pow_succ]; omega) with ⟨ih1_a, ih1_b, ih1_c⟩
    let A := p * 2 ^ (K + 1); let M := (2 * p + 1) * 2 ^ K; let B := (p + 1) * 2 ^ (K + 1)
    have hA_eq : 2 * p * 2 ^ K = A := by dsimp [A]; rw [pow_succ]; ring
    have hB_eq : (2 * p + 1 + 1) * 2 ^ K = B := by dsimp [B]; rw [pow_succ]; ring
    have hS_split : ∑ l ∈ Finset.Icc (N - (K + 1) + 1) N, c l =
        c (N - K) + ∑ l ∈ Finset.Icc (N - K + 1) N, c l := by
      rw [show N - (K + 1) + 1 = N - K by omega,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : N - K ≤ N),
        Finset.sum_insert (by simp)]
    have hj_mid : min (dist (x M) (x A)) (dist (x B) (x M)) ≤ c (N - K) := by
      have h := hjump (N - K) hl₀ p (by simpa [show N - K - 1 = N - (K + 1) by omega] using hp)
      rwa [show N - (N - K) = K by omega, hA_eq, hB_eq] at h
    rw [hS_split]; rw [hA_eq] at ih0_a ih0_b ih0_c; rw [hB_eq] at ih1_a ih1_b ih1_c
    have part_a := dyadic_step_a x ih0_a ih1_a hj_mid
    have part_b := dyadic_step_b x (hc_nn _ hl₀)
      (by dsimp [A, M]; rw [pow_succ']; linarith [Nat.one_le_two_pow (n := K)])
      ih0_a ih0_b ih1_a ih1_b hj_mid
    refine ⟨part_a, part_b, fun i j k hiA hij hjk hkB ↦ ?_⟩
    rcases le_or_gt k M with hkM | hMk
    · exact (ih0_c i j k hiA hij hjk hkM).trans (by
        linarith [hc_nn _ hl₀, show 0 ≤ ∑ l ∈ Finset.Icc (N - K + 1) N, c l from
          Finset.sum_nonneg fun l hl ↦ hc_nn l (Finset.mem_Icc.mpr ⟨by
            have := (Finset.mem_Icc.mp hl).1; omega, (Finset.mem_Icc.mp hl).2⟩)])
    · rcases le_or_gt M i with hMi | hiM
      · exact (ih1_c i j k hMi hij hjk hkB).trans (by
          linarith [hc_nn _ hl₀, show 0 ≤ ∑ l ∈ Finset.Icc (N - K + 1) N, c l from
            Finset.sum_nonneg fun l hl ↦ hc_nn l (Finset.mem_Icc.mpr ⟨by
              have := (Finset.mem_Icc.mp hl).1; omega, (Finset.mem_Icc.mp hl).2⟩)])
      · rcases le_or_gt j M with hjM | hMj
        · exact dyadic_step_c_left x (hc_nn _ hl₀) part_a ih0_a ih0_b ih1_a hj_mid
            hiA hij hjk hkB hjM hMk
        · exact dyadic_step_c_right x (hc_nn _ hl₀) ih0_a ih1_a ih1_b hj_mid
            hiA hij hjk hkB hiM hMj

private lemma mul_measureReal_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω) {u : ℝ} :
    u * P.real {ω | u ≤ f ω} ≤ ∫ ω, f ω ∂P := by
  let g : Ω → ℝ := hf_int.aemeasurable.mk f
  have hfg : f =ᵐ[P] g := hf_int.aemeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf_int.aemeasurable.measurable_mk
  have hg_int : Integrable g P := hf_int.congr hfg
  have hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω := hfg.mono fun ω hω ↦ hω ▸ hf_nn ω
  let A : Set Ω := {ω | u ≤ g ω}
  have hmeas_eq : P.real {ω | u ≤ f ω} = P.real A :=
    measureReal_congr (hfg.mono fun ω hω ↦ by simp [A, hω])
  calc u * P.real {ω | u ≤ f ω}
      = u * P.real A := by rw [hmeas_eq]
    _ = ∫ _ in A, u ∂P := by simp [Measure.real, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in A, g ω ∂P :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
          hg_int.integrableOn (measurableSet_le measurable_const hg_meas) fun _ hω ↦ hω
    _ ≤ ∫ ω, g ω ∂P := setIntegral_le_integral hg_int hg_nn
    _ = ∫ ω, f ω ∂P := (integral_congr_ae hfg).symm

private lemma level_dyadic_rpow_algebra {k : ℕ} {η C r α δ : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hδ : 0 < δ) :
    let β := (α - 1) / (2 * r + 1)
    ((2 ^ k : ℕ) : ℝ) * (((η * (2 : ℝ) ^ (-((k : ℝ) * β))) ^ (-(2 * r))) *
      (C * (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ * (((2 ^ k : ℕ) : ℝ) * (2 ^ 1 : ℝ)) * 0 +
        (2 : ℝ) ^ (-(k : ℝ)) * δ) ^ α)) =
      C * η ^ (-(2 * r)) * δ ^ α * ((2 : ℝ) ^ (-β)) ^ k := by
  intro β
  have hβ_id : 1 + 2 * r * β - α = -β := by dsimp [β]; field_simp; ring
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h1 : (η * (2 : ℝ) ^ (-((k : ℝ) * β))) ^ (-(2 * r)) =
      η ^ (-(2 * r)) * (2 : ℝ) ^ ((k : ℝ) * (2 * r * β)) := by
    rw [Real.mul_rpow hη.le (Real.rpow_pos_of_pos h2pos _).le, ← Real.rpow_mul h2pos.le]
    congr 2; ring
  have h2 : (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ * (((2 ^ k : ℕ) : ℝ) * (2 ^ 1 : ℝ)) * 0 +
      (2 : ℝ) ^ (-(k : ℝ)) * δ) ^ α = (2 : ℝ) ^ (-((k : ℝ) * α)) * δ ^ α := by
    simp only [mul_zero, zero_add]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos h2pos _).le hδ.le, ← Real.rpow_mul h2pos.le]
    congr 2; ring
  rw [h1, h2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul h2pos.le]
  calc (2 : ℝ) ^ (k : ℝ) * (η ^ (-(2 * r)) * (2 : ℝ) ^ ((k : ℝ) * (2 * r * β)) *
        (C * ((2 : ℝ) ^ (-((k : ℝ) * α)) * δ ^ α)))
      = C * η ^ (-(2 * r)) * δ ^ α *
          ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (2 * r * β)) *
            (2 : ℝ) ^ (-((k : ℝ) * α))) := by ring
    _ = C * η ^ (-(2 * r)) * δ ^ α *
          (2 : ℝ) ^ ((k : ℝ) + (k : ℝ) * (2 * r * β) + -((k : ℝ) * α)) := by
        rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
    _ = C * η ^ (-(2 * r)) * δ ^ α * (2 : ℝ) ^ (-β * (k : ℝ)) := by
        congr 2; linear_combination (k : ℝ) * hβ_id

/-- **Billingsley's metric-space three-point maximal inequality**: for a process
`X : Fin (2 ^ N + 1) → Ω → E` into a pseudometric Borel space satisfying
`∫ ω, dist (X j ω) (X i ω) ^ r * dist (X k ω) (X j ω) ^ r ∂P ≤ C * ((k - i) * δ) ^ α`
with `0 ≤ C`, `0 < r`, `1 < α`, and `0 < δ`, the probability that some triple `i ≤ j ≤ k` has
`min (dist (X j ω) (X i ω)) (dist (X k ω) (X j ω)) ≥ lam` is bounded by
`K(r, α) * C * lam ^ (-(2 * r)) * (2 ^ N * δ) ^ α`. -/
theorem measureReal_threePointMax_metric_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [PseudoMetricSpace E]
    {N : ℕ} (X : Fin (2 ^ N + 1) → Ω → E)
    {C r α δ lam : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hα : 1 < α) (hδ : 0 < δ) (hlam : 0 < lam)
    (hInt : ∀ i j k : Fin (2 ^ N + 1), i ≤ j → j ≤ k →
      Integrable (fun ω ↦ dist (X j ω) (X i ω) ^ r * dist (X k ω) (X j ω) ^ r) P)
    (hmoment : ∀ i j k : Fin (2 ^ N + 1), i ≤ j → j ≤ k →
      ∫ ω, dist (X j ω) (X i ω) ^ r * dist (X k ω) (X j ω) ^ r ∂P ≤
        C * (((k : ℝ) - (i : ℝ)) * δ) ^ α) :
    P.real {ω | ∃ i j k : Fin (2 ^ N + 1), i ≤ j ∧ j ≤ k ∧
      lam ≤ min (dist (X j ω) (X i ω)) (dist (X k ω) (X j ω))} ≤
      ((7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
        (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) *
        C * lam ^ (-(2 * r)) * ((2 ^ N : ℝ) * δ) ^ α := by
  let β : ℝ := (α - 1) / (2 * r + 1)
  have hβ : 0 < β := div_pos (sub_pos.mpr hα) (by linarith)
  let q : ℝ := (2 : ℝ) ^ (-β)
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let η : ℝ := lam * (1 - q) / 7
  have hη : 0 < η := div_pos (mul_pos hlam h1q) (by norm_num)
  let c : ℕ → ℝ := fun l ↦ η * (2 : ℝ) ^ (-(((l - 1 : ℕ) : ℝ) * β))
  have hc_pos : ∀ l, 0 < c l := fun l ↦ mul_pos hη (Real.rpow_pos_of_pos two_pos _)
  have hsum_c : 6 * ∑ l ∈ Finset.Icc 1 N, c l < lam := by
    have hcongr : ∑ l ∈ Finset.Icc 1 N, c l = η * ∑ k ∈ Finset.range N, q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by omega⟩)
        (fun l _ ↦ ?_)
      dsimp only [c, q]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-β)) (l - 1), ← Real.rpow_mul two_pos.le]
      congr 2; ring
    have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) :=
      ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (Finset.range N)
        fun _ _ ↦ pow_nonneg hq0.le _).trans_eq
        ((tsum_geometric_of_lt_one hq0.le hq1).trans (one_div (1 - q)).symm)
    rw [hcongr]
    have hmul := mul_le_mul_of_nonneg_left hgeom hη.le
    rw [show η * (1 / (1 - q)) = lam / 7 by dsimp only [η]; field_simp [h1q.ne']] at hmul
    linarith
  let idx (m : ℕ) : Fin (2 ^ N + 1) := ⟨min m (2 ^ N), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let B (l p : ℕ) : Set Ω := {ω | c l ≤ min
    (dist (X (idx ((2 * p + 1) * 2 ^ (N - l))) ω) (X (idx (2 * p * 2 ^ (N - l))) ω))
    (dist (X (idx ((2 * p + 2) * 2 ^ (N - l))) ω) (X (idx ((2 * p + 1) * 2 ^ (N - l))) ω))}
  have hsub : {ω | ∃ i j k : Fin (2 ^ N + 1), i ≤ j ∧ j ≤ k ∧
      lam ≤ min (dist (X j ω) (X i ω)) (dist (X k ω) (X j ω))} ⊆
      ⋃ l ∈ Finset.Icc 1 N, ⋃ p ∈ Finset.range (2 ^ (l - 1)), B l p := by
    intro ω ⟨i, j, k, hij, hjk, hlam_le⟩
    by_contra hnot; simp only [mem_iUnion, exists_prop, not_exists, not_and, B] at hnot
    have hbnd := (dyadic_threePoint_bound (fun n ↦ X (idx n) ω) (fun l _ ↦ (hc_pos l).le)
      (fun l hl p hp ↦ (not_le.mp (hnot l hl p (Finset.mem_range.mpr hp))).le) N le_rfl 0
      (by simp)).2.2
      i.1 j.1 k.1 (by simp) hij hjk (by simpa using Nat.le_of_lt_succ k.2)
    simp only [Nat.sub_self, zero_add] at hbnd
    have hidx_eq : ∀ u : Fin (2 ^ N + 1), idx u.1 = u := fun u ↦
      Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ u.2))
    rw [hidx_eq i, hidx_eq j, hidx_eq k] at hbnd; linarith
  have hB_le : ∀ l ∈ Finset.Icc 1 N, ∀ p ∈ Finset.range (2 ^ (l - 1)),
      P.real (B l p) ≤ (c l) ^ (-(2 * r)) * C * (((2 ^ (N - l + 1) : ℕ) : ℝ) * δ) ^ α := by
    intro l hl p hp
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlN : l ≤ N := (Finset.mem_Icc.mp hl).2
    have hp' : p < 2 ^ (l - 1) := Finset.mem_range.mp hp
    have hb_le : (2 * p + 2) * 2 ^ (N - l) ≤ 2 ^ N := by
      calc (2 * p + 2) * 2 ^ (N - l) ≤ (2 * 2 ^ (l - 1)) * 2 ^ (N - l) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ ((l - 1) + 1 + (N - l)) := by rw [← pow_succ', ← pow_add]
        _ = 2 ^ N := by congr 1; omega
    let ia := idx (2 * p * 2 ^ (N - l))
    let im := idx ((2 * p + 1) * 2 ^ (N - l))
    let ib := idx ((2 * p + 2) * 2 ^ (N - l))
    have hia : ia.1 = 2 * p * 2 ^ (N - l) :=
      Nat.min_eq_left ((Nat.mul_le_mul_right _ (by omega)).trans hb_le)
    have him : im.1 = (2 * p + 1) * 2 ^ (N - l) :=
      Nat.min_eq_left ((Nat.mul_le_mul_right _ (by omega)).trans hb_le)
    have hib : ib.1 = (2 * p + 2) * 2 ^ (N - l) := Nat.min_eq_left hb_le
    have hia_im : ia ≤ im := Fin.le_iff_val_le_val.mpr
      (by rw [hia, him]; exact Nat.mul_le_mul_right _ (by omega))
    have him_ib : im ≤ ib := Fin.le_iff_val_le_val.mpr
      (by rw [him, hib]; exact Nat.mul_le_mul_right _ (by omega))
    have hsub_ev : B l p ⊆
        {ω | (c l) ^ (2 * r) ≤ dist (X im ω) (X ia ω) ^ r * dist (X ib ω) (X im ω) ^ r} := by
      intro ω hω
      have h1 : c l ≤ dist (X im ω) (X ia ω) := hω.trans (min_le_left _ _)
      have h2 : c l ≤ dist (X ib ω) (X im ω) := hω.trans (min_le_right _ _)
      rw [show (c l) ^ (2 * r) = (c l) ^ r * (c l) ^ r by
        rw [← Real.rpow_add (hc_pos l)]; congr 1; ring]
      exact mul_le_mul (Real.rpow_le_rpow (hc_pos l).le h1 hr.le)
        (Real.rpow_le_rpow (hc_pos l).le h2 hr.le)
        (Real.rpow_nonneg (hc_pos l).le r) (Real.rpow_nonneg dist_nonneg r)
    have hmarkov := mul_measureReal_le_integral (hInt ia im ib hia_im him_ib)
      (fun ω ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      (u := (c l) ^ (2 * r))
    have hmom := hmoment ia im ib hia_im him_ib
    have hspan : ((ib : ℝ) - (ia : ℝ)) = ((2 ^ (N - l + 1) : ℕ) : ℝ) := by
      rw [hia, hib]
      have hnat : (2 * p + 2) * 2 ^ (N - l) - 2 * p * 2 ^ (N - l) = 2 ^ (N - l + 1) := by
        rw [pow_succ]; ring_nf; omega
      have hcast : (((2 * p + 2) * 2 ^ (N - l) - 2 * p * 2 ^ (N - l) : ℕ) : ℝ) =
          ((2 ^ (N - l + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at hcast; exact hcast
    rw [hspan] at hmom
    have hpow_pos : 0 < (c l) ^ (2 * r) := Real.rpow_pos_of_pos (hc_pos l) _
    have hle1 : (c l) ^ (2 * r) * P.real (B l p) ≤
        C * (((2 ^ (N - l + 1) : ℕ) : ℝ) * δ) ^ α :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub_ev (measure_ne_top P _)) hpow_pos.le).trans
        (hmarkov.trans hmom)
    have hle2 := (le_div_iff₀' hpow_pos).mpr hle1
    rwa [div_eq_inv_mul, ← Real.rpow_neg (hc_pos l).le, ← mul_assoc] at hle2
  have hunion_le : P.real {ω | ∃ i j k : Fin (2 ^ N + 1), i ≤ j ∧ j ≤ k ∧
      lam ≤ min (dist (X j ω) (X i ω)) (dist (X k ω) (X j ω))} ≤
      ∑ l ∈ Finset.Icc 1 N, ((2 ^ (l - 1) : ℕ) : ℝ) *
        ((c l) ^ (-(2 * r)) * C * (((2 ^ (N - l + 1) : ℕ) : ℝ) * δ) ^ α) := by
    have hun1 : P.real (⋃ l ∈ Finset.Icc 1 N, ⋃ p ∈ Finset.range (2 ^ (l - 1)), B l p) ≤
        ∑ l ∈ Finset.Icc 1 N, P.real (⋃ p ∈ Finset.range (2 ^ (l - 1)), B l p) := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        (measure_biUnion_finset_le _ _)
    refine ((measureReal_mono hsub (measure_ne_top P _)).trans hun1).trans
      (Finset.sum_le_sum fun l hl ↦ ?_)
    have hun2 : P.real (⋃ p ∈ Finset.range (2 ^ (l - 1)), B l p) ≤
        ∑ p ∈ Finset.range (2 ^ (l - 1)), P.real (B l p) := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        (measure_biUnion_finset_le _ _)
    exact hun2.trans ((Finset.sum_le_sum fun p hp ↦ hB_le l hl p hp).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul]))
  have hlevel_congr : ∑ l ∈ Finset.Icc 1 N, ((2 ^ (l - 1) : ℕ) : ℝ) *
      ((c l) ^ (-(2 * r)) * C * (((2 ^ (N - l + 1) : ℕ) : ℝ) * δ) ^ α) =
      C * η ^ (-(2 * r)) * (((2 ^ N : ℕ) : ℝ) * δ) ^ α * ∑ k ∈ Finset.range N, q ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun l hl ↦ ?_)
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlN : l ≤ N := (Finset.mem_Icc.mp hl).2
    have h2N : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
    have hsplit_span : ((2 ^ (N - l + 1) : ℕ) : ℝ) * δ =
        (2 : ℝ) ^ (-((l - 1 : ℕ) : ℝ)) * (((2 ^ N : ℕ) : ℝ) * δ) := by
      have hpow_eq : (2 : ℝ) ^ (-((l - 1 : ℕ) : ℝ)) * ((2 ^ N : ℕ) : ℝ) =
          ((2 ^ (N - l + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) N,
          ← Real.rpow_natCast (2 : ℝ) (N - l + 1), ← Real.rpow_add two_pos]
        congr 1; have : (l - 1) + (N - l + 1) = N := by omega
        have hcast : ((((l - 1) + (N - l + 1) : ℕ)) : ℝ) = (N : ℝ) := by exact_mod_cast this
        push_cast at hcast ⊢; linarith
      rw [← mul_assoc, hpow_eq]
    rw [hsplit_span]
    have halg := level_dyadic_rpow_algebra (k := l - 1) (C := C) (α := α) hη hr (mul_pos h2N hδ)
    simpa [c, q, β, mul_assoc] using halg
  have hgeom_tot : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) :=
    ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (Finset.range N)
      fun _ _ ↦ pow_nonneg hq0.le _).trans_eq
        ((tsum_geometric_of_lt_one hq0.le hq1).trans (one_div (1 - q)).symm)
  refine hunion_le.trans ((hlevel_congr ▸ mul_le_mul_of_nonneg_left hgeom_tot
    (by positivity)).trans_eq ?_)
  dsimp only [η, q, β]
  rw [show lam * (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1)))) / 7 =
      lam * ((1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1)))) / 7) by ring,
    Real.mul_rpow hlam.le (div_nonneg h1q.le (by norm_num)),
    Real.rpow_neg (div_nonneg h1q.le (by norm_num)),
    ← Real.inv_rpow (div_nonneg h1q.le (by norm_num)),
    inv_div, Nat.cast_pow, Nat.cast_ofNat]
  ring

end ThreePointMaximal

/-! ### 2. Right-Continuous Step Paths and Chentsov Tightness -/

section ChentsovTightness

/-- The right-continuous step path in `SkorokhodSpace E` associated to a discrete sequence
`x : ℕ → E` at jump rate `lam > 0`, defined by $t \mapsto x_{\lfloor t \cdot \lambda \rfloor}$. -/
@[expose] noncomputable def stepPathOfSeq {E : Type*} [TopologicalSpace E]
    (x : ℕ → E) {lam : ℝ} (hlam : 0 < lam) : SkorokhodSpace E :=
  ⟨fun t ↦ x ⌊(t : ℝ) * lam⌋₊, by
    simpa only [mul_comm _ lam] using ProbabilityTheory.isCadlag_floor_mul x hlam.le⟩

/-- Definitional unfolding of `stepPathOfSeq`. -/
lemma stepPathOfSeq_def {E : Type*} [TopologicalSpace E]
    (x : ℕ → E) {lam : ℝ} (hlam : 0 < lam) :
    stepPathOfSeq x hlam = ⟨fun t ↦ x ⌊(t : ℝ) * lam⌋₊, by
      simpa only [mul_comm _ lam] using ProbabilityTheory.isCadlag_floor_mul x hlam.le⟩ := rfl

@[simp]
lemma stepPathOfSeq_apply {E : Type*} [TopologicalSpace E]
    (x : ℕ → E) {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    stepPathOfSeq x hlam t = x ⌊(t : ℝ) * lam⌋₊ := rfl

lemma stepPathOfSeq_zero {E : Type*} [TopologicalSpace E]
    (x : ℕ → E) {lam : ℝ} (hlam : 0 < lam) :
    stepPathOfSeq x hlam 0 = x 0 := by simp

/-- Measurability of the step-path embedding `ω ↦ stepPathOfSeq (fun n ↦ X n ω) hlam` into
`SkorokhodSpace E` for a second-countable pseudometric Borel space `E`. -/
theorem measurable_stepPathOfSeq {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) {lam : ℝ} (hlam : 0 < lam) :
    Measurable (fun ω ↦ stepPathOfSeq (fun n ↦ X n ω) hlam) := by
  have hmeas : @Measurable Ω (SkorokhodSpace E) _ (cylindricalSigmaAlgebra E)
      (fun ω ↦ stepPathOfSeq (fun n ↦ X n ω) hlam) := by
    rw [cylindricalSigmaAlgebra_def, measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp
      (by simpa only [Function.comp_def, stepPathOfSeq_apply] using hX ⌊(t : ℝ) * lam⌋₊)
  convert hmeas
  exact instMeasurableSpace_eq_cylindricalSigmaAlgebra

private lemma exists_dyadic_block_of_span_le {N m : ℕ} (hmN : m + 1 ≤ N)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkN : k ≤ 2 ^ N) (hki : k - i ≤ 2 ^ m) :
    ∃ q < 2 ^ (N - m), q * 2 ^ m + 2 ^ (m + 1) ≤ 2 ^ N ∧
      ∃ (i' j' k' : Fin (2 ^ (m + 1) + 1)), i' ≤ j' ∧ j' ≤ k' ∧
        q * 2 ^ m + i'.1 = i ∧ q * 2 ^ m + j'.1 = j ∧ q * 2 ^ m + k'.1 = k := by
  by_cases hfit : i + 2 ^ (m + 1) ≤ 2 ^ N
  · let q : ℕ := i / 2 ^ m
    have hq_mul : q * 2 ^ m ≤ i := Nat.div_mul_le_self i (2 ^ m)
    have hq_lt_i : i < q * 2 ^ m + 2 ^ m := by
      have := Nat.div_add_mod i (2 ^ m); have := Nat.mod_lt i (Nat.two_pow_pos m)
      dsimp only [q]; linarith
    have hq_off : q * 2 ^ m + 2 ^ (m + 1) ≤ 2 ^ N := by omega
    have hq_lt : q < 2 ^ (N - m) := by
      have hmul_lt : q * 2 ^ m < 2 ^ (N - m) * 2 ^ m := by
        rw [← pow_add, show N - m + m = N by omega]; have := Nat.two_pow_pos (m + 1); omega
      exact (Nat.mul_lt_mul_right (Nat.two_pow_pos m)).mp hmul_lt
    refine ⟨q, hq_lt, hq_off,
      ⟨i - q * 2 ^ m, Nat.lt_succ_of_le (by omega)⟩,
      ⟨j - q * 2 ^ m, Nat.lt_succ_of_le (by omega)⟩,
      ⟨k - q * 2 ^ m, Nat.lt_succ_of_le (by rw [pow_succ]; omega)⟩,
      Fin.le_iff_val_le_val.mpr (by dsimp; omega),
      Fin.le_iff_val_le_val.mpr (by dsimp; omega),
      by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · let q : ℕ := 2 ^ (N - m) - 2
    have h2Nm : 2 ≤ 2 ^ (N - m) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (N - m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq_eq : q * 2 ^ m + 2 ^ (m + 1) = 2 ^ N := by
      calc q * 2 ^ m + 2 ^ (m + 1) = (q + 2) * 2 ^ m := by rw [pow_succ]; ring
        _ = 2 ^ (N - m) * 2 ^ m := by congr 1; omega
        _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
    have hq_lt : q < 2 ^ (N - m) := by omega
    have hq_le_i : q * 2 ^ m ≤ i := by
      have htot : (q + 2) * 2 ^ m = 2 ^ N := by
        rw [show q + 2 = 2 ^ (N - m) by omega, ← pow_add]; congr 1; omega
      rw [pow_succ] at hfit; omega
    refine ⟨q, hq_lt, hq_eq.le,
      ⟨i - q * 2 ^ m, Nat.lt_succ_of_le (by omega)⟩,
      ⟨j - q * 2 ^ m, Nat.lt_succ_of_le (by omega)⟩,
      ⟨k - q * 2 ^ m, Nat.lt_succ_of_le (by omega)⟩,
      Fin.le_iff_val_le_val.mpr (by dsimp; omega),
      Fin.le_iff_val_le_val.mpr (by dsimp; omega),
      by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

/-- Deterministic bound of the horizon-$T$ three-point modulus `skorokhodModulus3At` of a step path
`stepPathOfSeq x hlam` by the maximum three-point increment over dyadic grid blocks. -/
theorem skorokhodModulus3At_stepPathOfSeq_le {E : Type*} [PseudoMetricSpace E]
    (x : ℕ → E) {lam : ℝ} (hlam : 0 < lam) {T : ℝ≥0} {δ c : ℝ}
    (hc : 0 ≤ c) {N m : ℕ} (hmN : m + 1 ≤ N)
    (hTN : (T : ℝ) * lam ≤ (2 ^ N : ℝ))
    (hδm : ⌊δ * lam⌋₊ + 1 ≤ 2 ^ m)
    (hblock : ∀ q < 2 ^ (N - m), q * 2 ^ m + 2 ^ (m + 1) ≤ 2 ^ N →
      ∀ i j k : Fin (2 ^ (m + 1) + 1), i ≤ j → j ≤ k →
        min (dist (x (q * 2 ^ m + j.1)) (x (q * 2 ^ m + i.1)))
          (dist (x (q * 2 ^ m + k.1)) (x (q * 2 ^ m + j.1))) ≤ c) :
    skorokhodModulus3At (stepPathOfSeq x hlam) T δ ≤ c := by
  refine skorokhodModulus3At_le hc fun t₁ t t₂ h1 h2 hT hspan ↦ ?_
  let i : ℕ := ⌊(t₁ : ℝ) * lam⌋₊
  let j : ℕ := ⌊(t : ℝ) * lam⌋₊
  let k : ℕ := ⌊(t₂ : ℝ) * lam⌋₊
  have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h1) hlam.le)
  have hjk : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h2) hlam.le)
  have hkN : k ≤ 2 ^ N := Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hT) hlam.le).trans
      (by exact_mod_cast hTN))
  have hki : k - i ≤ 2 ^ m := by
    have hk_lt : k < i + (⌊δ * lam⌋₊ + 2) := by
      have hk1 := Nat.floor_le (mul_nonneg (NNReal.coe_nonneg t₂) hlam.le)
      have hi1 := Nat.lt_floor_add_one ((t₁ : ℝ) * lam)
      have hd1 := Nat.lt_floor_add_one (δ * lam)
      have hs1 := mul_le_mul_of_nonneg_right hspan hlam.le
      exact_mod_cast (by push_cast; nlinarith : (k : ℝ) < ((i + (⌊δ * lam⌋₊ + 2) : ℕ) : ℝ))
    omega
  rcases exists_dyadic_block_of_span_le hmN hij hjk hkN hki with
    ⟨q, hq, hq_off, i', j', k', hi'j', hj'k', hi_eq, hj_eq, hk_eq⟩
  have hb := hblock q hq hq_off i' j' k' hi'j' hj'k'
  rwa [hi_eq, hj_eq, hk_eq] at hb

private lemma exists_pow2_bounds_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    ∃ m : ℕ, ⌊x⌋₊ + 1 ≤ 2 ^ m ∧ (2 ^ m : ℝ) ≤ 4 * x := by
  let m : ℕ := Nat.log2 (⌊x⌋₊ + 1) + 1
  have hlt : ⌊x⌋₊ + 1 < 2 ^ m := Nat.lt_log2_self
  have hle : 2 ^ (Nat.log2 (⌊x⌋₊ + 1)) ≤ ⌊x⌋₊ + 1 := Nat.log2_self_le (by omega)
  refine ⟨m, hlt.le, ?_⟩
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hle_cast : ((2 ^ Nat.log2 (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hle
  rw [Nat.cast_add, Nat.cast_one] at hle_cast
  have hle' : ((2 ^ Nat.log2 (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ x + 1 := by linarith
  calc (2 ^ m : ℝ) = ((2 ^ m : ℕ) : ℝ) := by norm_cast
    _ = 2 * ((2 ^ Nat.log2 (⌊x⌋₊ + 1) : ℕ) : ℝ) := by dsimp only [m]; norm_cast; rw [pow_succ']
    _ ≤ 2 * (x + 1) := by linarith
    _ ≤ 4 * x := by linarith

private lemma exists_pow2_sandwiched {y : ℝ} (hy : 1 ≤ y) :
    ∃ N : ℕ, y ≤ (2 ^ N : ℝ) ∧ (2 ^ N : ℝ) ≤ 2 * y := by
  let N : ℕ := Nat.log2 ⌊y⌋₊ + 1
  have hlt_nat : ⌊y⌋₊ < 2 ^ N := Nat.lt_log2_self
  have hle_nat : 2 ^ Nat.log2 ⌊y⌋₊ ≤ ⌊y⌋₊ :=
    Nat.log2_self_le (Nat.floor_pos.mpr hy).ne'
  refine ⟨N, ?_, ?_⟩
  · have : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    push_cast at this; linarith [Nat.lt_floor_add_one y]
  · have hpow : (2 ^ N : ℝ) = 2 * ((2 ^ Nat.log2 ⌊y⌋₊ : ℕ) : ℝ) := by
      dsimp only [N]; norm_cast; rw [pow_succ']
    have hle' : ((2 ^ Nat.log2 ⌊y⌋₊ : ℕ) : ℝ) ≤ y :=
      (by exact_mod_cast hle_nat :
        ((2 ^ Nat.log2 ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    linarith

/-- **Chentsov three-point modulus tail bound for step paths**: under a uniform three-point
moment condition
`∫ dist(S_{⌊t₂ λ⌋}, S_{⌊t₁ λ⌋})^r dist(S_{⌊t₃ λ⌋}, S_{⌊t₂ λ⌋})^r dP ≤ C (t₃ - t₁)^α`
(`α > 1, r > 0`), the horizon-$T$ three-point modulus of `stepPathOfSeq` satisfies
`P.real {ω | eps ≤ skorokhodModulus3At (W ω) T δ} ≤`
`C' * C * ((T + 1) + δ) * δ ^ (α - 1) * eps ^ (-(2 * r))`
uniformly in the time scale `lam > 0`. -/
theorem measureReal_skorokhodModulus3At_stepPath_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [PseudoMetricSpace E]
    {S : ℕ → Ω → E} {lam C r α : ℝ} (hlam : 0 < lam)
    (hC : 0 ≤ C) (hr : 0 < r) (hα : 1 < α)
    (hInt : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      Integrable (fun ω ↦ dist (S b ω) (S a ω) ^ r * dist (S c ω) (S b ω) ^ r) P)
    (hmoment : ∀ (t₁ t₂ t₃ : ℝ≥0), t₁ ≤ t₂ → t₂ ≤ t₃ →
      ∫ ω, dist (S ⌊(t₂ : ℝ) * lam⌋₊ ω) (S ⌊(t₁ : ℝ) * lam⌋₊ ω) ^ r *
        dist (S ⌊(t₃ : ℝ) * lam⌋₊ ω) (S ⌊(t₂ : ℝ) * lam⌋₊ ω) ^ r ∂P ≤
          C * ((t₃ : ℝ) - (t₁ : ℝ)) ^ α)
    (T : ℝ≥0) {δ eps : ℝ} (hδ : 0 ≤ δ) (heps : 0 < eps) :
    P.real {ω | eps ≤ skorokhodModulus3At (stepPathOfSeq (fun n ↦ S n ω) hlam) T δ} ≤
      ((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) *
        ((7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
          (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1)))))) *
        C * (2 * ((T : ℝ) + 1) + 16 * δ) * δ ^ (α - 1) * eps ^ (-(2 * r)) := by
  by_cases hsmall : δ * lam < 1
  · rw [show {ω | eps ≤ skorokhodModulus3At (stepPathOfSeq (fun n ↦ S n ω) hlam) T δ} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      refine (skorokhodModulus3At_le le_rfl fun t₁ t t₂ h1 h2 _ hspan ↦ ?_).trans_lt heps
      let i := ⌊(t₁ : ℝ) * lam⌋₊; let j := ⌊(t : ℝ) * lam⌋₊; let k := ⌊(t₂ : ℝ) * lam⌋₊
      have hij : i ≤ j :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h1) hlam.le)
      have hjk : j ≤ k :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h2) hlam.le)
      have hki : k ≤ i + 1 := Nat.lt_succ_iff.mp
        ((Nat.floor_lt (mul_nonneg (NNReal.coe_nonneg t₂) hlam.le)).mpr (by
          have hi := Nat.lt_floor_add_one ((t₁ : ℝ) * lam)
          have := mul_le_mul_of_nonneg_right hspan hlam.le; push_cast; nlinarith))
      change min (dist (S j ω) (S i ω)) (dist (S k ω) (S j ω)) ≤ 0
      rcases (by omega : i = j ∨ j = k) with heq | heq <;> simp [heq], measureReal_empty]
    have hK_pos : 0 < (7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
        (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1)))) := by
      have hq1 : (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (neg_lt_zero.mpr (div_pos (sub_pos.mpr hα) (by linarith)))
      have h1q : 0 < 1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) := sub_pos.mpr hq1
      positivity
    have hδ_pow : 0 ≤ δ ^ (α - 1) := Real.rpow_nonneg hδ _
    positivity
  · push Not at hsmall
    obtain ⟨m, hm_ge, hm_le⟩ := exists_pow2_bounds_of_ge_one hsmall
    let Y : ℝ := max ((T : ℝ) * lam) ((2 ^ (m + 1) : ℕ) : ℝ)
    have hY_ge1 : 1 ≤ Y := by
      have : (2 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 ^ (m + 1) from Nat.le_self_pow (Nat.succ_ne_zero m) 2)
      exact (by linarith : (1 : ℝ) ≤ 2).trans (this.trans (le_max_right _ _))
    obtain ⟨N, hYN, hNY⟩ := exists_pow2_sandwiched hY_ge1
    have hmN : m + 1 ≤ N := by
      have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) :=
        (le_max_right _ _).trans (by exact_mod_cast hYN)
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by exact_mod_cast h1)
    let K : ℝ := (7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
      (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))
    have hstrict : ∀ eps' : ℝ, 0 < eps' →
        P.real {ω | eps' < skorokhodModulus3At (stepPathOfSeq (fun n ↦ S n ω) hlam) T δ} ≤
          ((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) * K) *
            C * (2 * ((T : ℝ) + 1) + 16 * δ) * δ ^ (α - 1) * eps' ^ (-(2 * r)) := by
      intro eps' heps'
      let B (q : ℕ) : Set Ω := {ω | ∃ i j k : Fin (2 ^ (m + 1) + 1), i ≤ j ∧ j ≤ k ∧
        eps' ≤ min (dist (S (q * 2 ^ m + j.1) ω) (S (q * 2 ^ m + i.1) ω))
          (dist (S (q * 2 ^ m + k.1) ω) (S (q * 2 ^ m + j.1) ω))}
      have hsub : {ω | eps' < skorokhodModulus3At (stepPathOfSeq (fun n ↦ S n ω) hlam) T δ} ⊆
          ⋃ q ∈ Finset.range (2 ^ (N - m)), B q := by
        intro ω hω; by_contra hnot
        simp only [mem_iUnion, exists_prop, not_exists, not_and, B] at hnot
        have hw_le := skorokhodModulus3At_stepPathOfSeq_le (fun n ↦ S n ω) hlam heps'.le hmN
          ((le_max_left ((T : ℝ) * lam) ((2 ^ (m + 1) : ℕ) : ℝ)).trans hYN) hm_ge
          fun q hq _ i j k hij hjk ↦ le_of_not_ge fun hge ↦
            hnot q (Finset.mem_range.mpr hq) ⟨i, j, k, hij, hjk, hge⟩
        rw [Set.mem_ofPred_eq] at hω; linarith
      have hB_le : ∀ q ∈ Finset.range (2 ^ (N - m)),
          P.real (B q) ≤ K * C * eps' ^ (-(2 * r)) * (((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam)) ^ α := by
        intro q _
        convert measureReal_threePointMax_metric_le
          (fun i : Fin (2 ^ (m + 1) + 1) ↦ S (q * 2 ^ m + i.1))
          hC hr hα (one_div_pos.mpr hlam) heps'
          (fun i j k hij hjk ↦ hInt _ _ _ (by omega) (by omega))
          (fun i j k hij hjk ↦ by
            let t₁ : ℝ≥0 := ⟨((q * 2 ^ m + i.1 : ℕ) : ℝ) / lam, by positivity⟩
            let t₂ : ℝ≥0 := ⟨((q * 2 ^ m + j.1 : ℕ) : ℝ) / lam, by positivity⟩
            let t₃ : ℝ≥0 := ⟨((q * 2 ^ m + k.1 : ℕ) : ℝ) / lam, by positivity⟩
            have hfl : ∀ n : ℕ, ⌊(((n : ℝ) / lam) : ℝ) * lam⌋₊ = n := fun n ↦ by
              rw [div_mul_cancel₀ _ hlam.ne', Nat.floor_natCast]
            have hspan_eq : (t₃ : ℝ) - (t₁ : ℝ) = (((k : ℝ) - (i : ℝ)) * (1 / lam)) := by
              change ((q * 2 ^ m + k.1 : ℕ) : ℝ) / lam - ((q * 2 ^ m + i.1 : ℕ) : ℝ) / lam = _
              push_cast; field_simp [hlam.ne']; ring
            have hm := hmoment t₁ t₂ t₃
              (NNReal.coe_le_coe.mp
                (div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hlam.le))
              (NNReal.coe_le_coe.mp
                (div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hlam.le))
            change ∫ ω, dist (S ⌊(((q * 2 ^ m + j.1 : ℕ) : ℝ) / lam) * lam⌋₊ ω)
                  (S ⌊(((q * 2 ^ m + i.1 : ℕ) : ℝ) / lam) * lam⌋₊ ω) ^ r *
                dist (S ⌊(((q * 2 ^ m + k.1 : ℕ) : ℝ) / lam) * lam⌋₊ ω)
                  (S ⌊(((q * 2 ^ m + j.1 : ℕ) : ℝ) / lam) * lam⌋₊ ω) ^ r ∂P ≤
              C * ((t₃ : ℝ) - (t₁ : ℝ)) ^ α at hm
            rwa [hfl, hfl, hfl, hspan_eq] at hm) using 2
        norm_cast
      have htot : P.real {ω | eps' < skorokhodModulus3At (stepPathOfSeq (fun n ↦ S n ω) hlam) T δ} ≤
          ((2 ^ (N - m) : ℕ) : ℝ) *
            (K * C * eps' ^ (-(2 * r)) * (((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam)) ^ α) := by
        have hun : P.real (⋃ q ∈ Finset.range (2 ^ (N - m)), B q) ≤
            ∑ q ∈ Finset.range (2 ^ (N - m)), P.real (B q) := by
          simp only [measureReal_def]
          rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
            (measure_biUnion_finset_le _ _)
        refine ((measureReal_mono hsub (measure_ne_top P _)).trans hun).trans ?_
        exact (Finset.sum_le_sum hB_le).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      have hm_le' : ((2 ^ m : ℕ) : ℝ) ≤ 4 * (δ * lam) := by simpa using hm_le
      have hm_div : ((2 ^ m : ℕ) : ℝ) / lam ≤ 4 * δ := (div_le_iff₀ hlam).mpr (by linarith)
      have hN_div : ((2 ^ N : ℕ) : ℝ) / lam ≤ 2 * ((T : ℝ) + 1) + 16 * δ := by
        rw [div_le_iff₀ hlam]
        have h2m1 : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 8 * (δ * lam) := by
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hY_le : Y ≤ ((T : ℝ) + 1) * lam + 8 * (δ * lam) := by
          refine max_le (by nlinarith [NNReal.coe_nonneg T]) ?_
          linarith [show (0 : ℝ) ≤ ((T : ℝ) + 1) * lam by positivity]
        linarith [show (2 : ℝ) ^ N = ((2 ^ N : ℕ) : ℝ) by norm_cast]
      have hNm_eq : ((2 ^ (N - m) : ℕ) : ℝ) * (((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam)) ^ α =
          (2 : ℝ) ^ α * (((2 ^ N : ℕ) : ℝ) / lam) * (((2 ^ m : ℕ) : ℝ) / lam) ^ (α - 1) := by
        have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam) = 2 * (((2 ^ m : ℕ) : ℝ) / lam) := by
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]; ring
        have h2 : ((2 ^ (N - m) : ℕ) : ℝ) =
            (((2 ^ N : ℕ) : ℝ) / lam) / (((2 ^ m : ℕ) : ℝ) / lam) := by
          symm; rw [div_div_div_cancel_right₀ hlam.ne', div_eq_iff h2m_pos.ne', ← Nat.cast_mul,
            ← pow_add]
          congr 2; omega
        have h3 : (((2 ^ m : ℕ) : ℝ) / lam) ^ α =
            (((2 ^ m : ℕ) : ℝ) / lam) * (((2 ^ m : ℕ) : ℝ) / lam) ^ (α - 1) := by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add (div_pos h2m_pos hlam), Real.rpow_one]
        rw [h1, h2, Real.mul_rpow zero_le_two (div_nonneg h2m_pos.le hlam.le), h3]
        field_simp [h2m_pos.ne', hlam.ne']
      have hpow4 : (((2 ^ m : ℕ) : ℝ) / lam) ^ (α - 1) ≤ (4 : ℝ) ^ (α - 1) * δ ^ (α - 1) := by
        rw [← Real.mul_rpow zero_le_four hδ]
        exact Real.rpow_le_rpow (by positivity) hm_div (sub_nonneg.mpr hα.le)
      refine htot.trans ?_
      calc ((2 ^ (N - m) : ℕ) : ℝ) *
            (K * C * eps' ^ (-(2 * r)) * (((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam)) ^ α)
          = K * C * eps' ^ (-(2 * r)) *
              (((2 ^ (N - m) : ℕ) : ℝ) * (((2 ^ (m + 1) : ℕ) : ℝ) * (1 / lam)) ^ α) := by ring
        _ = (2 : ℝ) ^ α * K * C * eps' ^ (-(2 * r)) *
              (((2 ^ N : ℕ) : ℝ) / lam) * (((2 ^ m : ℕ) : ℝ) / lam) ^ (α - 1) := by
            rw [hNm_eq]; ring
        _ ≤ (2 : ℝ) ^ α * K * C * eps' ^ (-(2 * r)) *
              (2 * ((T : ℝ) + 1) + 16 * δ) * ((4 : ℝ) ^ (α - 1) * δ ^ (α - 1)) := by
            have hK0 : 0 ≤ K := by
              have hq1 : (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
                  (neg_lt_zero.mpr (div_pos (sub_pos.mpr hα) (by linarith)))
              have h1q : 0 < 1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) := sub_pos.mpr hq1
              dsimp only [K]; positivity
            gcongr
        _ = ((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) * K) *
              C * (2 * ((T : ℝ) + 1) + 16 * δ) * δ ^ (α - 1) * eps' ^ (-(2 * r)) := by ring
    let epsSeq (n : ℕ) : ℝ := eps * (((n : ℝ) + 1) / ((n : ℝ) + 2))
    have hepsSeq_pos : ∀ n : ℕ, 0 < epsSeq n := fun n ↦ by dsimp only [epsSeq]; positivity
    have hepsSeq_lt : ∀ n : ℕ, epsSeq n < eps := fun n ↦ by
      dsimp only [epsSeq]
      have hdiv : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hlim_eps : Tendsto epsSeq atTop (𝓝 eps) := by
      have hdiv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by field_simp; ring
        rw [heq]
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa only [epsSeq, mul_one] using Filter.Tendsto.const_mul eps hdiv_tend
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ ((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) * K) *
          C * (2 * ((T : ℝ) + 1) + 16 * δ) * δ ^ (α - 1) * (epsSeq n) ^ (-(2 * r)))
        atTop
        (𝓝 (((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) * K) *
          C * (2 * ((T : ℝ) + 1) + 16 * δ) * δ ^ (α - 1) * eps ^ (-(2 * r)))) :=
      Filter.Tendsto.const_mul _
        (((Real.continuousAt_rpow_const _ _ (Or.inl heps.ne')).tendsto).comp hlim_eps)
    refine ge_of_tendsto' hlim_rhs fun n ↦ ?_
    refine (measureReal_mono (fun ω hω ↦ (hepsSeq_lt n).trans_le hω) (measure_ne_top P _)).trans
      (hstrict (epsSeq n) (hepsSeq_pos n))

private lemma dist_zero_le_skorokhodModulus3At_add {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) {T : ℝ≥0} {δ : ℝ} (h2δ : 2 * δ ≤ (T : ℝ)) {s : ℝ≥0}
    (hs : (s : ℝ) < 2 * δ) :
    dist (x s) (x 0) ≤ skorokhodModulus3At x T (3 * δ) +
      dist (x ⟨2 * δ, by linarith [NNReal.coe_nonneg s]⟩) (x 0) := by
  let t₂ : ℝ≥0 := ⟨2 * δ, by linarith [NNReal.coe_nonneg s]⟩
  have hs_le : s ≤ t₂ := NNReal.coe_le_coe.mp hs.le
  have ht₂T : t₂ ≤ T := NNReal.coe_le_coe.mp h2δ
  have hspan : (t₂ : ℝ) - (0 : ℝ≥0) ≤ 3 * δ := by
    change 2 * δ - 0 ≤ 3 * δ; linarith [NNReal.coe_nonneg s]
  have hm := min_dist_le_skorokhodModulus3At x (bot_le : (0 : ℝ≥0) ≤ s) hs_le ht₂T hspan
  change min (dist (x s) (x 0)) (dist (x t₂) (x s)) ≤ _ at hm
  rcases min_cases (dist (x s) (x 0)) (dist (x t₂) (x s)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · linarith [dist_nonneg (x := x t₂) (y := x 0)]
  · linarith [dist_triangle (x s) (x t₂) (x 0), dist_comm (x s) (x t₂)]

private lemma exists_gauge_chentsov_block
    {E : Type*} [PseudoMetricSpace E]
    {ι : Type*} {Ωi : ι → Type*} [∀ i, MeasurableSpace (Ωi i)]
    {Pi : ∀ i, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (Pi i)]
    {S : ∀ i, ℕ → Ωi i → E} {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {C r α : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hα : 1 < α)
    (hInt : ∀ i a b c, a ≤ b → b ≤ c →
      Integrable (fun ω ↦ dist (S i b ω) (S i a ω) ^ r * dist (S i c ω) (S i b ω) ^ r) (Pi i))
    (hmoment : ∀ (i : ι) (t₁ t₂ t₃ : ℝ≥0), t₁ ≤ t₂ → t₂ ≤ t₃ →
      ∫ ω, dist (S i ⌊(t₂ : ℝ) * lam i⌋₊ ω) (S i ⌊(t₁ : ℝ) * lam i⌋₊ ω) ^ r *
        dist (S i ⌊(t₃ : ℝ) * lam i⌋₊ ω) (S i ⌊(t₂ : ℝ) * lam i⌋₊ ω) ^ r ∂(Pi i) ≤
          C * ((t₃ : ℝ) - (t₁ : ℝ)) ^ α)
    (h0 : ∀ ε > 0, ∀ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ i,
      (Pi i).real {ω | ε ≤ dist (S i ⌊δ * lam i⌋₊ ω) (S i 0 ω)} ≤ η)
    (N k : ℕ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ δ > 0, ∀ i : ι,
      (Pi i).real {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt (stepPathOfSeq (fun n ↦ S i n ω) (hlam i)) T δ ≤
          1 / ((k : ℝ) + 1)} ≤ η₀ / (2 : ℝ) ^ (N + k + 2) := by
  let M : ℝ := 1 / (4 * ((k : ℝ) + 1))
  have hM : 0 < M := by positivity
  let halfEta : ℝ := η₀ / (2 : ℝ) ^ (N + k + 3)
  have hhalfEta : 0 < halfEta := by positivity
  let C₀ : ℝ := ((2 : ℝ) ^ α * (4 : ℝ) ^ (α - 1) *
      ((7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
        (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1)))))) *
    C * (2 * (((N : ℝ) + 1) + 1) + 16) * (M / 2) ^ (-(2 * r))
  have hC₀ : 0 ≤ C₀ := by
    have hq1 : (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.mpr (div_pos (sub_pos.mpr hα) (by linarith)))
    have h1q : 0 < 1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) := sub_pos.mpr hq1
    dsimp only [C₀]; positivity
  have htend : Tendsto (fun δ : ℝ ↦ C₀ * (3 * δ) ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0' : Tendsto (fun δ : ℝ ↦ C₀ * (3 * δ) ^ (α - 1)) (𝓝 0) (𝓝 0) := by
      have h3 : Tendsto (fun δ : ℝ ↦ 3 * δ) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, mul_zero] using
          Filter.Tendsto.const_mul (3 : ℝ) (tendsto_id (x := 𝓝 (0 : ℝ)))
      simpa only [Function.comp_apply, mul_zero, Real.zero_rpow (sub_ne_zero.mpr hα.ne')] using
        (tendsto_const_nhds (x := C₀)).mul
          (((Real.continuous_rpow_const (sub_nonneg.mpr hα.le)).tendsto 0).comp h3)
    exact h0'.mono_left nhdsWithin_le_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
    (htend.eventually (Iio_mem_nhds hhalfEta))).exists
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := h0 (M / 2) (half_pos hM) halfEta hhalfEta
  let δ : ℝ := min (1 / 8) (min δ₁ (δ₀ / 3))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hδ₁_pos (by positivity))
  have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have h3δ_le1 : 3 * δ ≤ 1 := by have := min_le_left (1 / 8 : ℝ) (min δ₁ (δ₀ / 3)); linarith
  have h2δ_Ioo : 2 * δ ∈ Set.Ioo 0 δ₀ :=
    ⟨by positivity, by
      have h1 : δ ≤ δ₀ / 3 := (min_le_right _ _).trans (min_le_right δ₁ (δ₀ / 3))
      linarith⟩
  refine ⟨δ, hδ_pos, fun i ↦ ?_⟩
  let W (ω : Ωi i) : SkorokhodSpace E := stepPathOfSeq (fun n ↦ S i n ω) (hlam i)
  have hsub : {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
      skorokhodStepModulusAt (W ω) T δ ≤ 1 / ((k : ℝ) + 1)} ⊆
      {ω | M / 2 ≤ skorokhodModulus3At (W ω) ((N : ℝ≥0) + 1) (3 * δ)} ∪
        {ω | M / 2 ≤ dist (S i ⌊(2 * δ) * lam i⌋₊ ω) (S i 0 ω)} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have h2δ_T : 2 * δ ≤ (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have h0_osc : ∀ s : ℝ≥0, (s : ℝ) < 2 * δ → dist (W ω s) (W ω 0) ≤ M := fun s hs ↦ by
      have hd := dist_zero_le_skorokhodModulus3At_add (W ω) h2δ_T hs
      have h2δ_val : W ω ⟨2 * δ, by linarith [NNReal.coe_nonneg s]⟩ =
          S i ⌊(2 * δ) * lam i⌋₊ ω := rfl
      rw [h2δ_val] at hd
      simp only [W, stepPathOfSeq_apply, NNReal.coe_zero, zero_mul, Nat.floor_zero] at hd ⊢
      linarith [hnot.1, hnot.2]
    obtain ⟨T, hT, hmod⟩ := exists_horizon_skorokhodStepModulusAt_le_of_skorokhodModulus3At
      (W ω) (N : ℝ≥0) hδ_pos hδ4 hM.le (hnot.1.le.trans (half_le_self hM.le)) h0_osc
    exact hω ⟨T, hT, hmod.trans_eq (by dsimp only [M]; field_simp)⟩
  have hm3 := measureReal_skorokhodModulus3At_stepPath_le (hlam i) hC hr hα
    (hInt i) (hmoment i) ((N : ℝ≥0) + 1) (by positivity : (0 : ℝ) ≤ 3 * δ) (half_pos hM)
  have hm3' : (Pi i).real {ω | M / 2 ≤ skorokhodModulus3At (W ω) ((N : ℝ≥0) + 1) (3 * δ)} ≤
      halfEta := by
    have hq1 : (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.mpr (div_pos (sub_pos.mpr hα) (by linarith)))
    have h1q : 0 < 1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))) := sub_pos.mpr hq1
    have hspan : 2 * ((((N : ℝ≥0) + 1 : ℝ≥0) : ℝ) + 1) + 16 * (3 * δ) ≤
        2 * (((N : ℝ) + 1) + 1) + 16 := by
      rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]; linarith
    have hmono : (3 * δ) ^ (α - 1) ≤ (3 * δ₁) ^ (α - 1) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) zero_le_three)
        (sub_nonneg.mpr hα.le)
    calc (Pi i).real {ω | M / 2 ≤ skorokhodModulus3At (W ω) ((N : ℝ≥0) + 1) (3 * δ)}
        ≤ 2 ^ α * 4 ^ (α - 1) *
            ((7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
              (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) *
            C * (2 * ((((N : ℝ≥0) + 1 : ℝ≥0) : ℝ) + 1) + 16 * (3 * δ)) *
            (3 * δ) ^ (α - 1) * (M / 2) ^ (-(2 * r)) := hm3
      _ ≤ 2 ^ α * 4 ^ (α - 1) *
            ((7 / (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) ^ (2 * r) /
              (1 - (2 : ℝ) ^ (-((α - 1) / (2 * r + 1))))) *
            C * (2 * (((N : ℝ) + 1) + 1) + 16) *
            (3 * δ₁) ^ (α - 1) * (M / 2) ^ (-(2 * r)) := by gcongr
      _ = C₀ * (3 * δ₁) ^ (α - 1) := by dsimp only [C₀]; ring
      _ ≤ halfEta := hδ₁_le.le
  have hm0 := hδ₀_le (2 * δ) h2δ_Ioo i
  have hunion := ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add hm3' hm0)
  refine hunion.trans_eq ?_
  dsimp only [halfEta]; rw [pow_succ]; ring

/-- **Chentsov's tightness theorem on `SkorokhodSpace E`**: let `E` be a compact metric Borel
space and let `(S_i)_{i ∈ ι}` be a family of discrete processes with jump scales `lam_i > 0`.
Suppose that:
1. There exist uniform constants `C ≥ 0`, `r > 0`, and `α > 1` such that for all `i ∈ ι` and all
   `0 ≤ t₁ ≤ t₂ ≤ t₃`,
   `∫ ω, dist (S i ⌊t₂ * lam i⌋ ω) (S i ⌊t₁ * lam i⌋ ω) ^ r *`
   `dist (S i ⌊t₃ * lam i⌋ ω) (S i ⌊t₂ * lam i⌋ ω) ^ r ∂(P i) ≤ C * (t₃ - t₁) ^ α`.
2. The processes are uniformly right-continuous in probability at `t = 0`: for every `ε > 0` and
   `η > 0`, there exists `δ₀ > 0` such that
   `(P i).real {ω | ε ≤ dist (S i ⌊δ * lam i⌋ ω) (S i 0 ω)} ≤ η` for all `δ ∈ (0, δ₀)` and `i ∈ ι`.

Then the family of pushforward laws of the step paths `stepPathOfSeq (fun n ↦ S i n ω) (hlam i)`
is tight (`IsTightMeasureSet`) on `SkorokhodSpace E`. -/
theorem isTightMeasureSet_stepPath_of_chentsov
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {S : ∀ i, ℕ → Ω i → E} (hS : ∀ i n, AEMeasurable (S i n) (P i))
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {C r α : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hα : 1 < α)
    (hmoment : ∀ (i : ι) (t₁ t₂ t₃ : ℝ≥0), t₁ ≤ t₂ → t₂ ≤ t₃ →
      ∫ ω, dist (S i ⌊(t₂ : ℝ) * lam i⌋₊ ω) (S i ⌊(t₁ : ℝ) * lam i⌋₊ ω) ^ r *
        dist (S i ⌊(t₃ : ℝ) * lam i⌋₊ ω) (S i ⌊(t₂ : ℝ) * lam i⌋₊ ω) ^ r ∂(P i) ≤
          C * ((t₃ : ℝ) - (t₁ : ℝ)) ^ α)
    (h0 : ∀ ε > 0, ∀ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ i,
      (P i).real {ω | ε ≤ dist (S i ⌊δ * lam i⌋₊ ω) (S i 0 ω)} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦
      (P i).map (fun ω ↦ stepPathOfSeq (fun n ↦ S i n ω) (hlam i))) := by
  have hR_ex : ∃ R : ℝ, 0 ≤ R ∧ ∀ x y : E, dist x y ≤ R := by
    by_cases hE : Nonempty E
    · rcases hE with ⟨x₀⟩
      have huniv_comp : IsCompact (Set.univ : Set E) := isCompact_univ
      obtain ⟨r₀, hr₀⟩ := huniv_comp.isBounded.subset_closedBall x₀
      have hbound : ∀ x y : E, dist x y ≤ r₀ + r₀ := fun x y ↦
        (dist_triangle_right x y x₀).trans
          (add_le_add (by simpa [Metric.mem_closedBall] using hr₀ (Set.mem_univ x))
            (by simpa [Metric.mem_closedBall] using hr₀ (Set.mem_univ y)))
      exact ⟨r₀ + r₀, dist_nonneg.trans (hbound x₀ x₀), hbound⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hE ⟨x⟩)⟩
  obtain ⟨R, hR0, hR⟩ := hR_ex
  have hInt : ∀ i a b c, a ≤ b → b ≤ c →
      Integrable (fun ω ↦ dist (S i b ω) (S i a ω) ^ r * dist (S i c ω) (S i b ω) ^ r) (P i) := by
    intro i a b c _ _
    have hm1 : AEMeasurable (fun ω ↦ dist (S i b ω) (S i a ω)) (P i) :=
      (hS i b).dist (hS i a)
    have hm2 : AEMeasurable (fun ω ↦ dist (S i c ω) (S i b ω)) (P i) :=
      (hS i c).dist (hS i b)
    refine Integrable.of_bound ((hm1.pow_const r).mul (hm2.pow_const r)).aestronglyMeasurable
      (R ^ r * R ^ r) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (dist_nonneg (x := S i b ω) (y := S i a ω)) r)
      (Real.rpow_nonneg (dist_nonneg (x := S i c ω) (y := S i b ω)) r))]
    exact mul_le_mul (Real.rpow_le_rpow dist_nonneg (hR _ _) hr.le)
      (Real.rpow_le_rpow dist_nonneg (hR _ _) hr.le)
      (Real.rpow_nonneg (dist_nonneg (x := S i c ω) (y := S i b ω)) r)
      (Real.rpow_nonneg hR0 r)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hη₀ : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  choose δ hδ_pos hδ_bound using fun p : ℕ × ℕ ↦
    exists_gauge_chentsov_block hlam hC hr hα hInt hmoment h0 p.1 p.2 hη₀
  let K_set : Set (SkorokhodSpace E) := {x : SkorokhodSpace E | ∀ N : ℕ,
    (∀ t ≤ (N : ℝ≥0), x t ∈ (Set.univ : Set E)) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt x T (δ (N, k)) ≤ 1 / ((k : ℝ) + 1)}
  have hK_cl : IsCompact (closure K_set) :=
    isCompact_closure_of_compact_eval_and_exists_stepModulus
      (fun _ ↦ Set.univ) (fun _ ↦ isCompact_univ) (fun N k ↦ δ (N, k)) (fun N k ↦ hδ_pos (N, k))
  refine ⟨closure K_set, hK_cl, ?_⟩
  rintro _ ⟨i, rfl⟩
  let W (ω : Ω i) : SkorokhodSpace E := stepPathOfSeq (fun n ↦ S i n ω) (hlam i)
  let S' (n : ℕ) (ω : Ω i) : E := (hS i n).mk (S i n) ω
  let W' (ω : Ω i) : SkorokhodSpace E := stepPathOfSeq (fun n ↦ S' n ω) (hlam i)
  have hW_ae : W =ᵐ[P i] W' := by
    have hall : ∀ᵐ ω ∂(P i), ∀ n : ℕ, S i n ω = S' n ω :=
      ae_all_iff.mpr fun n ↦ (hS i n).ae_eq_mk
    filter_upwards [hall] with ω hω
    ext t; simp [W, W', hω]
  have hW_meas : AEMeasurable W (P i) :=
    (measurable_stepPathOfSeq (fun n ↦ (hS i n).measurable_mk) (hlam i)).aemeasurable.congr
      hW_ae.symm
  let Bad (p : ℕ × ℕ) : Set (Ω i) := {ω | ¬ ∃ T ∈ Set.Icc (p.1 : ℝ≥0) ((p.1 : ℝ≥0) + 1),
    skorokhodStepModulusAt (W ω) T (δ p) ≤ 1 / ((p.2 : ℝ) + 1)}
  have hcompl_sub : W ⁻¹' K_setᶜ ⊆ ⋃ p : ℕ × ℕ, Bad p := by
    intro ω hω; simp only [mem_preimage, mem_compl_iff, K_set, mem_ofPred_eq, mem_univ,
      implies_true, true_and, not_forall] at hω
    rcases hω with ⟨N, k, hNk⟩; exact mem_iUnion.mpr ⟨(N, k), hNk⟩
  have hsum_geom : Summable (fun p : ℕ × ℕ ↦ η.toReal / (2 : ℝ) ^ (p.1 + p.2 + 2)) := by
    have h1 : Summable (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hprod := h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine (hprod.mul_left (η.toReal / 4)).congr fun p ↦ ?_
    rw [pow_add, pow_add]; simp only [one_div, inv_pow]; field_simp; norm_num
  have hsum_val : ∑' p : ℕ × ℕ, η.toReal / (2 : ℝ) ^ (p.1 + p.2 + 2) = η.toReal := by
    have h1 : Summable (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hprod := h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have heq : (fun p : ℕ × ℕ ↦ η.toReal / (2 : ℝ) ^ (p.1 + p.2 + 2)) =
        fun p : ℕ × ℕ ↦ (η.toReal / 4) * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) :=
      funext fun p ↦ by rw [pow_add, pow_add]; simp only [one_div, inv_pow]; field_simp; norm_num
    rw [heq, tsum_mul_left, ← h1.tsum_mul_tsum h1 hprod,
      tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    ring
  calc ((P i).map W) (closure K_set)ᶜ
      = (P i) (W ⁻¹' (closure K_set)ᶜ) :=
        Measure.map_apply_of_aemeasurable hW_meas hK_cl.isClosed.measurableSet.compl
    _ ≤ (P i) (W ⁻¹' K_setᶜ) :=
        measure_mono (Set.preimage_mono (compl_subset_compl.mpr subset_closure))
    _ ≤ (P i) (⋃ p : ℕ × ℕ, Bad p) := measure_mono hcompl_sub
    _ ≤ ∑' p : ℕ × ℕ, (P i) (Bad p) := measure_iUnion_le Bad
    _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (η.toReal / (2 : ℝ) ^ (p.1 + p.2 + 2)) := by
        refine _root_.tsum_le_tsum fun p ↦ ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hδ_bound p i)
    _ = ENNReal.ofReal (∑' p : ℕ × ℕ, η.toReal / (2 : ℝ) ^ (p.1 + p.2 + 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by positivity) hsum_geom).symm
    _ = ENNReal.ofReal η.toReal := by rw [hsum_val]
    _ = η := ENNReal.ofReal_toReal hη_top

end ChentsovTightness

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: there exists a compact subset `K ⊆ SkorokhodSpace ℝ` containing both
the zero path `0` and a discontinuous jump path. -/
theorem exists_isCompact_skorokhodSpace_nontrivial :
    ∃ K : Set (SkorokhodSpace ℝ), IsCompact K ∧ (0 : SkorokhodSpace ℝ) ∈ K ∧
      ∃ x ∈ K, x ≠ 0 ∧ ∃ t : ℝ≥0, ¬ ContinuousAt x t := by
  let x₁ : SkorokhodSpace ℝ :=
    stepPathOfSeq (fun n ↦ if n = 0 then (0 : ℝ) else 1) zero_lt_one
  let K : Set (SkorokhodSpace ℝ) := (fun c : ℝ ↦ c • x₁) '' Set.Icc 0 1
  have hcont : Continuous (fun c : ℝ ↦ c • x₁) := by
    rw [continuous_iff_continuousAt]; intro c₀
    refine tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds c₀ hε] with c hc t _
    change dist (c * x₁ t) (c₀ * x₁ t) < ε
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    have hx1_abs : |x₁ t| ≤ 1 := by
      dsimp only [x₁]; rw [stepPathOfSeq_apply]; split_ifs <;> norm_num
    have hcc₀ : |c - c₀| < ε := by simpa [Real.dist_eq] using hc
    nlinarith [abs_nonneg (c - c₀)]
  have h0_mem : (0 : SkorokhodSpace ℝ) ∈ K :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by ext t; simp⟩
  have hx1_mem : x₁ ∈ K :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by ext t; simp⟩
  have hx1_ne : x₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : SkorokhodSpace ℝ ↦ f 1) h
    simp [x₁] at h1
  refine ⟨K, isCompact_Icc.image hcont, h0_mem, x₁, hx1_mem, hx1_ne, 1, fun hc ↦ ?_⟩
  rcases Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, hδ_lt⟩
  let d : ℝ := min (δ / 2) (1 / 2)
  have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  let s : ℝ≥0 := ⟨1 - d, by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩
  have hdist_s : dist s 1 < δ := by
    rw [NNReal.dist_eq]; change |(1 - d) - 1| < δ
    rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hs0 : x₁ s = 0 := by
    have hfl : ⌊(s : ℝ) * 1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by change (1 - d) * 1 < 1; linarith)
    simpa [x₁] using hfl
  have h1 : x₁ 1 = 1 := by simp [x₁]
  have hval := hδ_lt hdist_s
  rw [hs0, h1, Real.dist_eq] at hval; norm_num at hval

/-- **Sharpness witness**: the sequence of step paths $x_n(t) = \mathbf{1}_{[1/(n+2), \infty)}(t)$
with jumps of size $1$ at $t_n = 1/(n+2) \downarrow 0$ has Dirac laws that are NOT tight on
`SkorokhodSpace ℝ`. -/
theorem not_isTightMeasureSet_skorokhodSpace_rapid_jumps :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦ Measure.dirac
      (stepPathOfSeq (fun k ↦ if k = 0 then (0 : ℝ) else 1)
        (by positivity : (0 : ℝ) < (n : ℝ) + 2))) := by
  intro htight
  let x : ℕ → SkorokhodSpace ℝ := fun n ↦
    stepPathOfSeq (fun k ↦ if k = 0 then (0 : ℝ) else 1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK_comp, hK_meas⟩ := htight (1 / 2) (by norm_num)
  have hx_mem : ∀ n : ℕ, x n ∈ K := fun n ↦ by
    by_contra hnot
    have hdir := hK_meas (Measure.dirac (x n)) ⟨n, rfl⟩
    rw [Measure.dirac_apply' _ hK_comp.measurableSet.compl, indicator_of_mem hnot] at hdir
    norm_num at hdir
  obtain ⟨f, _, φ, hφ_mono, hf_tend⟩ := hK_comp.isSeqCompact hx_mem
  have hf0 : f 0 = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := (tendsto_iff_forall_skorokhodCostAt.mp hf_tend 1 ε hε).exists
    rcases hk with ⟨γ, hγ⟩
    rw [skorokhodCostAt_lt_iff] at hγ
    have hγ0 : γ 0 = 0 := γ.map_bot
    have hd := (dist_le_distSupAt f (x (φ k)) γ (zero_le_one : (0 : ℝ≥0) ≤ 1)).trans hγ.2.le
    have hx0 : x (φ k) 0 = 0 := by simp [x]
    rwa [hγ0, hx0] at hd
  have hf_right : ∀ t : ℝ≥0, 0 < t → t ≤ 1 / 2 → dist (f t) 1 ≤ 2 * (t : ℝ) := by
    intro t ht0 ht2
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) ((t : ℝ) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (NNReal.coe_pos.mpr ht0))
    obtain ⟨k, hk1, hk2⟩ := (((tendsto_iff_forall_skorokhodCostAt.mp hf_tend 2 δ hδ).and
      (hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop (⌊2 / (t : ℝ)⌋₊ + 2))))).exists
    rcases hk1 with ⟨γ, hγ⟩
    rw [skorokhodCostAt_lt_iff] at hγ
    let u : ℝ≥0 := γ.symm t
    have hu_le2 : u ≤ 2 := by
      by_contra! hgt
      have hγ2_lt : γ 2 < t := by simpa [u] using γ.lt_iff_lt.mpr hgt
      have hdist2 : |(γ 2 : ℝ) - (2 : ℝ)| < δ :=
        (abs_coe_sub_le_timeDistortion γ (le_rfl : (2 : ℝ≥0) ≤ (2 : ℝ≥0))).trans_lt hγ.1
      have ht_coe : (t : ℝ) ≤ 1 / 2 := ht2
      have hγ2_coe : (γ 2 : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hγ2_lt
      have hδ_coe : δ ≤ (t : ℝ) / 2 := min_le_right _ _
      linarith [(abs_le.mp hdist2.le).1]
    have hγu_dist : |(t : ℝ) - (u : ℝ)| < δ := by
      have h1 := (abs_coe_sub_le_timeDistortion γ hu_le2).trans_lt hγ.1
      simpa [u] using h1
    have hu_ge : (t : ℝ) / 2 ≤ (u : ℝ) := by
      have hδ_coe : δ ≤ (t : ℝ) / 2 := min_le_right _ _
      linarith [(abs_le.mp hγu_dist.le).2]
    have hfl_pos : ⌊(u : ℝ) * ((φ k : ℝ) + 2)⌋₊ ≠ 0 := by
      refine (Nat.floor_pos.mpr ?_).ne'
      have hk_gt : ((⌊2 / (t : ℝ)⌋₊ + 2 : ℕ) : ℝ) < (φ k : ℝ) := Nat.cast_lt.mpr hk2
      have h2t : 2 / (t : ℝ) < ((φ k : ℝ) + 2) := by
        have := Nat.lt_floor_add_one (2 / (t : ℝ)); push_cast at hk_gt; linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
      have hmul := (div_lt_iff₀ ht_pos).mp h2t
      nlinarith
    have hx_val : x (φ k) u = 1 := by simp [x, hfl_pos]
    have hd := (dist_le_distSupAt f (x (φ k)) γ hu_le2).trans hγ.2.le
    have hγu_eq : γ u = t := γ.apply_symm_apply t
    rw [hγu_eq, hx_val] at hd
    have hδ_eps : δ ≤ ε := (min_le_left _ _).trans (half_lt_self hε).le
    linarith [show (0 : ℝ) ≤ 2 * (t : ℝ) by positivity]
  have hlim1 : Tendsto (fun t : ℝ≥0 ↦ dist (f t) 1) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))] with t ht1 ht2
        exact hf_right t ht1 ht2.le)
      (by
        simpa only [mul_zero, NNReal.coe_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((NNReal.continuous_coe.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0)))))
  have hlim0 : Tendsto (fun t : ℝ≥0 ↦ dist (f t) 1) (𝓝[>] 0) (𝓝 1) := by
    have h := ((f.isRightContinuous 0).tendsto.dist (tendsto_const_nhds (x := (1 : ℝ))))
    rwa [hf0, Real.dist_eq, zero_sub, abs_neg, abs_one] at h
  exact zero_ne_one (tendsto_nhds_unique hlim1 hlim0)

end Witnesses

end ProbabilityTheory.SkorokhodSpace
