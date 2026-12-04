module

public import PaperLib.Statistics.Survival.LTRC.IPCWUStat

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi

/-!
# Consistency and Product-Weight Asymptotics for IPCW LTRC $U$-Statistics

First-order linearization perturbation bounds, $L^1$ weak law of large numbers for
`orderedUStatistic`, consistency in probability of marked and unmarked IPCW LTRC $U$-statistics
(`ProbabilityTheory.ltrc_marked_ipcw_ustat_consistency`,
`ProbabilityTheory.ltrc_ipcw_ustat_consistency`), and joint Kaplan–Meier / Lynden–Bell product
weight asymptotic linear representation (`ProbabilityTheory.ltrc_productWeight_pl_asymptotics`).
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section IPCWConsistency

/-- Kernel support restriction to `s : Set ℝ` when `h` vanishes outside `s^{r + 1}`. -/
theorem ltrcMarkedIPCWKernel_eq_restrict_support {Ω β : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (W : ℝ → ℝ)
    {h : (Fin (r + 1) → ℝ × β) → ℝ} (s : Set ℝ) [DecidablePred (· ∈ s)]
    (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ s) → h u = 0)
    (z : Fin (r + 1) → Ω) :
    ltrcMarkedIPCWKernel L T δ M W h z =
      ltrcMarkedIPCWKernel L T (fun ω ↦ δ ω && decide (T ω ∈ s)) M W h z := by
  by_cases hs : ∀ i : Fin (r + 1), T (z i) ∈ s
  · simp only [ltrcMarkedIPCWKernel_def]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hs i]
  · push Not at hs
    have hz_lhs : h (fun i ↦ (T (z i), M (z i))) = 0 := hh_supp _ hs
    simp [hz_lhs]

private lemma fin_prod_le_prod :
    ∀ (m : ℕ) (f g : Fin m → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      ∏ i, f i ≤ ∏ i, g i
  | 0, _, _, _, _ => by simp
  | k + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0)
      (fin_prod_le_prod k (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ hf i.succ) (fun i ↦ hfg i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf i.succ) ((hf 0).trans (hfg 0))

/-- Pointwise first-order linearization bound on `ltrcMarkedIPCWKernel` when
`What x - W x = avgEta x + remW x` on `[a, τ]`. -/
theorem abs_ltrcMarkedIPCWKernel_sub_linear_le {Ω β : Type*} {r : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W What avgEta remW : ℝ → ℝ}
    {a τ cW ε_W ε_eta ε_rem : ℝ}
    (hcW : 0 < cW) (hεW0 : 0 ≤ ε_W) (hεW_half : ε_W ≤ cW / 2)
    (hεeta0 : 0 ≤ ε_eta) (hεrem0 : 0 ≤ ε_rem)
    (hsupp : ∀ ω, δ ω = true → L ω < T ω → T ω ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (hWhat_err : ∀ x ∈ Set.Icc a τ, |What x - W x| ≤ ε_W)
    (hWhat_split : ∀ x ∈ Set.Icc a τ, What x - W x = avgEta x + remW x)
    (heta_bd : ∀ x ∈ Set.Icc a τ, |avgEta x| ≤ ε_eta)
    (hrem_bd : ∀ x ∈ Set.Icc a τ, |remW x| ≤ ε_rem)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) :
    |ltrcMarkedIPCWKernel L T δ M What h z -
        ltrcMarkedIPCWKernel L T δ M W h z +
        ∑ j : Fin (r + 1),
          ltrcMarkedIPCWKernel L T δ M W h z * (avgEta (T (z j)) / W (T (z j)))| ≤
      ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) z *
        ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
         (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r *
           (2 * cW⁻¹ ^ 2 * ε_W) ^ 2) := by
  simp only [ltrcMarkedIPCWKernel_def, inv_one]
  by_cases hall : ∀ i : Fin (r + 1), δ (z i) = true ∧ L (z i) < T (z i)
  · have hprod1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
    rw [hprod1, mul_one]
    let a' : Fin (r + 1) → ℝ := fun i ↦ (W (T (z i)))⁻¹
    let b' : Fin (r + 1) → ℝ := fun i ↦ (What (T (z i)))⁻¹
    have hpa : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) = ∏ i, a' i :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    have hpb : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (What (T (z i)))⁻¹ else 0) = ∏ i, b' i :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    rw [hpa, hpb]
    have hpull :
        h (fun i ↦ (T (z i), M (z i))) * ∏ i, b' i -
          h (fun i ↦ (T (z i), M (z i))) * ∏ i, a' i +
          ∑ j : Fin (r + 1),
            (h (fun i ↦ (T (z i), M (z i))) * ∏ i, a' i) * (avgEta (T (z j)) / W (T (z j))) =
        h (fun i ↦ (T (z i), M (z i))) *
          ((∏ i, b' i - ∏ i, a' i -
              ∑ j : Fin (r + 1), (∏ i : Fin r, a' (j.succAbove i)) * (b' j - a' j)) +
            ∑ j : Fin (r + 1),
              ((∏ i : Fin r, a' (j.succAbove i)) * (b' j - a' j) +
                (∏ i, a' i) * (avgEta (T (z j)) / W (T (z j))))) := by
      simp_rw [Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum]
      ring
    rw [hpull, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin (r + 1),
          |(∏ i : Fin r, a' (j.succAbove i)) * (b' j - a' j) +
            (∏ i, a' i) * (avgEta (T (z j)) / W (T (z j)))| ≤
          (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) := fun j ↦ by
        have hmem := hsupp _ (hall j).1 (hall j).2
        have hWpos : 0 < W (T (z j)) := hcW.trans_le (hw_lb _ hmem)
        have hWhat_lb : cW / 2 ≤ What (T (z j)) := by
          linarith [hw_lb _ hmem, (abs_le.mp (hWhat_err _ hmem)).1]
        have hWhat_pos : 0 < What (T (z j)) := (half_pos hcW).trans_le hWhat_lb
        have hWne : W (T (z j)) ≠ 0 := hWpos.ne'
        have hWhat_ne : What (T (z j)) ≠ 0 := hWhat_pos.ne'
        have hcWne : cW ≠ 0 := hcW.ne'
        have hprod_j : ∏ i : Fin (r + 1), a' i = a' j * ∏ i : Fin r, a' (j.succAbove i) :=
          Fin.prod_univ_succAbove a' j
        have hident :
            (∏ i : Fin r, a' (j.succAbove i)) * (b' j - a' j) +
              (∏ i, a' i) * (avgEta (T (z j)) / W (T (z j))) =
            (∏ i, a' i) *
              ((avgEta (T (z j)) * (What (T (z j)) - W (T (z j))) -
                  remW (T (z j)) * W (T (z j))) /
                (What (T (z j)) * W (T (z j)))) := by
          dsimp only [a', b']
          rw [hprod_j]
          dsimp only [a']
          field_simp
          rw [sub_eq_iff_eq_add.mp (hWhat_split _ hmem)]
          ring
        rw [hident, abs_mul, Finset.abs_prod]
        have hp_le : (∏ i : Fin (r + 1), |a' i|) ≤ (cW⁻¹) ^ (r + 1) := by
          have hle : (∏ i : Fin (r + 1), |a' i|) ≤ ∏ _ : Fin (r + 1), cW⁻¹ := by
            refine fin_prod_le_prod (r + 1) _ _ (fun _ ↦ abs_nonneg _) fun i ↦ ?_
            have hmi := hsupp _ (hall i).1 (hall i).2
            have hWi : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ hmi)
            dsimp only [a']
            rw [abs_of_nonneg (inv_nonneg.mpr hWi.le)]
            exact inv_anti₀ hcW (hw_lb _ hmi)
          simpa using hle
        have hden : cW ^ 2 / 2 ≤ What (T (z j)) * W (T (z j)) := by
          calc cW ^ 2 / 2 = (cW / 2) * cW := by ring
            _ ≤ What (T (z j)) * W (T (z j)) :=
              mul_le_mul hWhat_lb (hw_lb _ hmem) hcW.le hWhat_pos.le
        have hnum : |avgEta (T (z j)) * (What (T (z j)) - W (T (z j))) -
            remW (T (z j)) * W (T (z j))| ≤
            ε_eta * ε_W + ε_rem * W (T (z j)) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hWpos]
          exact add_le_add
            (mul_le_mul (heta_bd _ hmem) (hWhat_err _ hmem) (abs_nonneg _) hεeta0)
            (mul_le_mul_of_nonneg_right (hrem_bd _ hmem) hWpos.le)
        have hfrac : |(avgEta (T (z j)) * (What (T (z j)) - W (T (z j))) -
            remW (T (z j)) * W (T (z j))) / (What (T (z j)) * W (T (z j)))| ≤
            2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem := by
          rw [abs_div, abs_of_pos (mul_pos hWhat_pos hWpos)]
          calc |avgEta (T (z j)) * (What (T (z j)) - W (T (z j))) -
                remW (T (z j)) * W (T (z j))| / (What (T (z j)) * W (T (z j)))
              ≤ (ε_eta * ε_W + ε_rem * W (T (z j))) / (What (T (z j)) * W (T (z j))) :=
                div_le_div_of_nonneg_right hnum (mul_pos hWhat_pos hWpos).le
            _ = (ε_eta * ε_W) / (What (T (z j)) * W (T (z j))) +
                  ε_rem / What (T (z j)) := by
                field_simp
            _ ≤ (ε_eta * ε_W) / (cW ^ 2 / 2) + ε_rem / (cW / 2) :=
                add_le_add
                  (div_le_div₀ (mul_nonneg hεeta0 hεW0) le_rfl (by positivity) hden)
                  (div_le_div₀ hεrem0 le_rfl (half_pos hcW) hWhat_lb)
            _ = 2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem := by
                field_simp
        exact mul_le_mul hp_le hfrac (abs_nonneg _) (by positivity)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      push_cast; ring
    · refine abs_prod_sub_prod_sub_sum_le r a' b' (max cW⁻¹ 1) (2 * cW⁻¹ ^ 2 * ε_W)
        (le_max_right cW⁻¹ 1) (by positivity) (fun i ↦ ?_) (fun i ↦ ?_)
      · have hmem := hsupp _ (hall i).1 (hall i).2
        have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ hmem)
        dsimp only [a']
        rw [abs_of_nonneg (inv_nonneg.mpr hWpos.le)]
        exact (inv_anti₀ hcW (hw_lb _ hmem)).trans (le_max_left cW⁻¹ 1)
      · have hmem := hsupp _ (hall i).1 (hall i).2
        have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ hmem)
        have hWhat_lb : cW / 2 ≤ What (T (z i)) := by
          linarith [hw_lb _ hmem, (abs_le.mp (hWhat_err _ hmem)).1]
        have hWhat_pos : 0 < What (T (z i)) := (half_pos hcW).trans_le hWhat_lb
        have hcWne : cW ≠ 0 := hcW.ne'
        have hinv_eq : (What (T (z i)))⁻¹ - (W (T (z i)))⁻¹ =
            -(What (T (z i)) - W (T (z i))) / (What (T (z i)) * W (T (z i))) := by
          rw [inv_sub_inv hWhat_pos.ne' hWpos.ne']; ring
        dsimp only [a', b']
        rw [hinv_eq, abs_div, abs_neg, abs_of_pos (mul_pos hWhat_pos hWpos)]
        have hden : cW ^ 2 / 2 ≤ What (T (z i)) * W (T (z i)) := by
          calc cW ^ 2 / 2 = (cW / 2) * cW := by ring
            _ ≤ What (T (z i)) * W (T (z i)) :=
              mul_le_mul hWhat_lb (hw_lb _ hmem) hcW.le hWhat_pos.le
        calc |What (T (z i)) - W (T (z i))| / (What (T (z i)) * W (T (z i)))
            ≤ ε_W / (cW ^ 2 / 2) :=
              div_le_div₀ hεW0 (hWhat_err _ hmem) (by positivity) hden
          _ = 2 * cW⁻¹ ^ 2 * ε_W := by field_simp
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnot : ¬ (δ (z i₀) = true ∧ L (z i₀) < T (z i₀)) :=
      fun h ↦ absurd h.2 (hi₀ h.1).not_gt
    have hz1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (What (T (z i)))⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    have hz2 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    have hz3 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    simp [hz1, hz2, hz3]

/-- Deterministic first-order linearization bound for `ltrcMarkedIPCWUStatistic`. -/
theorem abs_ltrcMarkedIPCWUStatistic_sub_linear_le {Ω β : Type*} {r n : ℕ} (hrn : r + 1 ≤ n)
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W : ℝ → ℝ} {What : (Fin n → Ω) → ℝ → ℝ}
    {avgEta remW : ℝ → ℝ} {a τ cW ε_W ε_eta ε_rem : ℝ}
    (hcW : 0 < cW) (hεW0 : 0 ≤ ε_W) (hεW_half : ε_W ≤ cW / 2)
    (hεeta0 : 0 ≤ ε_eta) (hεrem0 : 0 ≤ ε_rem)
    (hsupp : ∀ ω, δ ω = true → L ω < T ω → T ω ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω)
    (hWhat_err : ∀ x ∈ Set.Icc a τ, |What z x - W x| ≤ ε_W)
    (hWhat_split : ∀ x ∈ Set.Icc a τ, What z x - W x = avgEta x + remW x)
    (heta_bd : ∀ x ∈ Set.Icc a τ, |avgEta x| ≤ ε_eta)
    (hrem_bd : ∀ x ∈ Set.Icc a τ, |remW x| ≤ ε_rem) :
    |ltrcMarkedIPCWUStatistic L T δ M What h z -
        orderedUStatistic (ltrcMarkedIPCWKernel L T δ M W h) z +
        ∑ j : Fin (r + 1), orderedUStatistic
          (fun y ↦ ltrcMarkedIPCWKernel L T δ M W h y * (avgEta (T (y j)) / W (T (y j)))) z| ≤
      orderedUStatistic (ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|)) z *
        ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
         (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r *
           (2 * cW⁻¹ ^ 2 * ε_W) ^ 2) := by
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  let N : ℝ := (Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq :
      (∑ j : Fin (r + 1), orderedUStatistic
          (fun y ↦ ltrcMarkedIPCWKernel L T δ M W h y * (avgEta (T (y j)) / W (T (y j)))) z) =
      N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
        ∑ j : Fin (r + 1),
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
            (avgEta (T (z (e j))) / W (T (z (e j)))) := by
    simp_rw [orderedUStatistic_def, smul_eq_mul, Function.comp_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [ltrcMarkedIPCWUStatistic_def, orderedUStatistic_def, orderedUStatistic_def,
    orderedUStatistic_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsum_eq]
  have hcomb :
      N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n, ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
        N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n, ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) +
        N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n, ∑ j : Fin (r + 1),
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
            (avgEta (T (z (e j))) / W (T (z (e j)))) =
      N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
        (ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) +
          ∑ j : Fin (r + 1),
            ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
              (avgEta (T (z (e j))) / W (T (z (e j))))) := by
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hcomb, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  let Cfac : ℝ :=
    (r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
    (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W) ^ 2
  calc N⁻¹ * |∑ e : Fin (r + 1) ↪ Fin n,
        (ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) +
          ∑ j : Fin (r + 1),
            ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
              (avgEta (T (z (e j))) / W (T (z (e j)))))|
      ≤ N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          |ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
            ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) +
            ∑ j : Fin (r + 1),
              ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
                (avgEta (T (z (e j))) / W (T (z (e j))))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) (z ∘ e) * Cfac :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
          abs_ltrcMarkedIPCWKernel_sub_linear_le hcW hεW0 hεW_half hεeta0 hεrem0
            hsupp hw_lb hWhat_err hWhat_split heta_bd hrem_bd h (z ∘ e))
          (inv_nonneg.mpr hNpos.le)
    _ = (N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) (z ∘ e)) * Cfac := by
        rw [← Finset.sum_mul]; ring

private lemma pow_two_mul_descFactorial_ge :
    ∀ (m n : ℕ), 2 * m ≤ n → n ^ m ≤ 2 ^ m * Nat.descFactorial n m
  | 0, _, _ => by simp
  | m + 1, n, hmn => by
    have ih := pow_two_mul_descFactorial_ge m n (by omega)
    have h1 : n ≤ 2 * (n - m) := by omega
    rw [Nat.descFactorial_succ, pow_succ', pow_succ']
    calc n * n ^ m ≤ (2 * (n - m)) * (2 ^ m * Nat.descFactorial n m) :=
          Nat.mul_le_mul h1 ih
      _ = 2 * 2 ^ m * ((n - m) * Nat.descFactorial n m) := by ring

private lemma indepFun_comp_emb_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ] (e₁ : ι₁ ↪ κ) (e₂ : ι₂ ↪ κ)
    {f₁ : (ι₁ → Ω) → ℝ} {f₂ : (ι₂ → Ω) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) :
    (fun x : κ → Ω ↦ f₁ (x ∘ e₁)) ⟂ᵢ[Measure.pi fun _ : κ ↦ P]
      (fun x : κ → Ω ↦ f₂ (x ∘ e₂)) := by
  have hind := (iIndepFun_pi (μ := fun _ : κ ↦ P) (X := fun _ (a : Ω) ↦ a)
    (fun _ ↦ aemeasurable_id)).indepFun_finset
    (Finset.univ.image e₁) (Finset.univ.image e₂) hdisj (fun _ ↦ measurable_pi_apply _)
  exact hind.comp
    (hf₁.comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply ⟨e₁ i, Finset.mem_image_of_mem e₁ (Finset.mem_univ i)⟩))
    (hf₂.comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply ⟨e₂ i, Finset.mem_image_of_mem e₂ (Finset.mem_univ i)⟩))

/-- Weak Law of Large Numbers for `orderedUStatistic` under $L^1$ integrability (for any
measurable, not necessarily symmetric or $L^2$, kernel). -/
theorem tendsto_measureReal_abs_orderedUStatistic_sub_ge_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r : ℕ} {K : (Fin (r + 1) → Ω) → ℝ} (hK_meas : Measurable K)
    (hK_int : Integrable K (Measure.pi fun _ : Fin (r + 1) ↦ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |orderedUStatistic K z -
          ∫ y : Fin (r + 1) → Ω, K y ∂(Measure.pi fun _ : Fin (r + 1) ↦ P)|})
      atTop (𝓝 0) := by
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let θ : ℝ := ∫ y : Fin (r + 1) → Ω, K y ∂πP
  rw [Metric.tendsto_atTop]
  intro δ₀ hδ₀
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let K_M : ℕ → (Fin (r + 1) → Ω) → ℝ := fun M y ↦ if |K y| ≤ (M : ℝ) then K y else 0
  have hKM_meas : ∀ M : ℕ, Measurable (K_M M) := fun M ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hK_meas) measurable_const)
      hK_meas measurable_const
  have hKM_bd : ∀ (M : ℕ) (y : Fin (r + 1) → Ω), |K_M M y| ≤ (M : ℝ) := fun M y ↦ by
    dsimp only [K_M]
    split_ifs with h
    · exact h
    · rw [abs_zero]; exact Nat.cast_nonneg M
  have hdiff_meas : ∀ M : ℕ, Measurable (fun y : Fin (r + 1) → Ω ↦ |K y - K_M M y|) := fun M ↦
    continuous_abs.measurable.comp (hK_meas.sub (hKM_meas M))
  have hdiff_bound : ∀ (M : ℕ) (y : Fin (r + 1) → Ω),
      ‖|K y - K_M M y|‖ ≤ |K y| := fun M y ↦ by
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [K_M]
    split_ifs <;> simp
  have hdiff_lim : ∀ y : Fin (r + 1) → Ω,
      Tendsto (fun M : ℕ ↦ |K y - K_M M y|) atTop (𝓝 0) := fun y ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |K y|
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
    have hle : |K y| ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
    simp [K_M, hle]
  have htend_int :
      Tendsto (fun M : ℕ ↦ ∫ y : Fin (r + 1) → Ω, |K y - K_M M y| ∂πP) atTop (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ := πP)
      (fun y ↦ |K y|) (.of_forall fun M ↦ (hdiff_meas M).aestronglyMeasurable)
      (.of_forall fun M ↦ .of_forall fun y ↦ hdiff_bound M y)
      hK_int.abs (.of_forall hdiff_lim)
    simpa only [integral_zero] using hlim
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend_int) ((ε / 3) * (δ / 2)) (by positivity)
  have hM_int : ∫ y : Fin (r + 1) → Ω, |K y - K_M M y| ∂πP ≤ (ε / 3) * (δ / 2) := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
    exact h0.le
  have hKM_int : Integrable (K_M M) πP :=
    Integrable.of_bound (hKM_meas M).aestronglyMeasurable (M : ℝ)
      (.of_forall fun y ↦ Real.norm_eq_abs _ ▸ hKM_bd M y)
  have hKM_mem2 : MemLp (K_M M) 2 πP :=
    memLp_of_bounded (a := -(M : ℝ)) (b := (M : ℝ))
      (.of_forall fun y ↦ abs_le.mp (hKM_bd M y)) (hKM_meas M).aestronglyMeasurable 2
  have hmean_diff : |∫ y, K_M M y ∂πP - θ| ≤ (ε / 3) * (δ / 2) := by
    rw [← integral_sub hKM_int hK_int]
    calc |∫ y, (K_M M y - K y) ∂πP|
        ≤ ∫ y, |K_M M y - K y| ∂πP := abs_integral_le_integral_abs
      _ = ∫ y, |K y - K_M M y| ∂πP := integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
      _ ≤ (ε / 3) * (δ / 2) := hM_int
  have hmean_lt : |∫ y, K_M M y ∂πP - θ| < ε / 3 := by
    have hlt : (ε / 3) * (δ / 2) < ε / 3 :=
      mul_lt_of_lt_one_right (by positivity) (by linarith)
    exact hmean_diff.trans_lt hlt
  let C_var : ℝ := 4 * (r + 1 : ℝ) ^ 2 * 2 ^ (r + 1) * (M : ℝ) ^ 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_var / ((ε / 3) ^ 2 * (δ / 2)))
  refine ⟨max (2 * (r + 1)) N₁, fun n hn ↦ ?_⟩
  have hn2r : 2 * (r + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) :=
    ⟨⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩⟩
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let E₁ : Set (Fin n → Ω) :=
    {z : Fin n → Ω | ε / 3 ≤ orderedUStatistic (fun y ↦ |K y - K_M M y|) z}
  let E₂ : Set (Fin n → Ω) :=
    {z : Fin n → Ω | ε / 3 ≤ |orderedUStatistic (K_M M) z - ∫ y, K_M M y ∂πP|}
  have hsub : {z : Fin n → Ω | ε ≤ |orderedUStatistic K z - θ|} ⊆ E₁ ∪ E₂ := by
    intro z hz
    by_cases h1 : z ∈ E₁
    · exact Or.inl h1
    · refine Or.inr ?_
      dsimp only [E₁, E₂, Set.mem_ofPred_eq] at h1 hz ⊢
      push Not at h1
      have hU_diff : |orderedUStatistic K z - orderedUStatistic (K_M M) z| ≤
          orderedUStatistic (fun y ↦ |K y - K_M M y|) z := by
        let N : ℝ := (Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)
        have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
        rw [orderedUStatistic_def, orderedUStatistic_def, orderedUStatistic_def,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib,
          abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      have htri1 : |orderedUStatistic K z - θ| ≤
          |orderedUStatistic K z - orderedUStatistic (K_M M) z| +
            |orderedUStatistic (K_M M) z - θ| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (orderedUStatistic K z - orderedUStatistic (K_M M) z)
            (orderedUStatistic (K_M M) z - θ)
      have htri2 : |orderedUStatistic (K_M M) z - θ| ≤
          |orderedUStatistic (K_M M) z - ∫ y, K_M M y ∂πP| +
            |∫ y, K_M M y ∂πP - θ| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (orderedUStatistic (K_M M) z - ∫ y, K_M M y ∂πP)
            (∫ y, K_M M y ∂πP - θ)
      linarith
  have hE₁_le : Pn.real E₁ ≤ δ / 2 := by
    have hdiff_int_comp : ∀ e : Fin (r + 1) ↪ Fin n,
        Integrable (fun z : Fin n → Ω ↦ |K (z ∘ e) - K_M M (z ∘ e)|) Pn := fun e ↦
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P)
        e).integrable_comp_of_integrable (hK_int.sub hKM_int).abs
    have hU_int :
        Integrable (fun z : Fin n → Ω ↦ orderedUStatistic (fun y ↦ |K y - K_M M y|) z) Pn := by
      simp_rw [orderedUStatistic_def, smul_eq_mul]
      exact (integrable_finsetSum Finset.univ fun e _ ↦ hdiff_int_comp e).const_mul _
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ by
      rw [orderedUStatistic_def, smul_eq_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hU_int (ε / 3)
    have hU_eq_int :
        (∫ z : Fin n → Ω, orderedUStatistic (fun y ↦ |K y - K_M M y|) z ∂Pn) =
        ∫ y : Fin (r + 1) → Ω, |K y - K_M M y| ∂πP :=
      integral_orderedUStatistic_pi hne P (hK_int.sub hKM_int).abs
    rw [hU_eq_int] at hmk
    have hε3 : 0 < ε / 3 := by positivity
    have hε3ne : ε / 3 ≠ 0 := hε3.ne'
    calc Pn.real E₁ ≤ (∫ y, |K y - K_M M y| ∂πP) / (ε / 3) := (le_div_iff₀' hε3).mpr hmk
      _ ≤ ((ε / 3) * (δ / 2)) / (ε / 3) := div_le_div_of_nonneg_right hM_int hε3.le
      _ = δ / 2 := by field_simp
  have hE₂_lt : Pn.real E₂ < δ / 2 := by
    let N : ℕ := Fintype.card (Fin (r + 1) ↪ Fin n)
    have hN_eq : N = Nat.descFactorial n (r + 1) := by
      simp [N, Fintype.card_embedding_eq]
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hvar_le : Var[fun z : Fin n → Ω ↦ orderedUStatistic (K_M M) z; Pn] ≤
        C_var / (n : ℝ) := by
      rw [show (fun z : Fin n → Ω ↦ orderedUStatistic (K_M M) z) =
            fun z ↦ (N : ℝ)⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n, K_M M (z ∘ e) from
          funext fun z ↦ by simp [orderedUStatistic_def, N, smul_eq_mul],
        variance_const_mul,
        variance_fun_sum (X := fun (e : Fin (r + 1) ↪ Fin n) (z : Fin n → Ω) ↦ K_M M (z ∘ e))
          fun e ↦ hKM_mem2.comp_measurePreserving
            (TauCeti.measurePreserving_pi_comp_embedding _ e)]
      have hcov_zero : ∀ e₁ e₂ : Fin (r + 1) ↪ Fin n,
          Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂) →
          cov[fun z : Fin n → Ω ↦ K_M M (z ∘ e₁),
            fun z : Fin n → Ω ↦ K_M M (z ∘ e₂); Pn] = 0 := fun e₁ e₂ hdisj ↦
        (indepFun_comp_emb_of_disjoint P e₁ e₂ (hKM_meas M) (hKM_meas M) hdisj).covariance_eq_zero
          (hKM_mem2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e₁))
          (hKM_mem2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e₂))
      have hcov_bd : ∀ e₁ e₂ : Fin (r + 1) ↪ Fin n,
          cov[fun z : Fin n → Ω ↦ K_M M (z ∘ e₁),
            fun z : Fin n → Ω ↦ K_M M (z ∘ e₂); Pn] ≤ 4 * (M : ℝ) ^ 2 := by
        intro e₁ e₂
        have hcomp_eq : ∀ e : Fin (r + 1) ↪ Fin n,
            ∫ z : Fin n → Ω, K_M M (z ∘ e) ∂Pn = ∫ y, K_M M y ∂πP := fun e ↦ by
          have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) e
          exact (integral_map hmp.measurable.aemeasurable
            (hKM_meas M).aestronglyMeasurable).symm.trans (hmp.map_eq ▸ rfl)
        rw [covariance_eq_sub
          (show MemLp (fun z : Fin n → Ω ↦ K_M M (z ∘ e₁)) 2 Pn from
            hKM_mem2.comp_measurePreserving
              (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) e₁))
          (show MemLp (fun z : Fin n → Ω ↦ K_M M (z ∘ e₂)) 2 Pn from
            hKM_mem2.comp_measurePreserving
              (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) e₂)),
          hcomp_eq e₁, hcomp_eq e₂]
        have hmean_bd : |∫ y, K_M M y ∂πP| ≤ (M : ℝ) :=
          abs_integral_le_integral_abs.trans <|
            (integral_mono_ae hKM_int.abs (integrable_const _)
              (.of_forall fun y ↦ hKM_bd M y)).trans_eq (by simp [πP])
        have hprod_bd : |∫ z : Fin n → Ω, K_M M (z ∘ e₁) * K_M M (z ∘ e₂) ∂Pn| ≤
            (M : ℝ) * (M : ℝ) := by
          refine abs_integral_le_integral_abs.trans ?_
          have hint_prod : Integrable (fun z : Fin n → Ω ↦ |K_M M (z ∘ e₁) * K_M M (z ∘ e₂)|) Pn :=
            ((hKM_mem2.comp_measurePreserving
              (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) e₁)).integrable_mul
              (hKM_mem2.comp_measurePreserving
                (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) e₂))).abs
          refine (integral_mono_ae hint_prod (integrable_const _) (.of_forall fun z ↦ ?_)).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
          dsimp only; rw [abs_mul]
          exact mul_le_mul (hKM_bd M _) (hKM_bd M _) (abs_nonneg _) (Nat.cast_nonneg M)
        have hprod_bd' : ∫ z : Fin n → Ω,
            ((fun z ↦ K_M M (z ∘ e₁)) * (fun z ↦ K_M M (z ∘ e₂))) z ∂Pn ≤
            (M : ℝ) * (M : ℝ) := (abs_le.mp hprod_bd).2
        have hsq : (∫ y, K_M M y ∂πP) * (∫ y, K_M M y ∂πP) ≤ (M : ℝ) * (M : ℝ) := by
          nlinarith [abs_le.mp hmean_bd, Nat.cast_nonneg (α := ℝ) M]
        have hnonneg_prod : -(M : ℝ) * (M : ℝ) ≤ (∫ y, K_M M y ∂πP) * (∫ y, K_M M y ∂πP) := by
          nlinarith [sq_nonneg (∫ y, K_M M y ∂πP), Nat.cast_nonneg (α := ℝ) M]
        calc ∫ x : Fin n → Ω, ((fun z ↦ K_M M (z ∘ e₁)) * (fun z ↦ K_M M (z ∘ e₂))) x ∂Pn -
              (∫ y, K_M M y ∂πP) * (∫ y, K_M M y ∂πP)
            ≤ (M : ℝ) * (M : ℝ) - (-(M : ℝ) * (M : ℝ)) :=
              sub_le_sub hprod_bd' hnonneg_prod
          _ ≤ 4 * (M : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have hcard_ov : ∀ e₁ : Fin (r + 1) ↪ Fin n,
          (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
            ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card ≤
          (r + 1) ^ 2 * n ^ r := by
        intro e₁
        let F := Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
          ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)
        have hex : ∀ e₂ ∈ F, ∃ p : Fin (r + 1) × Fin (r + 1), e₂ p.1 = e₁ p.2 := by
          intro e₂ he₂
          have hnd := (Finset.mem_filter.mp he₂).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨u, hu1, hu2⟩ := hnd
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu1
          obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hu2
          exact ⟨(i₂, i₁), heq⟩
        choose p hp using hex
        let code : F → Fin (r + 1) × Fin (r + 1) × (Fin r → Fin n) :=
          fun ⟨e₂, he₂⟩ ↦ ((p e₂ he₂).1, (p e₂ he₂).2, fun j ↦ e₂ ((p e₂ he₂).1.succAbove j))
        have hinj : Function.Injective code := by
          rintro ⟨e₂, he₂⟩ ⟨e₂', he₂'⟩ hcode
          have h1 : (p e₂ he₂).1 = (p e₂' he₂').1 := (Prod.ext_iff.mp hcode).1
          have h2 : (p e₂ he₂).2 = (p e₂' he₂').2 := (Prod.ext_iff.mp (Prod.ext_iff.mp hcode).2).1
          have h3 : (fun j : Fin r ↦ e₂ ((p e₂ he₂).1.succAbove j)) =
              fun j : Fin r ↦ e₂' ((p e₂' he₂').1.succAbove j) :=
            (Prod.ext_iff.mp (Prod.ext_iff.mp hcode).2).2
          refine Subtype.ext (DFunLike.ext e₂ e₂' fun k ↦ ?_)
          by_cases hk : k = (p e₂ he₂).1
          · rw [hk, hp e₂ he₂, h1, h2, hp e₂' he₂']
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
            have hj := congrFun h3 j
            simpa [h1] using hj
        refine (Fintype.card_coe F).symm.trans_le
          ((Fintype.card_le_of_injective code hinj).trans_eq ?_)
        simp [sq, mul_assoc]
      have hsum_all :
          (∑ e₁ : Fin (r + 1) ↪ Fin n, ∑ e₂ : Fin (r + 1) ↪ Fin n,
            cov[fun z : Fin n → Ω ↦ K_M M (z ∘ e₁),
              fun z : Fin n → Ω ↦ K_M M (z ∘ e₂); Pn]) ≤
          (N : ℝ) * ((r + 1 : ℝ) ^ 2 * (n : ℝ) ^ r * (4 * (M : ℝ) ^ 2)) := by
        refine (Finset.sum_le_sum (g := fun _ ↦
            (r + 1 : ℝ) ^ 2 * (n : ℝ) ^ r * (4 * (M : ℝ) ^ 2)) fun e₁ _ ↦ ?_).trans_eq ?_
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun e₂ : Fin (r + 1) ↪ Fin n ↦
                Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)),
            Finset.sum_eq_zero (fun e₂ he₂ ↦ hcov_zero e₁ e₂ (Finset.mem_filter.mp he₂).2),
            zero_add]
          refine (Finset.sum_le_sum fun e₂ _ ↦ hcov_bd e₁ e₂).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ov e₁) (by positivity)
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hdesc : (n : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (r + 1) * (N : ℝ) := by
        rw [hN_eq]
        exact_mod_cast pow_two_mul_descFactorial_ge (r + 1) n hn2r
      have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
      rw [inv_pow]
      calc ((N : ℝ) ^ 2)⁻¹ *
            ∑ e₁ ∈ (Finset.univ : Finset (Fin (r + 1) ↪ Fin n)),
              ∑ e₂ ∈ (Finset.univ : Finset (Fin (r + 1) ↪ Fin n)),
                cov[fun z : Fin n → Ω ↦ K_M M (z ∘ e₁), fun z : Fin n → Ω ↦ K_M M (z ∘ e₂); Pn]
          ≤ ((N : ℝ) ^ 2)⁻¹ *
              ((N : ℝ) * ((r + 1 : ℝ) ^ 2 * (n : ℝ) ^ r * (4 * (M : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_all (by positivity)
        _ = (4 * (r + 1 : ℝ) ^ 2 * (M : ℝ) ^ 2) * ((n : ℝ) ^ r / (N : ℝ)) := by
            field_simp
        _ ≤ (4 * (r + 1 : ℝ) ^ 2 * (M : ℝ) ^ 2) * ((2 : ℝ) ^ (r + 1) / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hN_pos hn_pos]
            simpa [pow_succ] using hdesc
        _ = C_var / (n : ℝ) := by dsimp only [C_var]; ring
    have hU_mem2 : MemLp (fun z : Fin n → Ω ↦ orderedUStatistic (K_M M) z) 2 Pn := by
      simp_rw [orderedUStatistic_def, smul_eq_mul]
      exact (memLp_finsetSum Finset.univ fun e _ ↦
        hKM_mem2.comp_measurePreserving
          (TauCeti.measurePreserving_pi_comp_embedding _ e)).const_mul _
    have hcheb := meas_ge_le_variance_div_sq hU_mem2 (by positivity : (0 : ℝ) < ε / 3)
    have hmean_U : ∫ z : Fin n → Ω, orderedUStatistic (K_M M) z ∂Pn = ∫ y, K_M M y ∂πP :=
      integral_orderedUStatistic_pi hne P hKM_int
    rw [hmean_U] at hcheb
    have hε3_sq : 0 < (ε / 3) ^ 2 := by positivity
    have hbound_real : Pn.real E₂ ≤ Var[fun z : Fin n → Ω ↦ orderedUStatistic (K_M M) z; Pn] /
        (ε / 3) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) hε3_sq.le) hcheb
    have hn_gt : C_var / ((ε / 3) ^ 2 * (δ / 2)) < (n : ℝ) :=
      hN₁.trans_le (Nat.cast_le.mpr hnN₁)
    have hvar_lt : C_var / (n : ℝ) / (ε / 3) ^ 2 < δ / 2 := by
      have h1 : C_var < (n : ℝ) * ((ε / 3) ^ 2 * (δ / 2)) :=
        (div_lt_iff₀ (by positivity)).mp hn_gt
      rw [div_div, div_lt_iff₀ (by positivity)]
      linarith [mul_assoc (n : ℝ) ((ε / 3) ^ 2) (δ / 2)]
    exact (hbound_real.trans (div_le_div_of_nonneg_right hvar_le hε3_sq.le)).trans_lt hvar_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle : Pn.real {z : Fin n → Ω | ε ≤ |orderedUStatistic K z - θ|} < δ :=
    calc Pn.real {z : Fin n → Ω | ε ≤ |orderedUStatistic K z - θ|}
        ≤ Pn.real (E₁ ∪ E₂) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ Pn.real E₁ + Pn.real E₂ := measureReal_union_le E₁ E₂
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hE₁_le hE₂_lt
      _ = δ := add_halves δ
  exact hle.trans_le (min_le_left _ _)

/-- Consistency in probability for marked IPCW LTRC $U$-statistics with product-limit
selection weight `What`, $L^1$ integrability of `h(X_1, ..., X_m)`, and kernel support
on `[a, τ]^m`: `ltrcMarkedIPCWUStatistic L (min X C) (decide (X < C)) M What h → θ` in
probability. -/
theorem ltrc_marked_ipcw_ustat_consistency {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_cons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |What n z x - ltrcWeightFun L C P x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ} (hh_meas : Measurable h)
    (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWUStatistic L (fun ω ↦ min (X ω) (C ω))
            (fun ω ↦ decide (X ω < C ω)) M (What n) h z -
          ∫ u : Fin (r + 1) → ℝ × β, h u
            ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))|})
      atTop (𝓝 0) := by
  let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
  let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
  let δ' : Ω → Bool := fun ω ↦ δ ω && decide (T ω ∈ Set.Icc a τ)
  let W : ℝ → ℝ := ltrcWeightFun L C P
  let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
  let K' : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ' M W h
  let K₁ : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ' M (fun _ ↦ 1) (fun u ↦ |h u|)
  let Kabs : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W (fun u ↦ |h u|)
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let πXM : Measure (Fin (r + 1) → ℝ × β) :=
    Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))
  let θ : ℝ := ∫ u : Fin (r + 1) → ℝ × β, h u ∂πXM
  have hC_meas : Measurable C := measurable_fst.comp hCL
  have hL_meas : Measurable L := measurable_snd.comp hCL
  have hT_meas : Measurable T := hX.min hC_meas
  have hδ_meas : Measurable δ := measurable_to_bool
    (by rw [show δ ⁻¹' {true} = {ω | X ω < C ω} from by ext ω; simp [δ]]
        exact measurableSet_lt hX hC_meas)
  have hδ'_meas : Measurable δ' :=
    (measurable_of_countable (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
      (hδ_meas.prodMk (measurable_to_bool
        (by rw [show (fun ω ↦ decide (T ω ∈ Set.Icc a τ)) ⁻¹' {true} = T ⁻¹' Set.Icc a τ from by
              ext ω; simp]
            exact hT_meas measurableSet_Icc)))
  have hW_meas : Measurable W := ltrcWeightFun_measurable hL_meas hC_meas
  have hK_eq_K' : K = K' :=
    funext fun z ↦ ltrcMarkedIPCWKernel_eq_restrict_support L T δ M W (Set.Icc a τ) hh_supp z
  have hU_eq : ∀ n (z : Fin n → Ω),
      ltrcMarkedIPCWUStatistic L T δ M (What n) h z =
        ltrcMarkedIPCWUStatistic L T δ' M (What n) h z := fun n z ↦ by
    simp only [ltrcMarkedIPCWUStatistic_def]
    congr 1
    exact funext fun y ↦
      ltrcMarkedIPCWKernel_eq_restrict_support L T δ M (What n z) (Set.Icc a τ) hh_supp y
  have hsupp' : ∀ ω, δ' ω = true → L ω < T ω → T ω ∈ Set.Icc a τ := fun ω hδω _ ↦
    of_decide_eq_true (Bool.and_elim_right hδω)
  have hK'_meas : Measurable K' := by
    rw [show (K' : (Fin (r + 1) → Ω) → ℝ) = fun y ↦ h (fun i ↦ (T (y i), M (y i))) *
        ∏ i : Fin (r + 1), if δ' (y i) = true ∧ L (y i) < T (y i) then (W (T (y i)))⁻¹ else 0
      from funext fun y ↦ ltrcMarkedIPCWKernel_def L T δ' M W h y]
    refine (hh_meas.comp (measurable_pi_iff.mpr fun i ↦
      (hT_meas.comp (measurable_pi_apply i)).prodMk (hM.comp (measurable_pi_apply i)))).mul ?_
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact Measurable.ite
      (((hδ'_meas.comp (measurable_pi_apply i)) (measurableSet_singleton true)).inter
        (measurableSet_lt (hL_meas.comp (measurable_pi_apply i))
          (hT_meas.comp (measurable_pi_apply i))))
      (hW_meas.inv.comp (hT_meas.comp (measurable_pi_apply i))) measurable_const
  obtain ⟨hK_int, hK_eq⟩ :=
    integrable_and_integral_ltrcMarkedIPCWKernel_pi hX hM hCL hIndep hw_pos hh_meas hh_int
  have hK'_int : Integrable K' πP := hK_eq_K' ▸ hK_int
  have hK'_eq : ∫ y : Fin (r + 1) → Ω, K' y ∂πP = θ := hK_eq_K' ▸ hK_eq
  obtain ⟨hKabs_int, hKabs_eq⟩ := integrable_and_integral_ltrcMarkedIPCWKernel_pi
    hX hM hCL hIndep hw_pos (continuous_abs.measurable.comp hh_meas) hh_int.abs
  have hK₁_nn : ∀ y : Fin (r + 1) → Ω, 0 ≤ K₁ y := fun y ↦ by
    dsimp only [K₁]
    rw [ltrcMarkedIPCWKernel_def]
    refine mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ ?_)
    split_ifs <;> norm_num
  have hK₁_le_ae : K₁ ≤ᵐ[πP] Kabs := by
    have hae : ∀ᵐ y ∂πP, ∀ i : Fin (r + 1), 0 < W (X (y i)) :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin (r + 1) ↦ P) i).quasiMeasurePreserving.ae hw_pos
    filter_upwards [hae] with y hy
    dsimp only [K₁, Kabs]
    rw [ltrcMarkedIPCWKernel_def, ltrcMarkedIPCWKernel_def]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine fin_prod_le_prod (r + 1) _ _ (fun _ ↦ by split_ifs <;> norm_num) fun i ↦ ?_
    by_cases hi : δ' (y i) = true ∧ L (y i) < T (y i)
    · have hδi : δ (y i) = true ∧ L (y i) < T (y i) := ⟨Bool.and_elim_left hi.1, hi.2⟩
      rw [ite_eq_left hi, ite_eq_left hδi, inv_one]
      have hxc : X (y i) < C (y i) := of_decide_eq_true hδi.1
      have hTy : T (y i) = X (y i) := min_eq_left hxc.le
      rw [hTy]
      have hWpos : 0 < W (X (y i)) := hy i
      have hWle1 : W (X (y i)) ≤ 1 := by
        dsimp only [W]
        rw [ltrcWeightFun_def]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      exact (one_le_inv₀ hWpos).mpr hWle1
    · rw [ite_eq_right hi]
      by_cases hδi : δ (y i) = true ∧ L (y i) < T (y i)
      · rw [ite_eq_left hδi]
        have hxc : X (y i) < C (y i) := of_decide_eq_true hδi.1
        have hTy : T (y i) = X (y i) := min_eq_left hxc.le
        rw [hTy]
        exact inv_nonneg.mpr (hy i).le
      · rw [ite_eq_right hδi]
  have hK₁_int : Integrable K₁ πP := by
    have hK₁_meas : Measurable K₁ := by
      rw [show (K₁ : (Fin (r + 1) → Ω) → ℝ) = fun y ↦ |h (fun i ↦ (T (y i), M (y i)))| *
          ∏ i : Fin (r + 1), if δ' (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ)⁻¹ else 0
        from funext fun y ↦
          ltrcMarkedIPCWKernel_def L T δ' M (fun _ ↦ 1) (fun u ↦ |h u|) y]
      refine ((continuous_abs.measurable.comp hh_meas).comp (measurable_pi_iff.mpr fun i ↦
        (hT_meas.comp (measurable_pi_apply i)).prodMk (hM.comp (measurable_pi_apply i)))).mul ?_
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      exact Measurable.ite
        (((hδ'_meas.comp (measurable_pi_apply i)) (measurableSet_singleton true)).inter
          (measurableSet_lt (hL_meas.comp (measurable_pi_apply i))
            (hT_meas.comp (measurable_pi_apply i))))
        measurable_const measurable_const
    refine hKabs_int.mono' hK₁_meas.aestronglyMeasurable ?_
    filter_upwards [hK₁_le_ae] with y hy
    rw [Real.norm_of_nonneg (hK₁_nn y)]
    exact hy
  have hK₁_int_le : ∫ y : Fin (r + 1) → Ω, K₁ y ∂πP ≤ ∫ u : Fin (r + 1) → ℝ × β, |h u| ∂πXM :=
    (integral_mono_ae hK₁_int hKabs_int hK₁_le_ae).trans_eq hKabs_eq
  rw [Metric.tendsto_atTop]
  intro δ₀ hδ₀
  let δ₁ : ℝ := min δ₀ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  let M_h : ℝ := ((∫ u, |h u| ∂πXM) + 1) / (δ₁ / 3)
  have hMh_pos : 0 < M_h := by positivity
  let B : ℝ := (r + 1 : ℝ) * (2 * cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2)
  have hB_nn : 0 ≤ B := by positivity
  let ε_W : ℝ := min (cW / 2) ((ε / 2) / (M_h * (B + 1)))
  have hεW_pos : 0 < ε_W := by positivity
  have hεW_half : ε_W ≤ cW / 2 := min_le_left _ _
  have hU_lln := tendsto_measureReal_abs_orderedUStatistic_sub_ge_of_integrable P hK'_meas hK'_int
    (ε := ε / 2) (by positivity)
  rw [hK'_eq] at hU_lln
  obtain ⟨N_u, hNu⟩ := (Metric.tendsto_atTop.mp hU_lln) (δ₁ / 3) (by positivity)
  obtain ⟨N_w, hNw⟩ := (Metric.tendsto_atTop.mp (hWhat_cons ε_W hεW_pos)) (δ₁ / 3) (by positivity)
  refine ⟨max (r + 1) (max N_u N_w), fun n hn ↦ ?_⟩
  have hrn : r + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnu : N_u ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnw : N_w ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let A₁ : Set (Fin n → Ω) := {z | ε / 2 ≤ |orderedUStatistic K' z - θ|}
  let A₂ : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ Set.Icc a τ, |What n z x - W x| ≤ ε_W}
  let A₃ : Set (Fin n → Ω) := {z | M_h ≤ orderedUStatistic K₁ z}
  have hsub : {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ|} ⊆
      A₁ ∪ (A₂ ∪ A₃) := by
    intro z hz
    change ε ≤ |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ| at hz
    rw [hU_eq n z] at hz
    by_cases h1 : z ∈ A₁
    · exact Or.inl h1
    · by_cases h2 : z ∈ A₂
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        dsimp only [A₁, A₂, A₃, Set.mem_ofPred_eq] at h1 h2 ⊢
        push Not at h1 h2
        by_contra h3
        push Not at h3
        have hU₁_nn : 0 ≤ orderedUStatistic K₁ z := by
          rw [orderedUStatistic_def, smul_eq_mul]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ hK₁_nn (z ∘ e))
        have hstep := abs_ltrcMarkedIPCWUStatistic_sub_le hrn (M := M) hcW hεW_pos.le hεW_half
          hsupp' hw_lb h z h2
        have hfac1 : cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W ≤ 2 * cW⁻¹ := by
          have h1' : 2 * cW⁻¹ ^ 2 * ε_W ≤ 2 * cW⁻¹ ^ 2 * (cW / 2) :=
            mul_le_mul_of_nonneg_left hεW_half (by positivity)
          have hcWne : cW ≠ 0 := hcW.ne'
          have hcw1 : 2 * cW⁻¹ ^ 2 * (cW / 2) = cW⁻¹ := by field_simp
          linarith
        have hfac2 :
            (r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W) ≤
              B * ε_W := by
          have hpow : (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r ≤ (2 * cW⁻¹) ^ r :=
            pow_le_pow_left₀ (by positivity) hfac1 r
          calc (r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)
              ≤ (r + 1 : ℝ) * (2 * cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2 * ε_W) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
            _ = B * ε_W := by dsimp only [B]; ring
        have hU_diff : |ltrcMarkedIPCWUStatistic L T δ' M (What n) h z - orderedUStatistic K' z| <
            ε / 2 := by
          calc |ltrcMarkedIPCWUStatistic L T δ' M (What n) h z - orderedUStatistic K' z|
              ≤ orderedUStatistic K₁ z * (B * ε_W) :=
                hstep.trans (mul_le_mul_of_nonneg_left hfac2 hU₁_nn)
            _ ≤ M_h * (B * ε_W) :=
                mul_le_mul_of_nonneg_right h3.le (mul_nonneg hB_nn hεW_pos.le)
            _ ≤ M_h * (B * ((ε / 2) / (M_h * (B + 1)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_nn) hMh_pos.le
            _ < ε / 2 := by
                have hden_pos : 0 < M_h * (B + 1) := by positivity
                have hlt : M_h * B < M_h * (B + 1) := by nlinarith
                calc M_h * (B * ((ε / 2) / (M_h * (B + 1))))
                    = (M_h * B) / (M_h * (B + 1)) * (ε / 2) := by ring
                  _ < 1 * (ε / 2) :=
                      mul_lt_mul_of_pos_right ((div_lt_one hden_pos).mpr hlt) (by positivity)
                  _ = ε / 2 := one_mul _
        have htri : |ltrcMarkedIPCWUStatistic L T δ' M (What n) h z - θ| ≤
            |ltrcMarkedIPCWUStatistic L T δ' M (What n) h z - orderedUStatistic K' z| +
              |orderedUStatistic K' z - θ| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (ltrcMarkedIPCWUStatistic L T δ' M (What n) h z - orderedUStatistic K' z)
              (orderedUStatistic K' z - θ)
        linarith
  have hA₃_le : Pn.real A₃ ≤ δ₁ / 3 := by
    have hK₁_int_comp : ∀ e : Fin (r + 1) ↪ Fin n,
        Integrable (fun z : Fin n → Ω ↦ K₁ (z ∘ e)) Pn := fun e ↦
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P)
        e).integrable_comp_of_integrable hK₁_int
    have hU₁_int : Integrable (fun z : Fin n → Ω ↦ orderedUStatistic K₁ z) Pn := by
      simp_rw [orderedUStatistic_def, smul_eq_mul]
      exact (integrable_finsetSum Finset.univ fun e _ ↦ hK₁_int_comp e).const_mul _
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ by
      rw [orderedUStatistic_def, smul_eq_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ hK₁_nn (z ∘ e))) hU₁_int M_h
    rw [integral_orderedUStatistic_pi hne P hK₁_int] at hmk
    have hlt : ∫ u : Fin (r + 1) → ℝ × β, |h u| ∂πXM < M_h * (δ₁ / 3) := by
      have hne3 : δ₁ / 3 ≠ 0 := by positivity
      dsimp only [M_h]
      have heq3 : ((∫ u, |h u| ∂πXM) + 1) / (δ₁ / 3) * (δ₁ / 3) = (∫ u, |h u| ∂πXM) + 1 := by
        field_simp
      linarith
    exact ((mul_lt_mul_iff_right₀ hMh_pos).mp ((hmk.trans hK₁_int_le).trans_lt hlt)).le
  have h1 := hNu n hnu
  have h2 := hNw n hnw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 h2 ⊢
  have hu1 := measureReal_union_le (μ := Pn) A₁ (A₂ ∪ A₃)
  have hu2 := measureReal_union_le (μ := Pn) A₂ A₃
  have hlt : Pn.real {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ|} <
      δ₁ := by
    calc Pn.real {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ|}
        ≤ Pn.real (A₁ ∪ (A₂ ∪ A₃)) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ Pn.real A₁ + (Pn.real A₂ + Pn.real A₃) := by linarith
      _ < δ₁ / 3 + (δ₁ / 3 + δ₁ / 3) :=
          add_lt_add h1 (add_lt_add_of_lt_of_le h2 hA₃_le)
      _ = δ₁ := by ring
  exact hlt.trans_le (min_le_left _ _)

private lemma measurePreserving_pi_fst {r : ℕ} (μ : Measure ℝ)
    (μXM : Measure (ℝ × Unit)) [IsProbabilityMeasure μXM] (hmap : μXM.map Prod.fst = μ) :
    MeasurePreserving (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1)
      (Measure.pi fun _ : Fin (r + 1) ↦ μXM)
      (Measure.pi fun _ : Fin (r + 1) ↦ μ) := by
  have hmeas : Measurable (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (r + 1) ↦ μXM)
    (f := fun _ (p : ℝ × Unit) ↦ p.1) (fun _ ↦ measurable_fst.aemeasurable)
  exact hpi.trans (congrArg Measure.pi (funext fun _ ↦ hmap))

/-- Consistency in probability for unmarked IPCW LTRC $U$-statistics with product-limit
selection weight `What`, $L^1$ integrability of `h(X_1, ..., X_m)`, and kernel support
on `[a, τ]^m`: `ltrcIPCWUStatistic L (min X C) (decide (X < C)) What h → θ` in probability. -/
theorem ltrc_ipcw_ustat_consistency {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_cons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |What n z x - ltrcWeightFun L C P x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_supp : ∀ u : Fin (r + 1) → ℝ, (∃ i, u i ∉ Set.Icc a τ) → h u = 0)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map X))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |ltrcIPCWUStatistic L (fun ω ↦ min (X ω) (C ω))
            (fun ω ↦ decide (X ω < C ω)) (What n) h z -
          ∫ u : Fin (r + 1) → ℝ, h u
            ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X)|})
      atTop (𝓝 0) := by
  let M : Ω → Unit := fun _ ↦ ()
  let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
  have hM : Measurable M := measurable_const
  have hIndep' : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P := by
    have hcomp : (fun ω ↦ (X ω, M ω)) = (fun x : ℝ ↦ (x, ())) ∘ X := rfl
    rw [hcomp]
    exact hIndep.comp (measurable_id.prodMk measurable_const) measurable_id
  have hh'_meas : Measurable h' :=
    hh_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hh'_supp : ∀ u : Fin (r + 1) → ℝ × Unit, (∃ i, (u i).1 ∉ Set.Icc a τ) → h' u = 0 :=
    fun u hu ↦ hh_supp (fun i ↦ (u i).1) hu
  have hmap_fst : (P.map (fun ω ↦ (X ω, M ω))).map Prod.fst = P.map X := by
    rw [Measure.map_map measurable_fst (hX.prodMk hM)]
    rfl
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, M ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hM).aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving
      (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1)
      (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))
      (Measure.pi fun _ : Fin (r + 1) ↦ P.map X) :=
    measurePreserving_pi_fst (P.map X) (P.map (fun ω ↦ (X ω, M ω))) hmap_fst
  have hh'_int : Integrable h' (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))) :=
    hmp.integrable_comp_of_integrable hh_int
  have hint_eq :
      (∫ u : Fin (r + 1) → ℝ × Unit, h' u
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))) =
      ∫ u : Fin (r + 1) → ℝ, h u ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X) :=
    (integral_map hmp.measurable.aemeasurable hh_meas.aestronglyMeasurable).symm.trans
      (hmp.map_eq ▸ rfl)
  have hmain := ltrc_marked_ipcw_ustat_consistency hX hM hCL hIndep' hw_pos hcW hw_lb
    What hWhat_cons hh'_meas hh'_supp hh'_int hε
  simp only [ltrcIPCWUStatistic_def, ltrcMarkedIPCWUStatistic_def, hint_eq] at hmain ⊢
  exact hmain

/-! ### 4. Joint Kaplan–Meier and Lynden–Bell Product Weight Asymptotics -/

/-- Joint Kaplan–Meier censoring and reverse-time Lynden–Bell product weight estimator
`What_n(z, x) = S_hat_C(z, x) * F_hat_L(z, x)` for the LTRC selection probability
`W(x) = P(L < x < C)`. -/
noncomputable def ltrcProductWeightEst {Ω : Type*} {n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (z : Fin n → Ω) (x : ℝ) : ℝ :=
  ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
    lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x

/-- Definitional expansion of `ProbabilityTheory.ltrcProductWeightEst`. -/
theorem ltrcProductWeightEst_def {Ω : Type*} {n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (z : Fin n → Ω) (x : ℝ) :
    ltrcProductWeightEst L T δ z x =
      ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
        lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x := rfl

/-- First-order influence function for `ltrcProductWeightEst` on `[a, τ]`. -/
noncomputable def ltrcProductWeightInfluence {Ω : Type*} [MeasurableSpace Ω]
    (L T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (hazC hazRev : ℝ → ℝ)
    (a τ : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  -ltrcWindowSurvival (-τ) hazRev (-x) *
      (ltrcWindowSurvival a hazC x *
        ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω) +
    -ltrcWindowSurvival a hazC x *
      (ltrcWindowSurvival (-τ) hazRev (-x) *
        ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
          (-τ) (-x) ω)

/-- Definitional expansion of `ProbabilityTheory.ltrcProductWeightInfluence`. -/
theorem ltrcProductWeightInfluence_def {Ω : Type*} [MeasurableSpace Ω]
    (L T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (hazC hazRev : ℝ → ℝ)
    (a τ : ℝ) (ω : Ω) (x : ℝ) :
    ltrcProductWeightInfluence L T P δ hazC hazRev a τ ω x =
      -ltrcWindowSurvival (-τ) hazRev (-x) *
          (ltrcWindowSurvival a hazC x *
            ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω) +
        -ltrcWindowSurvival a hazC x *
          (ltrcWindowSurvival (-τ) hazRev (-x) *
            ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
              (-τ) (-x) ω) := rfl

/-- Uniform $O_{\mathbb{P}}(n^{-7/24})$ convergence, $O_{\mathbb{P}}(n^{-7/12}) =
o_{\mathbb{P}}(n^{-1/2})$ linear representation, and centered bounded influence for the joint
Kaplan–Meier × Lynden–Bell product weight estimator `ltrcProductWeightEst`. -/
theorem ltrc_productWeight_pl_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    {L T : Ω → ℝ} {δ : Ω → Bool} {hazC hazRev : ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ cC cL MhazC MhazRev Ly : ℝ}
    (haτ : a ≤ τ) (hcC : 0 < cC) (hcL : 0 < cL) (hLy : 0 ≤ Ly)
    (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (hhazC_meas : Measurable hazC) (hhazRev_meas : Measurable hazRev)
    (hhazC_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ hazC u ∧ hazC u ≤ MhazC)
    (hhazRev_bd : ∀ u ∈ Set.Icc (-τ) (-a), 0 ≤ hazRev u ∧ hazRev u ≤ MhazRev)
    (hyC_lb : ∀ u ∈ Set.Icc a τ, cC ≤ ltrcAtRiskProb L T P u)
    (hyRev_lb : ∀ u ∈ Set.Icc (-τ) (-a), cL ≤ ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)
    (hLipL : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | L ω < v} - P.real {ω | L ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hLipNegT : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -T ω < v} - P.real {ω | -T ω < u} ≤ Ly * (v - u))
    (hLipNegL : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -L ω < v} - P.real {ω | -L ω < u} ≤ Ly * (v - u))
    (hA3C : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | L ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ (!δ ω) = true} =
        ∫ u in s..t, ltrcAtRiskProb L T P u * hazC u)
    (hEarlyC : P.real {ω | L ω < T ω ∧ T ω ≤ a ∧ (!δ ω) = true} = 0)
    (hA3Rev : ∀ s t, -τ ≤ s → s ≤ t → t ≤ -a →
      P.real {ω | -T ω < -L ω ∧ s < -L ω ∧ -L ω ≤ t ∧ (true : Bool) = true} =
        ∫ u in s..t, ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u * hazRev u)
    (hEarlyRev : P.real {ω | -T ω < -L ω ∧ -L ω ≤ -τ ∧ (true : Bool) = true} = 0)
    {W : ℝ → ℝ}
    (hW_eq : ∀ x ∈ Set.Icc a τ,
      ltrcWindowSurvival a hazC x * ltrcWindowSurvival (-τ) hazRev (-x) = W x) :
    let η := ltrcProductWeightInfluence L T P δ hazC hazRev a τ
    IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ ltrcProductWeightEst L T δ z x - W x)
        (Set.Icc a τ) (7 / 24 : ℝ) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          (ltrcProductWeightEst L T δ z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
        (Set.Icc a τ) (7 / 12 : ℝ) ∧
      (∀ x ∈ Set.Icc a τ, Measurable (fun ω ↦ η ω x)) ∧
      (∀ x ∈ Set.Icc a τ, ∫ ω, η ω x ∂P = 0) ∧
      (∀ ω, ∀ x ∈ Set.Icc a τ,
        |η ω x| ≤ cC⁻¹ * (1 + MhazC * (τ - a)) + cL⁻¹ * (1 + MhazRev * (τ - a))) := by
  intro η
  obtain ⟨hC_rate, hC_rem⟩ := ltrc_censoring_pl_asymptotics haτ hcC hLy hL hT hδ
    hhazC_meas hhazC_bd hyC_lb hLipL hLipT hA3C hEarlyC
  obtain ⟨hL_rate, hL_rem⟩ := ltrc_lyndenBell_asymptotics haτ hcL hLy hL hT
    hhazRev_meas hhazRev_bd hyRev_lb hLipNegT hLipNegL hA3Rev hEarlyRev
  let A : ℝ → ℝ := ltrcWindowSurvival a hazC
  let B : ℝ → ℝ := fun x ↦ ltrcWindowSurvival (-τ) hazRev (-x)
  let ηA : Ω → ℝ → ℝ := fun ω x ↦
    -(A x * ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω)
  let ηB : Ω → ℝ → ℝ := fun ω x ↦
    -(B x * ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
      (-τ) (-x) ω)
  have hA_bd : ∀ x ∈ Set.Icc a τ, |A x| ≤ 1 := fun x hx ↦ by
    dsimp only [A]
    rw [ltrcWindowSurvival_def, ltrcCumHazard_def]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦ (hhazC_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
  have hB_bd : ∀ x ∈ Set.Icc a τ, |B x| ≤ 1 := fun x hx ↦ by
    dsimp only [B]
    rw [ltrcWindowSurvival_def, ltrcCumHazard_def]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg (neg_le_neg hx.2) fun u hu ↦
      (hhazRev_bd u ⟨hu.1, hu.2.trans (neg_le_neg hx.1)⟩).1
  have hC_rem' : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x - A x) -
          (n : ℝ)⁻¹ * ∑ k : Fin n, ηA (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ) := by
    refine hC_rem.congr_on fun n z x _ ↦ ?_
    simp only [ltrcGlobalPLRemainder_def, ltrcCensoringProductLimit_def, A, ηA,
      Finset.sum_neg_distrib, mul_neg, ← Finset.mul_sum]
    ring
  have hL_rem' : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x - B x) -
          (n : ℝ)⁻¹ * ∑ k : Fin n, ηB (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ) := by
    refine hL_rem.congr_on fun n z x _ ↦ ?_
    simp only [ltrcGlobalPLRemainder_def, lyndenBellLeftLim_def, B, ηB,
      Finset.sum_neg_distrib, mul_neg, ← Finset.mul_sum]
    ring
  obtain ⟨hprod_rate, hprod_rem⟩ :=
    IsUniformRateOn.product_linear_rep hA_bd hB_bd hC_rate hL_rate hC_rem' hL_rem'
      (by norm_num) (by norm_num)
  have hrate_W : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ ltrcProductWeightEst L T δ z x - W x)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine hprod_rate.congr_on fun n z x hx ↦ ?_
    simp only [ltrcProductWeightEst_def, A, B, hW_eq x hx]
  have hrem_W : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (ltrcProductWeightEst L T δ z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ) := by
    refine hprod_rem.congr_on fun n z x hx ↦ ?_
    have heta_eq : ∀ k : Fin n, B x * ηA (z k) x + A x * ηB (z k) x = η (z k) x := fun k ↦ by
      dsimp only [η, ltrcProductWeightInfluence, A, B, ηA, ηB]
      ring
    simp only [ltrcProductWeightEst_def, A, B, hW_eq x hx, heta_eq]
  have hnot_meas : Measurable (fun ω ↦ !δ ω) :=
    (measurable_of_countable (f := fun b : Bool ↦ !b)).comp hδ
  have hyC_meas : Measurable (ltrcAtRiskProb L T P) := measurable_ltrcAtRiskProb P hL hT
  have hyRev_meas : Measurable (ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P) :=
    measurable_ltrcAtRiskProb P hT.neg hL.neg
  have hprop : ∀ x ∈ Set.Icc a τ,
      Measurable (fun ω ↦ η ω x) ∧
        (∫ ω, η ω x ∂P = 0) ∧
        ∀ ω, |η ω x| ≤ cC⁻¹ * (1 + MhazC * (τ - a)) + cL⁻¹ * (1 + MhazRev * (τ - a)) := by
    intro x hx
    have hx_neg : -x ∈ Set.Icc (-τ) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    obtain ⟨hξC_meas, hξC_bd⟩ := measurable_and_abs_ltrcCenteredIntegral_le haτ hL hT hnot_meas
      hhazC_meas hyC_meas.inv hhazC_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb L T P u)⁻¹| ≤ cC⁻¹
        have hp : 0 < ltrcAtRiskProb L T P u := hcC.trans_le (hyC_lb u hu)
        rw [abs_of_nonneg (inv_nonneg.mpr hp.le)]
        exact inv_anti₀ hcC (hyC_lb u hu)) hx
    obtain ⟨hξL_meas, hξL_bd⟩ := measurable_and_abs_ltrcCenteredIntegral_le (neg_le_neg haτ)
      hT.neg hL.neg measurable_const hhazRev_meas hyRev_meas.inv hhazRev_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹| ≤ cL⁻¹
        have hp : 0 < ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u :=
          hcL.trans_le (hyRev_lb u hu)
        rw [abs_of_nonneg (inv_nonneg.mpr hp.le)]
        exact inv_anti₀ hcL (hyRev_lb u hu)) hx_neg
    have hξC_mean := integral_ltrcCenteredIntegral_eq_zero haτ hL hT hnot_meas hhazC_meas
      hyC_meas.inv hhazC_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb L T P u)⁻¹| ≤ cC⁻¹
        have hp : 0 < ltrcAtRiskProb L T P u := hcC.trans_le (hyC_lb u hu)
        rw [abs_of_nonneg (inv_nonneg.mpr hp.le)]
        exact inv_anti₀ hcC (hyC_lb u hu)) hA3C hx
    have hξL_mean := integral_ltrcCenteredIntegral_eq_zero (neg_le_neg haτ) hT.neg hL.neg
      measurable_const hhazRev_meas hyRev_meas.inv hhazRev_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹| ≤ cL⁻¹
        have hp : 0 < ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u :=
          hcL.trans_le (hyRev_lb u hu)
        rw [abs_of_nonneg (inv_nonneg.mpr hp.le)]
        exact inv_anti₀ hcL (hyRev_lb u hu)) hA3Rev hx_neg
    have hMhazC_nn : 0 ≤ MhazC :=
      (hhazC_bd a ⟨le_rfl, haτ⟩).1.trans (hhazC_bd a ⟨le_rfl, haτ⟩).2
    have hMhazRev_nn : 0 ≤ MhazRev :=
      (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).1.trans
        (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).2
    have hC1_nn : 0 ≤ cC⁻¹ * (1 + MhazC * (τ - a)) :=
      mul_nonneg (inv_nonneg.mpr hcC.le) (by nlinarith [sub_nonneg.mpr haτ])
    have hC2_nn : 0 ≤ cL⁻¹ * (1 + MhazRev * (τ - a)) :=
      mul_nonneg (inv_nonneg.mpr hcL.le) (by nlinarith [sub_nonneg.mpr haτ])
    have hmeas_x : Measurable (fun ω ↦ η ω x) := by
      dsimp only [η]
      simp_rw [ltrcProductWeightInfluence_def, ltrcSurvivalInfluence_def]
      exact (measurable_const.mul (measurable_const.mul hξC_meas)).add
        (measurable_const.mul (measurable_const.mul hξL_meas))
    have hint_C : Integrable
        (fun ω ↦ -B x * (A x * ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω)) P :=
      ((Integrable.of_bound hξC_meas.aestronglyMeasurable (cC⁻¹ * (1 + MhazC * (τ - a)))
        (.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hξC_bd ω)).const_mul (A x)).const_mul (-B x)
    have hint_L : Integrable
        (fun ω ↦ -A x * (B x * ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P
          (fun _ ↦ true) hazRev (-τ) (-x) ω)) P :=
      ((Integrable.of_bound hξL_meas.aestronglyMeasurable
        (cL⁻¹ * (1 + MhazRev * ((-a) - (-τ))))
        (.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hξL_bd ω)).const_mul (B x)).const_mul (-A x)
    have hmean_x : ∫ ω, η ω x ∂P = 0 := by
      have hξC_mean' : ∫ ω, ltrcCenteredIntegral L T (fun ω' ↦ !δ ω') hazC
          (fun u ↦ (ltrcAtRiskProb L T P u)⁻¹) a x ω ∂P = 0 := hξC_mean
      have hξL_mean' : ∫ ω, ltrcCenteredIntegral (fun ω' ↦ -T ω') (fun ω' ↦ -L ω')
          (fun _ ↦ true) hazRev
          (fun u ↦ (ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹) (-τ) (-x) ω ∂P = 0 :=
        hξL_mean
      dsimp only [η, ltrcProductWeightInfluence]
      change (∫ ω, (-B x * (A x * ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω) +
        -A x * (B x * ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P
          (fun _ ↦ true) hazRev (-τ) (-x) ω)) ∂P) = 0
      rw [integral_add hint_C hint_L, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        show ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x =
          ltrcCenteredIntegral L T (fun ω' ↦ !δ ω') hazC (fun u ↦ (ltrcAtRiskProb L T P u)⁻¹)
            a x from rfl,
        show ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
            (-τ) (-x) =
          ltrcCenteredIntegral (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) hazRev
            (fun u ↦ (ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹) (-τ) (-x) from rfl,
        hξC_mean', hξL_mean']
      ring
    have hbd_x : ∀ ω,
        |η ω x| ≤ cC⁻¹ * (1 + MhazC * (τ - a)) + cL⁻¹ * (1 + MhazRev * (τ - a)) := by
      intro ω
      dsimp only [η, ltrcProductWeightInfluence]
      refine (abs_add_le _ _).trans ?_
      have hb1 : |-B x * (A x * ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω)| ≤
          cC⁻¹ * (1 + MhazC * (τ - a)) := by
        rw [abs_mul, abs_neg, abs_mul]
        calc |B x| * (|A x| * |ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω|)
            ≤ 1 * (1 * (cC⁻¹ * (1 + MhazC * (τ - a)))) :=
              mul_le_mul (hB_bd x hx)
                (mul_le_mul (hA_bd x hx) (hξC_bd ω) (abs_nonneg _) zero_le_one)
                (by positivity) zero_le_one
          _ = cC⁻¹ * (1 + MhazC * (τ - a)) := by ring
      have hb2 : |-A x * (B x * ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P
          (fun _ ↦ true) hazRev (-τ) (-x) ω)| ≤
          cL⁻¹ * (1 + MhazRev * (τ - a)) := by
        rw [abs_mul, abs_neg, abs_mul]
        have hlen : (-a : ℝ) - (-τ) = τ - a := by ring
        calc |A x| * (|B x| * |ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P
              (fun _ ↦ true) hazRev (-τ) (-x) ω|)
            ≤ 1 * (1 * (cL⁻¹ * (1 + MhazRev * ((-a) - (-τ))))) :=
              mul_le_mul (hA_bd x hx)
                (mul_le_mul (hB_bd x hx) (hξL_bd ω) (abs_nonneg _) zero_le_one)
                (by positivity) zero_le_one
          _ = cL⁻¹ * (1 + MhazRev * (τ - a)) := by rw [hlen]; ring
      exact add_le_add hb1 hb2
    exact ⟨hmeas_x, hmean_x, hbd_x⟩
  exact ⟨hrate_W, hrem_W, fun x hx ↦ (hprop x hx).1, fun x hx ↦ (hprop x hx).2.1,
    fun ω x hx ↦ (hprop x hx).2.2 ω⟩

end IPCWConsistency

end ProbabilityTheory
