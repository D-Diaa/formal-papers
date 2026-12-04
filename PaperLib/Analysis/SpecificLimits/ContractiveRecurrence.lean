module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Asymptotically Contractive Linear Recurrences, Discrete Tail Sums, and Simple-Pole Ratios

This module develops three reusable limit tools for sequences and real functions:

1. **Asymptotically contractive linear recurrences in real seminormed spaces**: any sequence
   `u : ℕ → E` eventually satisfying an order-`d` linear recurrence
   `u (m + d) = ∑ j : Fin d, a m j • u (m + j) + c m` with `a m j → La j`, `c m → Lc`, and
   strict `ℓ¹`-contraction `∑ j : Fin d, |La j| < 1` converges automatically (with no prior
   boundedness assumption on `u`) to `(1 - ∑ j : Fin d, La j)⁻¹ • Lc`. Explicit scalar
   specializations are provided for orders `1`, `2`, and `4`, together with a sharpness
   counterexample at `|La| = 1`.
2. **Discrete tail-sum expectation identities**: finite summation-by-parts identities relating
   `∑ k ∈ Finset.range (N + 1), (k : R) * p k` to finite tail sums in any ring `R`, and their
   infinite real counterpart showing `HasSum (fun k ↦ S - ∑ j ∈ Finset.range (k + 1), p j)`
   with sum `∑' k : ℕ, (k : ℝ) * p k` whenever `p ≥ 0`, `HasSum p S`, and
   `fun k : ℕ ↦ (k : ℝ) * p k` is summable.
3. **Simple-pole left-limit ratio**: if `(r - z) * f z → Lf` and `(r - z) * g z → Lg ≠ 0` as
   `z → r⁻`, then `f z / g z → Lf / Lg`.

## Main declarations

* `Filter.tendsto_of_contractive_linear_recurrence`: convergence of order-`d` asymptotically
  contractive linear recurrences in a real seminormed space without a priori boundedness.
* `Filter.tendsto_of_contractive_recurrence_one`, `Filter.tendsto_of_contractive_recurrence_two`,
  `Filter.tendsto_of_contractive_recurrence_four`: scalar specializations on `ℝ` for orders `1`,
  `2`, and `4`.
* `Filter.exists_divergent_unit_recurrence`: sharpness counterexample `u m = (m : ℝ)` satisfying
  `u (m + 1) = 1 * u m + 1` at the critical boundary `|La| = 1`.
* `Finset.sum_range_mul_diff_eq_sum_sub`, `Finset.sum_range_mul_eq_sum_range_tail`: finite
  discrete tail-sum identities in any ring `R`.
* `Real.hasSum_tail_sum_of_summable_mul`, `Real.tsum_mul_eq_tsum_one_sub_partial_sum`: infinite
  nonnegative discrete tail-sum expectation identities over `ℝ`.
* `Filter.tendsto_div_of_mul_sub_tendsto`: left-limit ratio of functions sharing a simple pole
  factor `r - z`.
-/

public section

open Filter
open scoped Topology

/-! ### Asymptotically contractive linear recurrences -/

namespace Filter

section ContractiveRecurrence

private lemma norm_recurrence_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {e : ℕ → E} {a : ℕ → Fin d → ℝ} {δ : ℕ → E} {ρ C : ℝ} {m : ℕ}
    (hrec : e (m + d) = ∑ j : Fin d, a m j • e (m + j) + δ m)
    (hC : 0 ≤ C)
    (ha : ∑ j : Fin d, |a m j| ≤ ρ)
    (he : ∀ j : Fin d, ‖e (m + j)‖ ≤ C) :
    ‖e (m + d)‖ ≤ ρ * C + ‖δ m‖ := by
  calc
    ‖e (m + d)‖ = ‖∑ j : Fin d, a m j • e (m + j) + δ m‖ := by rw [hrec]
    _ ≤ ‖∑ j : Fin d, a m j • e (m + j)‖ + ‖δ m‖ := norm_add_le _ _
    _ ≤ ∑ j : Fin d, ‖a m j • e (m + j)‖ + ‖δ m‖ := by
      gcongr
      exact norm_sum_le _ _
    _ = ∑ j : Fin d, |a m j| * ‖e (m + j)‖ + ‖δ m‖ := by
      simp [norm_smul]
    _ ≤ ∑ j : Fin d, |a m j| * C + ‖δ m‖ := by
      gcongr with j
      exact he j
    _ = (∑ j : Fin d, |a m j|) * C + ‖δ m‖ := by
      rw [← Finset.sum_mul]
    _ ≤ ρ * C + ‖δ m‖ := by
      gcongr

private lemma error_recurrence_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {u : ℕ → E} {a : ℕ → Fin d → ℝ} {c : ℕ → E}
    {La : Fin d → ℝ} {Lc : E} {m : ℕ}
    (hden : 1 - ∑ j : Fin d, La j ≠ 0)
    (hrec : u (m + d) = ∑ j : Fin d, a m j • u (m + j) + c m) :
    let L : E := (1 - ∑ j : Fin d, La j)⁻¹ • Lc
    u (m + d) - L =
      ∑ j : Fin d, a m j • (u (m + j) - L) +
        ((c m - Lc) + (∑ j : Fin d, (a m j - La j)) • L) := by
  intro L
  have hL : (1 - ∑ j : Fin d, La j) • L = Lc := smul_inv_smul₀ hden Lc
  have hL_eq : L - (∑ j : Fin d, La j) • L = Lc := by
    simpa [sub_smul, one_smul] using hL
  have hsum1 :
      ∑ j : Fin d, a m j • (u (m + j) - L) =
        ∑ j : Fin d, a m j • u (m + j) - (∑ j : Fin d, a m j) • L := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_smul]
  have hsum2 :
      (∑ j : Fin d, (a m j - La j)) • L =
        (∑ j : Fin d, a m j) • L - (∑ j : Fin d, La j) • L := by
    rw [Finset.sum_sub_distrib, sub_smul]
  rw [hrec, hsum1, hsum2, ← hL_eq]
  abel

/-- Every sequence in a real seminormed space eventually satisfying an order-`d` linear recurrence
`u (m + d) = ∑ j : Fin d, a m j • u (m + j) + c m` with `a m j → La j`, `c m → Lc`, and strict
`ℓ¹`-contraction `∑ j : Fin d, |La j| < 1` converges to `(1 - ∑ j : Fin d, La j)⁻¹ • Lc`,
without any a priori boundedness assumption on `u`. -/
theorem tendsto_of_contractive_linear_recurrence
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {u : ℕ → E} {a : ℕ → Fin d → ℝ} {c : ℕ → E}
    {La : Fin d → ℝ} {Lc : E}
    (ha : ∀ j : Fin d, Tendsto (fun m ↦ a m j) atTop (𝓝 (La j)))
    (hc : Tendsto c atTop (𝓝 Lc))
    (hnorm : ∑ j : Fin d, |La j| < 1)
    (hrec : ∀ᶠ m in atTop, u (m + d) = ∑ j : Fin d, a m j • u (m + j) + c m) :
    Tendsto u atTop (𝓝 ((1 - ∑ j : Fin d, La j)⁻¹ • Lc)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, inv_one, one_smul]
    exact hc.congr' (hrec.mono fun m hm ↦ by simpa using hm.symm)
  let L : E := (1 - ∑ j : Fin d, La j)⁻¹ • Lc
  let e : ℕ → E := fun m ↦ u m - L
  let δ : ℕ → E := fun m ↦ (c m - Lc) + (∑ j : Fin d, (a m j - La j)) • L
  have hsum_le : ∑ j : Fin d, La j ≤ ∑ j : Fin d, |La j| :=
    Finset.sum_le_sum fun j _ ↦ le_abs_self (La j)
  have hden_ne : 1 - ∑ j : Fin d, La j ≠ 0 := by linarith
  have hδ_tendsto : Tendsto (fun m ↦ ‖δ m‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ c m - Lc) atTop (𝓝 0) := by
      simpa using hc.sub (tendsto_const_nhds (x := Lc))
    have h2 : Tendsto (fun m ↦ ∑ j : Fin d, (a m j - La j)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun m ↦ ∑ j : Fin d, (a m j - La j)) atTop
          (𝓝 (∑ j : Fin d, (La j - La j))) :=
        tendsto_finsetSum _ fun j _ ↦ (ha j).sub tendsto_const_nhds
      simpa using hsum
    have h3 : Tendsto (fun m ↦ (∑ j : Fin d, (a m j - La j)) • L) atTop (𝓝 0) := by
      simpa using h2.smul_const L
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      simpa [δ] using h1.add h3
    exact tendsto_zero_iff_norm_tendsto_zero.mp hδ0
  let ρ : ℝ := (∑ j : Fin d, |La j| + 1) / 2
  have hsum_abs_nonneg : 0 ≤ ∑ j : Fin d, |La j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hsum_lt_ρ : ∑ j : Fin d, |La j| < ρ := by dsimp [ρ]; linarith
  have habs_tendsto :
      Tendsto (fun m ↦ ∑ j : Fin d, |a m j|) atTop (𝓝 (∑ j : Fin d, |La j|)) :=
    tendsto_finsetSum _ fun j _ ↦ (ha j).abs
  have ha_ev : ∀ᶠ m in atTop, ∑ j : Fin d, |a m j| ≤ ρ :=
    (habs_tendsto.eventually (gt_mem_nhds hsum_lt_ρ)).mono fun _ hm ↦ hm.le
  have hδ_ev : ∀ᶠ m in atTop, ‖δ m‖ ≤ 1 :=
    (hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hm ↦ hm.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hrec.and (ha_ev.and hδ_ev))
  have hstep : ∀ m ≥ M₀, ∀ C ≥ 0, (∀ j : Fin d, ‖e (m + j)‖ ≤ C) →
      ‖e (m + d)‖ ≤ ρ * C + ‖δ m‖ := by
    intro m hm C hC he
    exact norm_recurrence_step (error_recurrence_eq hden_ne (hM₀ m hm).1) hC (hM₀ m hm).2.1 he
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let B : ℝ := max (Finset.univ.sup' huniv fun j : Fin d ↦ ‖e (M₀ + j)‖) (1 - ρ)⁻¹
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  have hB_inv : (1 - ρ)⁻¹ ≤ B := le_max_right _ _
  have hρB : ρ * B + 1 ≤ B := by
    have h1 : 1 ≤ (1 - ρ) * B := by
      have hpos : 0 < 1 - ρ := by linarith
      exact (inv_le_iff_one_le_mul₀' hpos).mp hB_inv
    linarith
  have hbound_shift : ∀ k : ℕ, ‖e (M₀ + k)‖ ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < d
      · exact le_trans (Finset.le_sup' (fun j : Fin d ↦ ‖e (M₀ + j)‖)
          (Finset.mem_univ ⟨k, hk⟩)) (le_max_left _ _)
      · have hdk : d ≤ k := Nat.le_of_not_lt hk
        have hkeq : M₀ + k = (M₀ + (k - d)) + d := by omega
        rw [hkeq]
        have hstep_k : ‖e ((M₀ + (k - d)) + d)‖ ≤ ρ * B + ‖δ (M₀ + (k - d))‖ := by
          apply hstep (M₀ + (k - d)) (Nat.le_add_right _ _) B hB_nonneg
          intro j
          have hj : k - d + j < k := by omega
          simpa [Nat.add_assoc] using ih (k - d + j) hj
        exact le_trans hstep_k (by linarith [(hM₀ (M₀ + (k - d)) (Nat.le_add_right _ _)).2.2])
  have hbound : ∀ m ≥ M₀, ‖e m‖ ≤ B := by
    intro m hm
    simpa [Nat.add_sub_cancel' hm] using hbound_shift (m - M₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_small : ∀ᶠ m in atTop, ‖δ m‖ ≤ (1 - ρ) * (ε / 2) := by
    have hpos : 0 < (1 - ρ) * (ε / 2) := by nlinarith
    exact (hδ_tendsto.eventually (gt_mem_nhds hpos)).mono fun _ hm ↦ hm.le
  obtain ⟨M₁', hM₁'⟩ := eventually_atTop.mp hδ_small
  let M₁ : ℕ := max M₀ M₁'
  have hM₁_M₀ : M₀ ≤ M₁ := le_max_left _ _
  have hM₁_δ : ∀ m ≥ M₁, ‖δ m‖ ≤ (1 - ρ) * (ε / 2) :=
    fun m hm ↦ hM₁' m (le_trans (le_max_right _ _) hm)
  have hdecay : ∀ t : ℕ, ∀ m ≥ M₁ + t * d, ‖e m‖ ≤ ρ ^ t * B + ε / 2 := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have hm₀ : M₀ ≤ m := le_trans hM₁_M₀ (by simpa using hm)
      have hb : ‖e m‖ ≤ B := hbound m hm₀
      simp only [pow_zero, one_mul]
      linarith
    | succ t ih =>
      intro m hm
      have hm_ge_d : d ≤ m := by
        have : (t + 1) * d = t * d + d := Nat.succ_mul t d
        omega
      let m' : ℕ := m - d
      have hm'_add : m' + d = m := Nat.sub_add_cancel hm_ge_d
      have hm'_ge : M₁ + t * d ≤ m' := by
        have : (t + 1) * d = t * d + d := Nat.succ_mul t d
        omega
      have hm'_M₁ : M₁ ≤ m' := le_trans (Nat.le_add_right _ _) hm'_ge
      have hC_nonneg : 0 ≤ ρ ^ t * B + ε / 2 := by positivity
      have hstep_m' : ‖e (m' + d)‖ ≤ ρ * (ρ ^ t * B + ε / 2) + ‖δ m'‖ := by
        apply hstep m' (le_trans hM₁_M₀ hm'_M₁) (ρ ^ t * B + ε / 2) hC_nonneg
        intro j
        exact ih (m' + j) (le_trans hm'_ge (Nat.le_add_right _ _))
      have hδ_m' : ‖δ m'‖ ≤ (1 - ρ) * (ε / 2) := hM₁_δ m' hm'_M₁
      rw [← hm'_add]
      calc
        ‖e (m' + d)‖ ≤ ρ * (ρ ^ t * B + ε / 2) + ‖δ m'‖ := hstep_m'
        _ ≤ ρ * (ρ ^ t * B + ε / 2) + (1 - ρ) * (ε / 2) := by linarith
        _ = ρ ^ (t + 1) * B + ε / 2 := by ring
  have hpow : Tendsto (fun t : ℕ ↦ ρ ^ t * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const B
  obtain ⟨t, ht⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨M₁ + t * d, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hdecay t m hm) (by linarith)

/-- First-order scalar specialization of `Filter.tendsto_of_contractive_linear_recurrence`:
if `u (m + 1) = a m * u m + c m` eventually with `a m → La`, `|La| < 1`, and `c m → Lc`,
then `u m → Lc / (1 - La)`. -/
theorem tendsto_of_contractive_recurrence_one
    {u a c : ℕ → ℝ} {La Lc : ℝ}
    (ha : Tendsto a atTop (𝓝 La))
    (hc : Tendsto c atTop (𝓝 Lc))
    (hnorm : |La| < 1)
    (hrec : ∀ᶠ m in atTop, u (m + 1) = a m * u m + c m) :
    Tendsto u atTop (𝓝 (Lc / (1 - La))) := by
  have h := tendsto_of_contractive_linear_recurrence (d := 1)
    (a := fun m _ ↦ a m) (La := fun _ ↦ La)
    (fun _ ↦ ha) hc (by simpa using hnorm) (by simpa using hrec)
  simpa [div_eq_inv_mul] using h

/-- Second-order scalar specialization of `Filter.tendsto_of_contractive_linear_recurrence`:
if `u (m + 2) = a₁ m * u (m + 1) + a₀ m * u m + c m` eventually with `a₁ m → L₁`,
`a₀ m → L₀`, `|L₁| + |L₀| < 1`, and `c m → Lc`, then
`u m → Lc / (1 - L₁ - L₀)`. -/
theorem tendsto_of_contractive_recurrence_two
    {u a₁ a₀ c : ℕ → ℝ} {L₁ L₀ Lc : ℝ}
    (ha₁ : Tendsto a₁ atTop (𝓝 L₁))
    (ha₀ : Tendsto a₀ atTop (𝓝 L₀))
    (hc : Tendsto c atTop (𝓝 Lc))
    (hnorm : |L₁| + |L₀| < 1)
    (hrec : ∀ᶠ m in atTop, u (m + 2) = a₁ m * u (m + 1) + a₀ m * u m + c m) :
    Tendsto u atTop (𝓝 (Lc / (1 - L₁ - L₀))) := by
  have ha : ∀ j : Fin 2, Tendsto (fun m ↦ (![a₀ m, a₁ m] : Fin 2 → ℝ) j) atTop
      (𝓝 ((![L₀, L₁] : Fin 2 → ℝ) j)) := by
    intro j
    fin_cases j
    · simpa using ha₀
    · simpa using ha₁
  have hnorm' : ∑ j : Fin 2, |((![L₀, L₁] : Fin 2 → ℝ) j)| < 1 := by
    simpa [Fin.sum_univ_two, add_comm] using hnorm
  have hrec' : ∀ᶠ m in atTop,
      u (m + 2) = ∑ j : Fin 2, (![a₀ m, a₁ m] : Fin 2 → ℝ) j • u (m + j) + c m := by
    refine hrec.mono fun m hm ↦ ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have h := tendsto_of_contractive_linear_recurrence ha hc hnorm' hrec'
  have hlim : (1 - ∑ j : Fin 2, (![L₀, L₁] : Fin 2 → ℝ) j)⁻¹ • Lc =
      Lc / (1 - L₁ - L₀) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  rwa [hlim] at h

/-- Fourth-order scalar specialization of `Filter.tendsto_of_contractive_linear_recurrence`
with vanishing `u (m + 1)` coefficient: if
`u (m + 4) = a₃ m * u (m + 3) + a₂ m * u (m + 2) + a₀ m * u m + c m` eventually with
`a₃ m → L₃`, `a₂ m → L₂`, `a₀ m → L₀`, `|L₃| + |L₂| + |L₀| < 1`, and
`c m → Lc`, then `u m → Lc / (1 - L₃ - L₂ - L₀)`. -/
theorem tendsto_of_contractive_recurrence_four
    {u a₃ a₂ a₀ c : ℕ → ℝ} {L₃ L₂ L₀ Lc : ℝ}
    (ha₃ : Tendsto a₃ atTop (𝓝 L₃))
    (ha₂ : Tendsto a₂ atTop (𝓝 L₂))
    (ha₀ : Tendsto a₀ atTop (𝓝 L₀))
    (hc : Tendsto c atTop (𝓝 Lc))
    (hnorm : |L₃| + |L₂| + |L₀| < 1)
    (hrec : ∀ᶠ m in atTop,
      u (m + 4) = a₃ m * u (m + 3) + a₂ m * u (m + 2) + a₀ m * u m + c m) :
    Tendsto u atTop (𝓝 (Lc / (1 - L₃ - L₂ - L₀))) := by
  have ha :
      ∀ j : Fin 4, Tendsto (fun m ↦ (![a₀ m, 0, a₂ m, a₃ m] : Fin 4 → ℝ) j) atTop
        (𝓝 ((![L₀, 0, L₂, L₃] : Fin 4 → ℝ) j)) := by
    intro j
    fin_cases j
    · simpa using ha₀
    · simp
    · simpa using ha₂
    · simpa using ha₃
  have hnorm' : ∑ j : Fin 4, |((![L₀, 0, L₂, L₃] : Fin 4 → ℝ) j)| < 1 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_zero]
    linarith
  have hrec' : ∀ᶠ m in atTop,
      u (m + 4) =
        ∑ j : Fin 4, (![a₀ m, 0, a₂ m, a₃ m] : Fin 4 → ℝ) j • u (m + j) + c m := by
    refine hrec.mono fun m hm ↦ ?_
    simp only [Fin.sum_univ_four, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h3]
    linarith
  have h := tendsto_of_contractive_linear_recurrence ha hc hnorm' hrec'
  have hlim : (1 - ∑ j : Fin 4, (![L₀, 0, L₂, L₃] : Fin 4 → ℝ) j)⁻¹ • Lc =
      Lc / (1 - L₃ - L₂ - L₀) := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_eq_mul]
    ring
  rwa [hlim] at h

/-- Sharpness witness for `Filter.tendsto_of_contractive_linear_recurrence` at the boundary
`|La| = 1`: the sequence `u m = (m : ℝ)` satisfies `u (m + 1) = 1 * u m + 1` for all `m : ℕ`
with constant forcing `1`, yet fails to converge to any real limit. -/
theorem exists_divergent_unit_recurrence :
    ∃ u : ℕ → ℝ, (∀ m, u (m + 1) = (1 : ℝ) * u m + 1) ∧
      ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  refine ⟨fun m ↦ (m : ℝ), fun m ↦ ?_, ?_⟩
  · push_cast
    ring
  · rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop L hL

end ContractiveRecurrence

/-! ### Simple-pole left-limit ratio -/

section SimplePoleRatio

/-- Ratio limit for two real functions with matching simple-pole factor `r - z` as `z → r⁻`:
if `(r - z) * f z → Lf` and `(r - z) * g z → Lg` with `Lg ≠ 0` along
`nhdsWithin r (Set.Iio r)`, then `f z / g z → Lf / Lg` along `nhdsWithin r (Set.Iio r)`. -/
theorem tendsto_div_of_mul_sub_tendsto {f g : ℝ → ℝ} {r Lf Lg : ℝ}
    (hf : Tendsto (fun z ↦ (r - z) * f z) (nhdsWithin r (Set.Iio r)) (𝓝 Lf))
    (hg : Tendsto (fun z ↦ (r - z) * g z) (nhdsWithin r (Set.Iio r)) (𝓝 Lg))
    (hLg : Lg ≠ 0) :
    Tendsto (fun z ↦ f z / g z) (nhdsWithin r (Set.Iio r)) (𝓝 (Lf / Lg)) := by
  refine (hf.div hg hLg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_div_mul_left (f z) (g z) (sub_ne_zero.mpr (ne_of_gt hz))

end SimplePoleRatio

end Filter

/-! ### Finite discrete tail-sum identities -/

namespace Finset

section DiscreteTailSum

/-- Finite summation-by-parts tail identity for a cumulative sequence `F : ℕ → R` in any ring
`R`: `∑ k ∈ Finset.range (N + 1), (k : R) * (F k - (if k = 0 then 0 else F (k - 1)))` equals
`∑ k ∈ Finset.range N, (F N - F k)`. -/
theorem sum_range_mul_diff_eq_sum_sub {R : Type*} [Ring R] (F : ℕ → R) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : R) * (F k - (if k = 0 then 0 else F (k - 1))) =
      ∑ k ∈ Finset.range N, (F N - F k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsplit :
        ∑ k ∈ Finset.range N, (F (N + 1) - F k) =
          (N : R) * (F (N + 1) - F N) + ∑ k ∈ Finset.range N, (F N - F k) := by
      have hterm : ∀ k ∈ Finset.range N,
          F (N + 1) - F k = (F (N + 1) - F N) + (F N - F k) := fun k _ ↦ by abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    abel

/-- Finite discrete tail-sum expectation identity for a sequence `p : ℕ → R` in any ring `R`:
`∑ k ∈ Finset.range (N + 1), (k : R) * p k` equals the finite sum over `k ∈ Finset.range N`
of `(∑ j ∈ Finset.range (N + 1), p j) - ∑ j ∈ Finset.range (k + 1), p j`. -/
theorem sum_range_mul_eq_sum_range_tail {R : Type*} [Ring R] (p : ℕ → R) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : R) * p k =
      ∑ k ∈ Finset.range N,
        ((∑ j ∈ Finset.range (N + 1), p j) - ∑ j ∈ Finset.range (k + 1), p j) := by
  let F : ℕ → R := fun k ↦ ∑ j ∈ Finset.range (k + 1), p j
  have hdiff : ∀ k ∈ Finset.range (N + 1),
      (k : R) * p k = (k : R) * (F k - (if k = 0 then 0 else F (k - 1))) := by
    intro k _
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, F]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [Finset.sum_congr rfl hdiff]
  exact sum_range_mul_diff_eq_sum_sub F N

end DiscreteTailSum

end Finset

/-! ### Infinite nonnegative discrete tail-sum identities -/

namespace Real

section InfiniteTailSum

/-- Discrete tail-sum expectation identity for nonnegative real series: if `p : ℕ → ℝ`
satisfies `0 ≤ p k` for all `k`, `HasSum p S`, and `Summable (fun k : ℕ ↦ (k : ℝ) * p k)`,
then the tail sums `S - ∑ j ∈ Finset.range (k + 1), p j` have sum
`∑' k : ℕ, (k : ℝ) * p k`. -/
theorem hasSum_tail_sum_of_summable_mul {p : ℕ → ℝ} {S : ℝ}
    (hp : ∀ k, 0 ≤ p k)
    (hS : HasSum p S)
    (hmul : Summable (fun k : ℕ ↦ (k : ℝ) * p k)) :
    HasSum (fun k ↦ S - ∑ j ∈ Finset.range (k + 1), p j) (∑' k : ℕ, (k : ℝ) * p k) := by
  let t : ℕ → ℝ := fun k ↦ S - ∑ j ∈ Finset.range (k + 1), p j
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦
    sub_nonneg.mpr (sum_le_hasSum (Finset.range (k + 1)) (fun j _ ↦ hp j) hS)
  rw [hasSum_iff_tendsto_nat_of_nonneg ht_nonneg]
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, t k =
        (N : ℝ) * t N + ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k := by
    intro N
    rw [Finset.sum_range_mul_eq_sum_range_tail]
    have hsplit : ∀ k ∈ Finset.range N,
        t k = t N +
          ((∑ j ∈ Finset.range (N + 1), p j) - ∑ j ∈ Finset.range (k + 1), p j) := by
      intro k _
      dsimp [t]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hmul_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k) atTop
        (𝓝 (∑' k : ℕ, (k : ℝ) * p k)) :=
    hmul.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htail_le : ∀ N : ℕ,
      (N : ℝ) * t N ≤
        (∑' k : ℕ, (k : ℝ) * p k) - ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k := by
    intro N
    have hleft :
        Tendsto (fun M : ℕ ↦ (N : ℝ) * (∑ j ∈ Finset.range M, p j -
            ∑ j ∈ Finset.range (N + 1), p j)) atTop (𝓝 ((N : ℝ) * t N)) :=
      (hS.tendsto_sum_nat.sub tendsto_const_nhds).const_mul (N : ℝ)
    have hright :
        Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (j : ℝ) * p j -
            ∑ j ∈ Finset.range (N + 1), (j : ℝ) * p j) atTop
          (𝓝 ((∑' k : ℕ, (k : ℝ) * p k) -
            ∑ j ∈ Finset.range (N + 1), (j : ℝ) * p j)) :=
      hmul.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hleft hright ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    rw [← Finset.sum_Ico_eq_sub _ hM, ← Finset.sum_Ico_eq_sub _ hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hNj : (N : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ N) (Finset.mem_Ico.mp hj).1
    exact mul_le_mul_of_nonneg_right hNj (hp j)
  have htail_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ) * t N) atTop (𝓝 0) := by
    have hrhs : Tendsto
        (fun N : ℕ ↦ (∑' k : ℕ, (k : ℝ) * p k) -
          ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, (k : ℝ) * p k)).sub hmul_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun N ↦ mul_nonneg (Nat.cast_nonneg N) (ht_nonneg N)) htail_le
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ (N : ℝ) * t N + ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k)
        atTop (𝓝 (∑' k : ℕ, (k : ℝ) * p k)) := by
    simpa using htail_tendsto.add hmul_tendsto
  exact hsum_tendsto.congr fun N ↦ (hpartial N).symm

/-- Tail-sum expectation formula for a discrete probability mass function on `ℕ`:
if `0 ≤ p k` for all `k`, `HasSum p 1`, and `Summable (fun k : ℕ ↦ (k : ℝ) * p k)`, then
`∑' k : ℕ, (k : ℝ) * p k = ∑' k, (1 - ∑ j ∈ Finset.range (k + 1), p j)`. -/
theorem tsum_mul_eq_tsum_one_sub_partial_sum {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k)
    (hS : HasSum p 1)
    (hmul : Summable (fun k : ℕ ↦ (k : ℝ) * p k)) :
    ∑' k : ℕ, (k : ℝ) * p k = ∑' k, (1 - ∑ j ∈ Finset.range (k + 1), p j) :=
  (hasSum_tail_sum_of_summable_mul hp hS hmul).tsum_eq.symm

end InfiniteTailSum

end Real
