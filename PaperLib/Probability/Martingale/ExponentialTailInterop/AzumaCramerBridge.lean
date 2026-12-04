/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.AntitoneLimit
public import TauCeti.Probability.Martingale.Reverse
public import PaperLib.Probability.Martingale.Azuma
public import PaperLib.Probability.LargeDeviations.ContractionCramerInterop.RateContractionVaradhan
public import Mathlib.Probability.Martingale.OptionalStopping
import PaperLib.Probability.Martingale.Concentration

/-!
# Exponential Supermartingale Tails, Azuma Quadratic-Rate LDP Bounds, and Antitone Limits

This module bridges the martingale foundations in
`TauCeti.Probability.Martingale.{Basic,AntitoneLimit,Reverse}`
and the Azuma–Hoeffding inequalities in `PaperLib.Probability.Martingale.Azuma` with the
large-deviation rate-function and contraction framework in
`PaperLib.Probability.LargeDeviations.ContractionCramerInterop.RateContractionVaradhan`.

## Main definitions

* `ProbabilityTheory.LdpMartingaleInterop.azumaExpProcess`: the discrete Doléans–Dade exponential
  process `n ↦ exp (lam * (X n - X 0) - lam^2 / 2 * ∑_{k < n} (b k)^2)` associated with a process
  `X` and variance-proxy sequence `b`.
* `ProbabilityTheory.LdpMartingaleInterop.quadraticRate`: the sub-Gaussian quadratic rate function
  `x ↦ x^2 / (2 c^2)` for `c ≠ 0` and `diracIndicatorRate 0` for `c = 0`.

## Main results

* `ProbabilityTheory.LdpMartingaleInterop.supermartingale_azumaExpProcess`: for a bounded-difference
  supermartingale `X` and `lam ≥ 0`, `azumaExpProcess X b lam` is a discrete supermartingale.
* `ProbabilityTheory.LdpMartingaleInterop.exponentialSupermartingale_ville_tail_le`: Ville's
  maximal tail bound `P(∃ n, a ≤ Y n) ≤ exp(-a)` for any exponential supermartingale `exp (Y n)`
  with initial expectation at most `1`, together with finite-horizon maximal Azuma–Hoeffding tails.
* `ProbabilityTheory.LdpMartingaleInterop.isGoodRateFunction_quadraticRate` and
  `ProbabilityTheory.LdpMartingaleInterop.quadraticRate_eq_banachCramerRate_gaussian`: goodness of
  `quadraticRate c` and identification with the 1-D Gaussian Banach–Cramér rate.
* `ProbabilityTheory.LdpMartingaleInterop.azuma_quadraticRate_ldpUpperBound` and
  `ProbabilityTheory.LdpMartingaleInterop.azuma_rate_ge_quadraticRate`: closed-set large-deviation
  upper bound with `quadraticRate c` for bounded-difference martingale averages, implying
  `I(x) ≥ x^2 / (2 c^2)` for any LDP rate function `I` of the martingale averages.
* `ProbabilityTheory.LdpMartingaleInterop.antitoneLimit_optionalStopping_monotone`: links the
  a.e. antitone-filtration limit from `TauCeti.Probability.Martingale.AntitoneLimit` to optional
  stopping monotonicity of the time-reversed conditional-expectation norm submartingale.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Math. J. 19 (1967),
  357–367.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, §1.2 and §4.2.
* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars, Paris, 1939.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory.LdpMartingaleInterop

/-! ### Discrete exponential Doléans–Dade supermartingale and Ville maximal tails -/

section ExponentialVille

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The discrete Doléans–Dade exponential process associated with a real process `X`, increment
bounds `b : ℕ → ℝ≥0`, and exponential tilt `lam : ℝ`:
`azumaExpProcess X b lam n ω = exp (lam * (X n ω - X 0 ω) - lam^2 / 2 * ∑ k < n, (b k)^2)`. -/
noncomputable def azumaExpProcess (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (X n ω - X 0 ω) - lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2)

/-- Definitional unfolding of `azumaExpProcess`. -/
theorem azumaExpProcess_def (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) :
    azumaExpProcess X b lam = fun n ω =>
      Real.exp (lam * (X n ω - X 0 ω) - lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2) := by
  rfl

/-- Pointwise evaluation of `azumaExpProcess`. -/
theorem azumaExpProcess_apply (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (n : ℕ) (ω : Ω) :
    azumaExpProcess X b lam n ω =
      Real.exp (lam * (X n ω - X 0 ω) - lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2) := by
  rfl

/-- At time `0`, the Azuma exponential process equals `1`. -/
@[simp]
theorem azumaExpProcess_zero (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (ω : Ω) :
    azumaExpProcess X b lam 0 ω = 1 := by
  simp [azumaExpProcess_apply]

/-- At tilt `lam = 0`, the Azuma exponential process equals `1`. -/
@[simp]
theorem azumaExpProcess_zero_lam (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    azumaExpProcess X b 0 n ω = 1 := by
  simp [azumaExpProcess_apply]

/-- The Azuma exponential process is strictly positive everywhere. -/
theorem azumaExpProcess_pos (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < azumaExpProcess X b lam n ω := by
  rw [azumaExpProcess_apply]
  exact Real.exp_pos _

/-- The Azuma exponential process is nonnegative everywhere. -/
theorem azumaExpProcess_nonneg (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ azumaExpProcess X b lam n ω :=
  (azumaExpProcess_pos X b lam n ω).le

/-- Multiplicative Doléans–Dade step recursion for `azumaExpProcess`. -/
theorem azumaExpProcess_succ (X : ℕ → Ω → ℝ) (b : ℕ → ℝ≥0) (lam : ℝ) (n : ℕ) (ω : Ω) :
    azumaExpProcess X b lam (n + 1) ω =
      azumaExpProcess X b lam n ω *
        Real.exp (lam * (X (n + 1) ω - X n ω) - lam ^ 2 * (b n : ℝ) ^ 2 / 2) := by
  rw [azumaExpProcess_apply, azumaExpProcess_apply, ← Real.exp_add, Finset.sum_range_succ]
  congr 1
  ring

private lemma integrable_azumaExpProcess [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) {b : ℕ → ℝ≥0}
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    Integrable (azumaExpProcess X b lam n) μ := by
  have hdiff : StronglyMeasurable[ℱ n] (fun ω => X n ω - X 0 ω) :=
    (hX n).sub ((hX 0).mono (ℱ.mono (Nat.zero_le n)))
  have hmeas : AEStronglyMeasurable (azumaExpProcess X b lam n) μ := by
    have hsm : StronglyMeasurable[ℱ n] (azumaExpProcess X b lam n) := by
      rw [azumaExpProcess_def]
      exact Real.continuous_exp.comp_stronglyMeasurable
        ((hdiff.const_mul lam).sub stronglyMeasurable_const)
    exact (hsm.mono (ℱ.le n)).aestronglyMeasurable
  have htel : ∀ (m : ℕ) (ω : Ω),
      X m ω - X 0 ω = ∑ k ∈ Finset.range m, (X (k + 1) ω - X k ω) := by
    intro m ω
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  refine Integrable.of_bound hmeas (Real.exp (lam * ∑ k ∈ Finset.range n, (b k : ℝ))) ?_
  have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range n, |X (k + 1) ω - X k ω| ≤ (b k : ℝ) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ => hbound k
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (azumaExpProcess_nonneg X b lam n ω), azumaExpProcess_apply,
    Real.exp_le_exp]
  have hvar : 0 ≤ lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg lam) (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle : X n ω - X 0 ω ≤ ∑ k ∈ Finset.range n, (b k : ℝ) := by
    rw [htel n ω]
    exact Finset.sum_le_sum fun k hk => (le_abs_self _).trans (hω k hk)
  have hmul := mul_le_mul_of_nonneg_left hle hlam
  linarith

/-- **Doléans–Dade Exponential Supermartingale**: if `X` is a supermartingale on a probability
space with bounded increments `|X (k + 1) - X k| ≤ b k` almost surely for all `k`, then for every
`lam ≥ 0` the process `azumaExpProcess X b lam` is a supermartingale with respect to `(ℱ, μ)`. -/
theorem supermartingale_azumaExpProcess [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) {b : ℕ → ℝ≥0}
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Supermartingale (azumaExpProcess X b lam) ℱ μ := by
  have hadp : StronglyAdapted ℱ (azumaExpProcess X b lam) := fun n => by
    have hdiff : StronglyMeasurable[ℱ n] (fun ω => X n ω - X 0 ω) :=
      (hX.stronglyAdapted n).sub ((hX.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n)))
    rw [azumaExpProcess_def]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hdiff.const_mul lam).sub stronglyMeasurable_const)
  have hint : ∀ n, Integrable (azumaExpProcess X b lam n) μ :=
    integrable_azumaExpProcess hX.stronglyAdapted hbound hlam
  refine supermartingale_nat hadp hint fun k => ?_
  set c : ℝ := Real.exp (-(lam ^ 2 * (b k : ℝ) ^ 2 / 2))
  have hc_pos : 0 < c := Real.exp_pos _
  let g : Ω → ℝ := fun ω => Real.exp (lam * (X (k + 1) ω - X k ω) - lam ^ 2 * (b k : ℝ) ^ 2 / 2)
  have hstep : azumaExpProcess X b lam (k + 1) = azumaExpProcess X b lam k * g := by
    funext ω
    exact azumaExpProcess_succ X b lam k ω
  have hg_eq : g = c • fun ω => Real.exp (lam * (X (k + 1) ω - X k ω)) := by
    funext ω
    simp only [g, c, Pi.smul_apply, smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have hg_int : Integrable g μ := by
    have hdiff_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω => X (k + 1) ω - X k ω) :=
      (hX.stronglyAdapted (k + 1)).sub ((hX.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k)))
    have hg_meas : AEStronglyMeasurable g μ :=
      ((Real.continuous_exp.comp_stronglyMeasurable
        ((hdiff_sm.const_mul lam).sub stronglyMeasurable_const)).mono
        (ℱ.le (k + 1))).aestronglyMeasurable
    refine Integrable.of_bound hg_meas (Real.exp (lam * (b k : ℝ))) ?_
    filter_upwards [hbound k] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hle : X (k + 1) ω - X k ω ≤ (b k : ℝ) := (le_abs_self _).trans hω
    have hmul := mul_le_mul_of_nonneg_left hle hlam
    have hvar : 0 ≤ lam ^ 2 * (b k : ℝ) ^ 2 / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    linarith
  have hpull : μ[azumaExpProcess X b lam (k + 1) | ℱ k] =ᵐ[μ]
      azumaExpProcess X b lam k * μ[g | ℱ k] := by
    rw [hstep]
    exact condExp_mul_of_stronglyMeasurable_left (hadp k) (hstep ▸ hint (k + 1)) hg_int
  have hg_ce : μ[g | ℱ k] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    have hce_step := hX.condExp_exp_mul_sub_le (b k).coe_nonneg hlam (hbound k)
    have hconst : μ[g | ℱ k] =ᵐ[μ]
        c • μ[fun x => Real.exp (lam * (X (k + 1) x - X k x)) | ℱ k] := by
      rw [hg_eq]
      exact condExp_smul c (fun x => Real.exp (lam * (X (k + 1) x - X k x))) (ℱ k)
    filter_upwards [hconst, hce_step] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    calc
      c * μ[fun x => Real.exp (lam * (X (k + 1) x - X k x)) | ℱ k] ω
          ≤ c * Real.exp (lam ^ 2 * (b k : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 hc_pos.le
      _ = 1 := by
        simp only [c, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  filter_upwards [hpull, hg_ce] with ω h1 h2
  rw [h1, Pi.mul_apply]
  have hpos : 0 ≤ azumaExpProcess X b lam k ω := azumaExpProcess_nonneg X b lam k ω
  calc
    azumaExpProcess X b lam k ω * μ[g | ℱ k] ω ≤ azumaExpProcess X b lam k ω * 1 :=
      mul_le_mul_of_nonneg_left h2 hpos
    _ = azumaExpProcess X b lam k ω := mul_one _

/-- **Ville's Maximal Tail Inequality for Exponential Supermartingales**: if `exp (Y n)` is a
supermartingale on a probability space with `∫ exp (Y 0) ≤ 1`, then for every real threshold
`a : ℝ`, `μ.real {ω | ∃ n, a ≤ Y n ω} ≤ Real.exp (-a)`. -/
theorem exponentialSupermartingale_ville_tail_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} (hExp : Supermartingale (fun n ω => Real.exp (Y n ω)) ℱ μ)
    (h0 : ∫ ω, Real.exp (Y 0 ω) ∂μ ≤ 1) (a : ℝ) :
    μ.real {ω | ∃ n : ℕ, a ≤ Y n ω} ≤ Real.exp (-a) := by
  have hnonneg : ∀ n, 0 ≤ᵐ[μ] fun ω => Real.exp (Y n ω) :=
    fun _ => Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hville := hExp.measureReal_exists_ge_le_inv hnonneg h0 (Real.exp_pos a)
  have hset : {ω | ∃ n : ℕ, a ≤ Y n ω} = {ω | ∃ n : ℕ, Real.exp a ≤ Real.exp (Y n ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
  rw [hset]
  exact hville.trans_eq (by rw [one_div, Real.exp_neg])

/-- Anytime-valid Ville maximal tail bound for the Azuma–Hoeffding Doléans–Dade supermartingale. -/
theorem azumaExpProcess_ville_maximal_tail_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) {b : ℕ → ℝ≥0}
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    μ.real {ω | ∃ n : ℕ,
      a ≤ lam * (X n ω - X 0 ω) - lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2} ≤
      Real.exp (-a) := by
  have hExp : Supermartingale
      (fun n ω => Real.exp (lam * (X n ω - X 0 ω) -
        lam ^ 2 / 2 * ∑ k ∈ Finset.range n, (b k : ℝ) ^ 2)) ℱ μ := by
    simpa only [azumaExpProcess_def] using supermartingale_azumaExpProcess hX hbound hlam
  have h0 : ∫ ω, Real.exp (lam * (X 0 ω - X 0 ω) -
      lam ^ 2 / 2 * ∑ k ∈ Finset.range 0, (b k : ℝ) ^ 2) ∂μ ≤ 1 := by
    simp [Measure.real]
  exact exponentialSupermartingale_ville_tail_le hExp h0 a

/-- **Finite-Horizon Maximal Azuma–Hoeffding Inequality (Supermartingale)**: via Ville's inequality
applied to `azumaExpProcess`, the running maximum over `k ≤ T` satisfies the exact same Gaussian
tail bound as the terminal value `X T - X 0`. -/
theorem supermartingale_maximal_tail_le_exp [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ T, ε ≤ X k ω - X 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * (T : ℝ) * c ^ 2)) := by
  by_cases hV : (T : ℝ) * c ^ 2 = 0
  · have hmul : 2 * (T : ℝ) * c ^ 2 = 0 := by
      calc
        2 * (T : ℝ) * c ^ 2 = 2 * ((T : ℝ) * c ^ 2) := by ring
        _ = 0 := by rw [hV, mul_zero]
    rw [hmul, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hV_pos : 0 < (T : ℝ) * c ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg c)) (Ne.symm hV)
    set lam : ℝ := ε / ((T : ℝ) * c ^ 2)
    have hlam : 0 ≤ lam := div_nonneg hε hV_pos.le
    let b : ℕ → ℝ≥0 := fun _ => ⟨c, hc⟩
    have hb : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ) := hbound
    set a : ℝ := ε ^ 2 / (2 * (T : ℝ) * c ^ 2)
    have hville := azumaExpProcess_ville_maximal_tail_le hX hb hlam a
    have hsub : {ω | ∃ k ≤ T, ε ≤ X k ω - X 0 ω} ⊆
        {ω | ∃ n : ℕ, a ≤ lam * (X n ω - X 0 ω) -
          lam ^ 2 / 2 * ∑ j ∈ Finset.range n, (b j : ℝ) ^ 2} := by
      rintro ω ⟨k, hkT, hkε⟩
      refine ⟨k, ?_⟩
      have hsum : ∑ j ∈ Finset.range k, (b j : ℝ) ^ 2 = (k : ℝ) * c ^ 2 := by
        simp only [b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl
      rw [hsum]
      have hk_le : (k : ℝ) * c ^ 2 ≤ (T : ℝ) * c ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkT) (sq_nonneg c)
      have h1 : lam * ε ≤ lam * (X k ω - X 0 ω) := mul_le_mul_of_nonneg_left hkε hlam
      have h2 : lam ^ 2 / 2 * ((k : ℝ) * c ^ 2) ≤ lam ^ 2 / 2 * ((T : ℝ) * c ^ 2) :=
        mul_le_mul_of_nonneg_left hk_le (div_nonneg (sq_nonneg lam) (by norm_num))
      have ha_eq : a = lam * ε - lam ^ 2 / 2 * ((T : ℝ) * c ^ 2) := by
        dsimp only [a, lam]
        field_simp [hV_pos.ne']
        ring
      linarith
    have hneg_a : -a = -ε ^ 2 / (2 * (T : ℝ) * c ^ 2) := by
      dsimp only [a]
      ring
    exact (measureReal_mono hsub).trans (hville.trans_eq (by rw [hneg_a]))

/-- **Two-Sided Finite-Horizon Maximal Azuma–Hoeffding Inequality (Martingale)**: for a martingale
with increments bounded by `c ≥ 0`,
`μ.real {ω | ∃ k ≤ T, ε ≤ |X k ω - X 0 ω|} ≤ 2 * exp(-ε^2 / (2 T c^2))`. -/
theorem martingale_maximal_abs_tail_le_exp [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ T, ε ≤ |X k ω - X 0 ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (T : ℝ) * c ^ 2)) := by
  have hbound_neg : ∀ k, ∀ᵐ ω ∂μ, |(-X) (k + 1) ω - (-X) k ω| ≤ c :=
    fun k => (hbound k).mono fun _ hω => by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have hpos := supermartingale_maximal_tail_le_exp hX.supermartingale hc hbound T hε
  have hneg := supermartingale_maximal_tail_le_exp hX.neg.supermartingale hc hbound_neg T hε
  have hsub : {ω | ∃ k ≤ T, ε ≤ |X k ω - X 0 ω|} ⊆
      {ω | ∃ k ≤ T, ε ≤ X k ω - X 0 ω} ∪ {ω | ∃ k ≤ T, ε ≤ (-X) k ω - (-X) 0 ω} := by
    rintro ω ⟨k, hkT, hkε⟩
    rcases le_abs.mp hkε with h | h
    · exact Or.inl ⟨k, hkT, h⟩
    · exact Or.inr ⟨k, hkT, by simp only [Pi.neg_apply]; linarith⟩
  calc
    μ.real {ω | ∃ k ≤ T, ε ≤ |X k ω - X 0 ω|}
        ≤ μ.real ({ω | ∃ k ≤ T, ε ≤ X k ω - X 0 ω} ∪
            {ω | ∃ k ≤ T, ε ≤ (-X) k ω - (-X) 0 ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ k ≤ T, ε ≤ X k ω - X 0 ω} +
          μ.real {ω | ∃ k ≤ T, ε ≤ (-X) k ω - (-X) 0 ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (T : ℝ) * c ^ 2)) +
          Real.exp (-ε ^ 2 / (2 * (T : ℝ) * c ^ 2)) := add_le_add hpos hneg
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (T : ℝ) * c ^ 2)) := by ring

end ExponentialVille

/-! ### Quadratic sub-Gaussian rate function and Azuma LDP upper bounds -/

section QuadraticRateLdp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The canonical sub-Gaussian quadratic rate function on `ℝ` with scale parameter `c : ℝ`:
equal to `ENNReal.ofReal (x ^ 2 / (2 * c ^ 2))` for `c ≠ 0` and `diracIndicatorRate 0 x` for
`c = 0`. -/
noncomputable def quadraticRate (c : ℝ) (x : ℝ) : ℝ≥0∞ :=
  if c = 0 then diracIndicatorRate 0 x else ENNReal.ofReal (x ^ 2 / (2 * c ^ 2))

/-- Definitional unfolding of `quadraticRate`. -/
theorem quadraticRate_def (c : ℝ) :
    quadraticRate c = fun x =>
      if c = 0 then diracIndicatorRate 0 x else ENNReal.ofReal (x ^ 2 / (2 * c ^ 2)) := by
  rfl

/-- Pointwise evaluation of `quadraticRate`. -/
theorem quadraticRate_apply (c x : ℝ) :
    quadraticRate c x =
      if c = 0 then diracIndicatorRate 0 x else ENNReal.ofReal (x ^ 2 / (2 * c ^ 2)) := by
  rfl

/-- At scale `c = 0`, `quadraticRate 0` is the Dirac indicator rate at `0`. -/
@[simp]
theorem quadraticRate_zero_scale : quadraticRate 0 = diracIndicatorRate 0 := by
  funext x
  simp [quadraticRate_apply]

/-- At nonzero scale `c ≠ 0`, `quadraticRate c x = ENNReal.ofReal (x ^ 2 / (2 * c ^ 2))`. -/
theorem quadraticRate_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    quadraticRate c x = ENNReal.ofReal (x ^ 2 / (2 * c ^ 2)) := by
  simp [quadraticRate_apply, hc]

/-- `quadraticRate c` vanishes at `0` for every scale `c`. -/
@[simp]
theorem quadraticRate_zero_arg (c : ℝ) : quadraticRate c 0 = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [quadraticRate_of_ne_zero hc]

/-- `quadraticRate c` is even: `quadraticRate c (-x) = quadraticRate c x`. -/
@[simp]
theorem quadraticRate_neg (c x : ℝ) : quadraticRate c (-x) = quadraticRate c x := by
  by_cases hc : c = 0
  · subst hc
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, neg_ne_zero.mpr hx]
  · simp [quadraticRate_of_ne_zero hc]

/-- `quadraticRate c` depends only on `|x|`. -/
@[simp]
theorem quadraticRate_abs (c x : ℝ) : quadraticRate c |x| = quadraticRate c x := by
  by_cases hc : c = 0
  · subst hc
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, abs_ne_zero.mpr hx]
  · simp [quadraticRate_of_ne_zero hc, sq_abs]

/-- `quadraticRate c` is monotone in `|x|`. -/
theorem quadraticRate_mono_abs (c : ℝ) {x y : ℝ} (hxy : |x| ≤ |y|) :
    quadraticRate c x ≤ quadraticRate c y := by
  by_cases hc : c = 0
  · subst hc
    by_cases hx : x = 0
    · simp [hx]
    · have hy : y ≠ 0 := by
        intro hy0
        rw [hy0, abs_zero] at hxy
        exact hx (abs_eq_zero.mp (le_antisymm hxy (abs_nonneg x)))
      simp [hx, hy]
  · rw [quadraticRate_of_ne_zero hc, quadraticRate_of_ne_zero hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : x ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs x, ← sq_abs y]
      exact sq_le_sq' (by linarith [abs_nonneg x]) hxy
    exact div_le_div_of_nonneg_right hsq (by positivity)

/-- `quadraticRate` is antitone in the nonnegative scale parameter `c`. -/
theorem quadraticRate_anti_scale {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) (x : ℝ) :
    quadraticRate c₂ x ≤ quadraticRate c₁ x := by
  by_cases h1 : c₁ = 0
  · subst h1
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  · have h1_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
    have h2_pos : 0 < c₂ := lt_of_lt_of_le h1_pos hle
    rw [quadraticRate_of_ne_zero h2_pos.ne', quadraticRate_of_ne_zero h1]
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) ?_
    have hsq : c₁ ^ 2 ≤ c₂ ^ 2 := sq_le_sq' (by linarith) hle
    linarith

/-- `quadraticRate c` is a good rate function on `ℝ` for every scale `c : ℝ`. -/
theorem isGoodRateFunction_quadraticRate (c : ℝ) : IsGoodRateFunction (quadraticRate c) := by
  by_cases hc : c = 0
  · subst hc
    rw [quadraticRate_zero_scale]
    exact isGoodRateFunction_diracIndicatorRate 0
  · have hcont : Continuous (quadraticRate c) := by
      have heq : quadraticRate c = fun x : ℝ => ENNReal.ofReal (x ^ 2 / (2 * c ^ 2)) := by
        funext x
        exact quadraticRate_of_ne_zero hc x
      rw [heq]
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    refine ⟨hcont.lowerSemicontinuous, fun α hα => ?_⟩
    have hclosed : IsClosed {x : ℝ | quadraticRate c x ≤ α} :=
      lowerSemicontinuous_iff_isClosed_preimage.mp hcont.lowerSemicontinuous α
    set R : ℝ := Real.sqrt (2 * c ^ 2 * α.toReal)
    have hsub : {x : ℝ | quadraticRate c x ≤ α} ⊆ Set.Icc (-R) R := by
      intro x hx
      rw [Set.mem_ofPred_eq, quadraticRate_of_ne_zero hc] at hx
      have hreal : x ^ 2 / (2 * c ^ 2) ≤ α.toReal := by
        have hmono := ENNReal.toReal_mono hα hx
        rwa [ENNReal.toReal_ofReal (by positivity)] at hmono
      have hc2_pos : 0 < 2 * c ^ 2 := by positivity
      have hx2 : x ^ 2 ≤ 2 * c ^ 2 * α.toReal := by
        linarith [(div_le_iff₀ hc2_pos).mp hreal]
      have habs : |x| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hx2
      exact abs_le.mp habs
    exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Identification of `quadraticRate c` (`c > 0`) with the Banach–Cramér rate function of a
centered 1-D Gaussian measure of variance `c ^ 2`. -/
theorem quadraticRate_eq_banachCramerRate_gaussian {c : ℝ} (hc : 0 < c) (x : ℝ) :
    quadraticRate c x =
      banachCramerRate ((gaussianReal (0 : ℝ) ⟨c ^ 2, sq_nonneg c⟩).map euclideanFinOneEquiv)
        (euclideanFinOneEquiv x) := by
  have hv : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hval : c ^ 2 = 0 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact hc.ne' (sq_eq_zero_iff.mp hval)
  rw [banachCramerRate_euclideanFinOne_gaussianReal 0 hv, quadraticRate_of_ne_zero hc.ne']
  rw [euclideanFinOneEquiv_apply x 0]
  simp only [sub_zero]
  rfl

/-- The infimum of `quadraticRate c` over `{x | a ≤ |x|}` (`0 ≤ a`) equals `quadraticRate c a`. -/
theorem iInf_quadraticRate_abs_ge (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨅ x ∈ {y : ℝ | a ≤ |y|}, quadraticRate c x) = quadraticRate c a := by
  refine le_antisymm ?_ ?_
  · exact iInf₂_le a (by simp [abs_of_nonneg ha])
  · refine le_iInf₂ fun x hx => ?_
    rw [Set.mem_ofPred_eq] at hx
    exact quadraticRate_mono_abs c (by rwa [abs_of_nonneg ha])

/-- **Non-Asymptotic Azuma Quadratic-Rate Tail Bound**: for a martingale `X` on a probability
space with increments `|X (k + 1) - X k| ≤ c` a.e. (`0 < c`), every horizon `n ≥ 1` and threshold
`a ≥ 0` satisfy the non-asymptotic exponential decay bound governed by `quadraticRate c a`. -/
theorem azuma_nonasymptotic_tail_quadraticRate_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|}) ≤
      (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) - (quadraticRate c a : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hna_nonneg : 0 ≤ (n : ℝ) * a := mul_nonneg hn_pos.le ha
  have hsub : {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|} ⊆
      {ω | (n : ℝ) * a ≤ X n ω - X 0 ω} ∪ {ω | X n ω - X 0 ω ≤ -((n : ℝ) * a)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hω
    have hω' : (n : ℝ) * a ≤ |X n ω - X 0 ω| := by linarith
    rcases le_abs.mp hω' with h | h
    · exact Or.inl h
    · exact Or.inr (show X n ω - X 0 ω ≤ -((n : ℝ) * a) by linarith)
  have hpos := hX.supermartingale.measureReal_sub_ge_le_exp_const hc.le n
    (fun k _ => hbound k) hna_nonneg
  have hneg := hX.submartingale.measureReal_sub_le_neg_le_exp_const hc.le n
    (fun k _ => hbound k) hna_nonneg
  have hexp_eq : -((n : ℝ) * a) ^ 2 / (2 * (n : ℝ) * c ^ 2) =
      -((n : ℝ) * (a ^ 2 / (2 * c ^ 2))) := by
    field_simp [hn_pos.ne', hc.ne']
  have hmeas_real : μ.real {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|} ≤
      2 * Real.exp (-((n : ℝ) * (a ^ 2 / (2 * c ^ 2)))) := by
    calc
      μ.real {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|}
          ≤ μ.real ({ω | (n : ℝ) * a ≤ X n ω - X 0 ω} ∪
              {ω | X n ω - X 0 ω ≤ -((n : ℝ) * a)}) := measureReal_mono hsub
      _ ≤ μ.real {ω | (n : ℝ) * a ≤ X n ω - X 0 ω} +
            μ.real {ω | X n ω - X 0 ω ≤ -((n : ℝ) * a)} := measureReal_union_le _ _
      _ ≤ Real.exp (-((n : ℝ) * a) ^ 2 / (2 * (n : ℝ) * c ^ 2)) +
            Real.exp (-((n : ℝ) * a) ^ 2 / (2 * (n : ℝ) * c ^ 2)) := add_le_add hpos hneg
      _ = 2 * Real.exp (-((n : ℝ) * (a ^ 2 / (2 * c ^ 2)))) := by rw [hexp_eq]; ring
  have hmeas_enn : μ {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * (a ^ 2 / (2 * c ^ 2))))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hmeas_real
  have hlog : ENNReal.log (μ {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|}) ≤
      ((Real.log 2 - (n : ℝ) * (a ^ 2 / (2 * c ^ 2)) : ℝ) : EReal) := by
    refine (ENNReal.log_monotone hmeas_enn).trans ?_
    have hpos_rhs : 0 < 2 * Real.exp (-((n : ℝ) * (a ^ 2 / (2 * c ^ 2)))) := by positivity
    rw [ENNReal.log_ofReal_of_pos hpos_rhs, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp]
    have hring : Real.log 2 + -((n : ℝ) * (a ^ 2 / (2 * c ^ 2))) =
        Real.log 2 - (n : ℝ) * (a ^ 2 / (2 * c ^ 2)) := by ring
    rw [hring]
  have hinv_nonneg : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hlog hinv_nonneg
  have hqr_coe : (quadraticRate c a : EReal) = ((a ^ 2 / (2 * c ^ 2) : ℝ) : EReal) := by
    rw [quadraticRate_of_ne_zero hc.ne', EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity)]
  refine hmul.trans_eq ?_
  rw [hqr_coe, ← EReal.coe_mul, ← EReal.coe_sub]
  congr 1
  field_simp [hn_pos.ne']

/-- Auxiliary lemma: when `|X (k + 1) - X k| ≤ 0` a.e. for all `k`, `X n = X 0` a.e. for all `n`. -/
private lemma ae_eq_zero_diff_of_abs_le_zero {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ 0) (n : ℕ) :
    ∀ᵐ ω ∂μ, X n ω - X 0 ω = 0 := by
  induction n with
  | zero => exact Eventually.of_forall fun ω => sub_self (X 0 ω)
  | succ n ih =>
    filter_upwards [ih, hbound n] with ω h1 h2
    have hstep : X (n + 1) ω - X n ω = 0 :=
      abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    linarith

/-- **Azuma–Hoeffding Quadratic-Rate LDP Upper Bound**: for any martingale `X` on a probability
space with increments bounded almost surely by `c ≥ 0`, the laws of the sample averages
`(X n - X 0) / n` satisfy the full closed-set large-deviation upper bound at speed `1 / n` with
the good rate function `quadraticRate c`. -/
theorem azuma_quadraticRate_ldpUpperBound [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F)) atTop ≤
      -((⨅ x ∈ F, quadraticRate c x : ℝ≥0∞) : EReal) := by
  have hmeas_avg : ∀ n : ℕ, Measurable (fun ω => (X n ω - X 0 ω) / (n : ℝ)) := fun n =>
    ((((hX.stronglyAdapted n).mono (ℱ.le n)).sub
      ((hX.stronglyAdapted 0).mono (ℱ.le 0))).measurable).div_const (n : ℝ)
  by_cases h0F : (0 : ℝ) ∈ F
  · have hinf0 : (⨅ x ∈ F, quadraticRate c x) = 0 :=
      le_antisymm (iInf₂_le_of_le 0 h0F (by simp)) bot_le
    rw [hinf0]
    have hrhs : -((0 : ℝ≥0∞) : EReal) = 0 := by simp
    rw [hrhs]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    refine Eventually.of_forall fun n => ?_
    have hprob : IsProbabilityMeasure (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ))) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas_avg n).aemeasurable).mpr inferInstance
    have hle1 : μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F ≤ 1 := prob_le_one
    have hlog0 : ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F) ≤ 0 := by
      simpa [ENNReal.log_one] using ENNReal.log_monotone hle1
    have hε0 : (0 : EReal) ≤ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr ((n : ℝ≥0)⁻¹).coe_nonneg
    exact (mul_le_mul_of_nonneg_left hlog0 hε0).trans (by simp)
  · by_cases hFempty : F = ∅
    · subst hFempty
      have hinf_top : (⨅ x ∈ (∅ : Set ℝ), quadraticRate c x) = ∞ := by simp
      rw [hinf_top]
      have hEq : (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) ∅)) =ᶠ[atTop] fun _ => ⊥ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : EReal) < (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) := by
          have : (0 : ℝ) < (((n : ℝ≥0))⁻¹ : ℝ≥0) := by
            exact_mod_cast inv_pos.mpr (show (0 : ℝ≥0) < (n : ℝ≥0) by exact_mod_cast hn)
          exact EReal.coe_pos.mpr this
        simp only [measure_empty, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos hpos
      rw [limsup_congr hEq, limsup_const_bot]
      exact bot_le
    · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFempty
      by_cases hc0 : c = 0
      · subst hc0
        have hinf_top : (⨅ x ∈ F, quadraticRate 0 x) = ∞ := by
          refine le_antisymm le_top (le_iInf₂ fun x hx => ?_)
          have hx0 : x ≠ 0 := fun h => h0F (h ▸ hx)
          simp [hx0]
        rw [hinf_top]
        have hEq : (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F)) =ᶠ[atTop] fun _ => ⊥ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hmap0 : μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F = 0 := by
            rw [Measure.map_apply (hmeas_avg n) hF.measurableSet]
            refine measure_mono_null (t := {ω | X n ω - X 0 ω ≠ 0}) (fun ω hω => ?_) ?_
            · intro hdiff0
              rw [Set.mem_preimage, hdiff0, zero_div] at hω
              exact h0F hω
            · exact ae_iff.mp (ae_eq_zero_diff_of_abs_le_zero hbound n)
          have hpos : (0 : EReal) < (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) := by
            have : (0 : ℝ) < (((n : ℝ≥0))⁻¹ : ℝ≥0) := by
              exact_mod_cast inv_pos.mpr (show (0 : ℝ≥0) < (n : ℝ≥0) by exact_mod_cast hn)
            exact EReal.coe_pos.mpr this
          rw [hmap0, ENNReal.log_zero]
          exact EReal.mul_bot_of_pos hpos
        rw [limsup_congr hEq, limsup_const_bot]
        exact bot_le
      · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        obtain ⟨x₁, hx₁F⟩ := hFne
        set K : Set ℝ := F ∩ Metric.closedBall (0 : ℝ) |x₁|
        have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℝ) |x₁|).inter_left hF
        have hK_ne : K.Nonempty := ⟨x₁, hx₁F, by simp [Metric.mem_closedBall]⟩
        obtain ⟨x₀, ⟨hx₀F, _⟩, hx₀min⟩ :=
          hK_cpt.exists_isMinOn hK_ne continuous_abs.continuousOn
        set a : ℝ := |x₀|
        have ha_nonneg : 0 ≤ a := abs_nonneg x₀
        have ha_le : ∀ x ∈ F, a ≤ |x| := by
          intro x hxF
          by_cases hle : |x| ≤ |x₁|
          · exact hx₀min ⟨hxF, by simpa [Metric.mem_closedBall] using hle⟩
          · have hx₀_le : a ≤ |x₁| :=
              hx₀min ⟨hx₁F, by simp [Metric.mem_closedBall]⟩
            exact hx₀_le.trans (le_of_not_ge hle)
        have hinf_eq : (⨅ x ∈ F, quadraticRate c x) = quadraticRate c a := by
          refine le_antisymm ?_ ?_
          · exact iInf₂_le_of_le x₀ hx₀F (by simp [a])
          · exact le_iInf₂ fun x hx => quadraticRate_mono_abs c
              (by simpa [abs_of_nonneg ha_nonneg] using ha_le x hx)
        rw [hinf_eq]
        have hbound_ev : ∀ᶠ n : ℕ in atTop,
            (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F) ≤
              (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) - (quadraticRate c a : EReal) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hmono : μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) F ≤
              μ {ω | a ≤ |(X n ω - X 0 ω) / (n : ℝ)|} := by
            rw [Measure.map_apply (hmeas_avg n) hF.measurableSet]
            exact measure_mono fun ω hω => ha_le _ hω
          have hcoe : (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = (((n : ℝ)⁻¹ : ℝ) : EReal) := by
            simp
          rw [hcoe]
          have hinv_nonneg : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) :=
            EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmono) hinv_nonneg).trans
            (azuma_nonasymptotic_tail_quadraticRate_le hX hc_pos hbound hn ha_nonneg)
        have htend : Tendsto
            (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) - (quadraticRate c a : EReal))
            atTop (𝓝 (-(quadraticRate c a : EReal))) := by
          have hqr_coe : (quadraticRate c a : EReal) = ((a ^ 2 / (2 * c ^ 2) : ℝ) : EReal) := by
            rw [quadraticRate_of_ne_zero hc_pos.ne', EReal.coe_ennreal_ofReal,
              max_eq_left (by positivity)]
          have hreal : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log 2 - a ^ 2 / (2 * c ^ 2))
              atTop (𝓝 (0 * Real.log 2 - a ^ 2 / (2 * c ^ 2))) :=
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _).sub_const _
          rw [zero_mul, zero_sub] at hreal
          have hereal : Tendsto
              (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log 2 - a ^ 2 / (2 * c ^ 2) : ℝ) : EReal))
              atTop (𝓝 ((-(a ^ 2 / (2 * c ^ 2)) : ℝ) : EReal)) :=
            (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
          refine hereal.congr' (Eventually.of_forall fun n => ?_) |> fun h => by
            simpa only [hqr_coe, EReal.coe_neg] using h
          simp [EReal.coe_sub]
        exact (limsup_le_limsup hbound_ev).trans_eq htend.limsup_eq

/-- **Quadratic Lower Bound on Any LDP Rate Function of Bounded-Difference Martingale Averages**:
if the sample averages `(X n - X 0) / n` of a martingale with increments bounded by `c ≥ 0`
satisfy an LDP with rate function `I`, then `quadraticRate c x ≤ I x` for every `x : ℝ`
(in particular `x^2 / (2 c^2) ≤ I x` when `c > 0`). -/
theorem azuma_rate_ge_quadraticRate [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    {I : ℝ → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun n : ℕ => ((n : ℝ≥0))⁻¹)
      (fun n => μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ))) I)
    (x : ℝ) :
    quadraticRate c x ≤ I x := by
  have hball_le : ∀ δ : ℝ, 0 < δ →
      (⨅ y ∈ Metric.closedBall x δ, quadraticRate c y) ≤ I x := by
    intro δ hδ
    have hlow := hLDP.lower_bound (Metric.ball x δ) Metric.isOpen_ball
    have hup := azuma_quadraticRate_ldpUpperBound hX hc hbound
      (Metric.isClosed_closedBall (x := x) (ε := δ))
    have hIx_le : -(I x : EReal) ≤ -((⨅ y ∈ Metric.ball x δ, I y : ℝ≥0∞) : EReal) := by
      refine EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
      exact iInf₂_le x (Metric.mem_ball_self hδ)
    have hlim_le :
        liminf (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) (Metric.ball x δ))) atTop ≤
        limsup (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) (Metric.closedBall x δ)))
          atTop := by
      refine le_trans liminf_le_limsup (limsup_le_limsup (Eventually.of_forall fun n => ?_))
      have hmono : μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) (Metric.ball x δ) ≤
          μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) (Metric.closedBall x δ) :=
        measure_mono Metric.ball_subset_closedBall
      have hε0 : (0 : EReal) ≤ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr ((n : ℝ≥0)⁻¹).coe_nonneg
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmono) hε0
    have hcomb : -(I x : EReal) ≤
        -((⨅ y ∈ Metric.closedBall x δ, quadraticRate c y : ℝ≥0∞) : EReal) :=
      hIx_le.trans (hlow.trans (hlim_le.trans hup))
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (EReal.neg_le_neg_iff.mp hcomb)
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hlsc := (isGoodRateFunction_quadraticRate c).lowerSemicontinuous x b hb
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hlsc
  have hsub : ∀ y ∈ Metric.closedBall x (δ / 2), b ≤ quadraticRate c y := by
    intro y hy
    have hlt : dist y x < δ := (Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hδ_pos)
    exact (hδ_ball hlt).le
  have hle_inf : b ≤ ⨅ y ∈ Metric.closedBall x (δ / 2), quadraticRate c y :=
    le_iInf₂ fun y hy => hsub y hy
  exact hle_inf.trans (hball_le (δ / 2) (half_pos hδ_pos))

/-- Continuous pushforward of the Azuma quadratic-rate closed-set LDP upper bound along any
continuous map `f : ℝ → Y` into a Borel space `Y`. -/
theorem azuma_quadraticRate_contraction_ldpUpperBound {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    {f : ℝ → Y} (hf : Continuous f) {F : Set Y} (hF : IsClosed F) :
    limsup (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ))).map f F)) atTop ≤
      -((⨅ y ∈ F, contractedRate f (quadraticRate c) y : ℝ≥0∞) : EReal) := by
  have hEq : (fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ))).map f F)) =
      fun n : ℕ => (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (μ.map (fun ω => (X n ω - X 0 ω) / (n : ℝ)) (f ⁻¹' F)) := by
    funext n
    rw [Measure.map_apply hf.measurable hF.measurableSet]
  rw [hEq, iInf_contractedRate]
  exact azuma_quadraticRate_ldpUpperBound hX hc hbound (hF.preimage hf)

end QuadraticRateLdp

/-! ### Antitone-filtration limits and optional stopping monotonicity -/

section AntitoneOptionalStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- At `k = 0`, `revFiltration 𝔽 h_anti h_le N 0 = 𝔽 N`. -/
theorem revFiltration_zero (𝔽 : ℕ → MeasurableSpace Ω) (h_anti : Antitone 𝔽)
    (h_le : ∀ n, 𝔽 n ≤ mΩ) (N : ℕ) :
    revFiltration 𝔽 h_anti h_le N 0 = 𝔽 N := by
  simp [revFiltration_apply]

/-- For `k ≥ N`, `revFiltration 𝔽 h_anti h_le N k = 𝔽 0`. -/
theorem revFiltration_of_ge (𝔽 : ℕ → MeasurableSpace Ω) (h_anti : Antitone 𝔽)
    (h_le : ∀ n, 𝔽 n ≤ mΩ) {N k : ℕ} (hk : N ≤ k) :
    revFiltration 𝔽 h_anti h_le N k = 𝔽 0 := by
  rw [revFiltration_apply, Nat.sub_eq_zero_of_le hk]

/-- Along `revFiltration 𝔽 h_anti h_le N`, the conditional expectation sequence
`k ↦ μ[f | revFiltration 𝔽 h_anti h_le N k]` is a martingale. -/
theorem martingale_revCondExp [IsFiniteMeasure μ] (𝔽 : ℕ → MeasurableSpace Ω)
    (h_anti : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ mΩ) (N : ℕ) (f : Ω → ℝ) :
    Martingale (fun k => μ[f | revFiltration 𝔽 h_anti h_le N k])
      (revFiltration 𝔽 h_anti h_le N) μ :=
  martingale_condExp f (revFiltration 𝔽 h_anti h_le N) μ

/-- Using `TauCeti.Probability.Martingale.Basic`'s `Martingale.norm`, the pointwise norm of the
time-reversed conditional expectation martingale is a submartingale. -/
theorem submartingale_norm_revCondExp [IsFiniteMeasure μ] (𝔽 : ℕ → MeasurableSpace Ω)
    (h_anti : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ mΩ) (N : ℕ) (f : Ω → ℝ) :
    Submartingale (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖)
      (revFiltration 𝔽 h_anti h_le N) μ :=
  (martingale_revCondExp 𝔽 h_anti h_le N f).norm

/-- Truncating the time-reversed conditional expectation martingale at a deterministic horizon
`w : ℕ` yields a martingale via `TauCeti.Probability.Martingale.Basic`'s `Martingale.const_min`. -/
theorem martingale_revCondExp_const_min [IsFiniteMeasure μ] (𝔽 : ℕ → MeasurableSpace Ω)
    (h_anti : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ mΩ) (N w : ℕ) (f : Ω → ℝ) :
    Martingale (fun k => μ[f | revFiltration 𝔽 h_anti h_le N (min w k)])
      (revFiltration 𝔽 h_anti h_le N) μ :=
  (martingale_revCondExp 𝔽 h_anti h_le N f).const_min w

/-- Fatou-based `L¹` norm lower bound for an a.e. antitone-filtration limit: for every `n : ℕ`,
`∫ ‖Xlim‖ ≤ ∫ ‖μ[f | 𝔽 n]‖`. -/
theorem antitoneLimit_norm_integral_le [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ mΩ)
    {f Xlim : Ω → ℝ} (hXlim_int : Integrable Xlim μ)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (Xlim ω)))
    (n : ℕ) :
    ∫ ω, ‖Xlim ω‖ ∂μ ≤ ∫ ω, ‖μ[f | 𝔽 n] ω‖ ∂μ := by
  have hanti_lint : ∀ k : ℕ, n ≤ k →
      ∫⁻ ω, ‖μ[f | 𝔽 k] ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖μ[f | 𝔽 n] ω‖ₑ ∂μ := by
    intro k hnk
    have htower : μ[f | 𝔽 k] =ᵐ[μ] μ[μ[f | 𝔽 n] | 𝔽 k] :=
      (condExp_condExp_of_le (h_anti hnk) (h_le n)).symm
    have heq : eLpNorm (μ[f | 𝔽 k]) 1 μ = eLpNorm (μ[μ[f | 𝔽 n] | 𝔽 k]) 1 μ :=
      eLpNorm_congr_ae htower
    have hle_lp : eLpNorm (μ[f | 𝔽 k]) 1 μ ≤ eLpNorm (μ[f | 𝔽 n]) 1 μ :=
      heq.le.trans (eLpNorm_condExp_le_eLpNorm (μ[f | 𝔽 n]) le_rfl)
    have hmk : AEStronglyMeasurable (μ[f | 𝔽 k]) μ :=
      (stronglyMeasurable_condExp.mono (h_le k)).aestronglyMeasurable
    have hmn : AEStronglyMeasurable (μ[f | 𝔽 n]) μ :=
      (stronglyMeasurable_condExp.mono (h_le n)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmk, eLpNorm_one_eq_lintegral_eNorm hmn] at hle_lp
    exact hle_lp
  have hliminf_ae : ∀ᵐ ω ∂μ, ‖Xlim ω‖ₑ = liminf (fun k => ‖μ[f | 𝔽 k] ω‖ₑ) atTop := by
    filter_upwards [h_tendsto] with ω hω
    exact (continuous_eNorm.continuousAt.tendsto.comp hω).liminf_eq.symm
  have hfatou : ∫⁻ ω, ‖Xlim ω‖ₑ ∂μ ≤ liminf (fun k => ∫⁻ ω, ‖μ[f | 𝔽 k] ω‖ₑ ∂μ) atTop := by
    rw [lintegral_congr_ae hliminf_ae]
    refine lintegral_liminf_le' fun k => ?_
    exact (stronglyMeasurable_condExp.mono (h_le k)).eNorm.aemeasurable
  have hlim_le : liminf (fun k => ∫⁻ ω, ‖μ[f | 𝔽 k] ω‖ₑ ∂μ) atTop ≤
      ∫⁻ ω, ‖μ[f | 𝔽 n] ω‖ₑ ∂μ := by
    have hle_limsup : liminf (fun k => ∫⁻ ω, ‖μ[f | 𝔽 k] ω‖ₑ ∂μ) atTop ≤
        limsup (fun k => ∫⁻ ω, ‖μ[f | 𝔽 k] ω‖ₑ ∂μ) atTop := liminf_le_limsup
    refine hle_limsup.trans ?_
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hanti_lint k hk
  have hlint_le : ∫⁻ ω, ‖Xlim ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖μ[f | 𝔽 n] ω‖ₑ ∂μ :=
    hfatou.trans hlim_le
  have h1 : ENNReal.ofReal (∫ ω, ‖Xlim ω‖ ∂μ) = ∫⁻ ω, ‖Xlim ω‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hXlim_int.norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun ω => ofReal_norm (Xlim ω)
  have h2 : ENNReal.ofReal (∫ ω, ‖μ[f | 𝔽 n] ω‖ ∂μ) = ∫⁻ ω, ‖μ[f | 𝔽 n] ω‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_condExp.norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun ω => ofReal_norm _
  rw [← h1, ← h2] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp hlint_le

/-- **Antitone-Filtration Limit and Optional Stopping Monotonicity**: for any integrable `f` on a
finite measure space and any antitone filtration `𝔽`, the a.e. limit `Xlim` of `μ[f | 𝔽 n]` (from
`TauCeti.Probability.Martingale.AntitoneLimit`) exists, is integrable, and satisfies the
optional-stopping norm chain
`∫ ‖Xlim‖ ≤ ∫ stoppedValue ‖μ[f | revFiltration 𝔽 N ·]‖ τ` and
`∫ stoppedValue ‖μ[f | revFiltration 𝔽 N ·]‖ τ ≤ ∫ stoppedValue ‖μ[f | revFiltration 𝔽 N ·]‖ π`
for all bounded stopping times `τ ≤ π ≤ N`. -/
theorem antitoneLimit_optionalStopping_monotone [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ mΩ)
    {f : Ω → ℝ} (hf : Integrable f μ) (N : ℕ)
    {τ π : Ω → WithTop ℕ}
    (hτ : IsStoppingTime (revFiltration 𝔽 h_anti h_le N) τ)
    (hπ : IsStoppingTime (revFiltration 𝔽 h_anti h_le N) π)
    (hle : τ ≤ π) (hbdd : ∀ ω, π ω ≤ N) :
    ∃ Xlim : Ω → ℝ,
      Integrable Xlim μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (Xlim ω))) ∧
      ∫ ω, ‖Xlim ω‖ ∂μ ≤
        ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) τ ω ∂μ ∧
      ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) τ ω ∂μ ≤
        ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) π ω ∂μ := by
  obtain ⟨Xlim, hXlim_int, hXlim_tendsto⟩ :=
    exists_integrable_tendsto_ae_condExp_of_antitone (μ := μ) h_anti h_le f hf
  have hsub := submartingale_norm_revCondExp (μ := μ) 𝔽 h_anti h_le N f
  have hτ_bdd : ∀ ω, τ ω ≤ N := fun ω => (hle ω).trans (hbdd ω)
  have h0_le_τ : (fun _ : Ω => (0 : WithTop ℕ)) ≤ τ := fun _ => bot_le
  have hstep1 : ∫ ω, ‖μ[f | 𝔽 N] ω‖ ∂μ ≤
      ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) τ ω ∂μ := by
    have h0stop := hsub.expected_stoppedValue_mono
      (isStoppingTime_const (revFiltration 𝔽 h_anti h_le N) 0) hτ h0_le_τ hτ_bdd
    simpa [stoppedValue, revFiltration_zero] using h0stop
  have hstep2 :
      ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) τ ω ∂μ ≤
      ∫ ω, stoppedValue (fun k ω => ‖μ[f | revFiltration 𝔽 h_anti h_le N k] ω‖) π ω ∂μ :=
    hsub.expected_stoppedValue_mono hτ hπ hle hbdd
  have hlim_le : ∫ ω, ‖Xlim ω‖ ∂μ ≤ ∫ ω, ‖μ[f | 𝔽 N] ω‖ ∂μ :=
    antitoneLimit_norm_integral_le h_anti h_le hXlim_int hXlim_tendsto N
  exact ⟨Xlim, hXlim_int, hXlim_tendsto, hlim_le.trans hstep1, hstep2⟩

end AntitoneOptionalStopping

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Bool` with the uniform probability measure exercising
`supermartingale_azumaExpProcess`, `isGoodRateFunction_quadraticRate`, and
`azuma_quadraticRate_ldpUpperBound` on a non-constant symmetric martingale. -/
theorem exists_nontrivial_azuma_ville_quadraticRate_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      X 1 true ≠ X 1 false ∧
      Supermartingale (azumaExpProcess X (fun _ => (1 : ℝ≥0)) 1) ℱ μ ∧
      IsGoodRateFunction (quadraticRate 1) ∧
      0 < quadraticRate 1 1 := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hfin_t : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  have hfin_f : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n => if n = 0 then ⊥ else inferInstance
      mono' := fun i j hij => by
        by_cases hi : i = 0
        · subst hi; simp
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn] }
  let X : ℕ → Bool → ℝ := fun n b =>
    if n = 0 then 0 else if b then 1 else -1
  have hX_adp : StronglyAdapted ℱ X := fun n => by
    by_cases hn : n = 0
    · subst hn
      have h0 : X 0 = fun _ => (0 : ℝ) := rfl
      rw [h0]
      exact stronglyMeasurable_const
    · have htop : ℱ n = (inferInstance : MeasurableSpace Bool) := by simp [ℱ, hn]
      rw [htop]
      exact StronglyMeasurable.of_discrete
  have hX_int : ∀ n, Integrable (X n) μ := fun _ => Integrable.of_finite
  have hX_mg : Martingale X ℱ μ := by
    refine martingale_nat hX_adp hX_int fun k => ?_
    by_cases hk : k = 0
    · subst hk
      have hℱ0 : ℱ 0 = ⊥ := by simp [ℱ]
      rw [hℱ0, condExp_bot' (X 1)]
      have hint1 : ∫ b, X 1 b ∂μ = 0 := by
        simp only [μ]
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        norm_num [X]
      filter_upwards with b
      rw [hint1, smul_zero]
      simp [X]
    · have hℱk : ℱ k = (inferInstance : MeasurableSpace Bool) := by simp [ℱ, hk]
      have hEq : X (k + 1) = X k := by
        funext b
        simp [X, hk]
      rw [hEq, hℱk, condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete (hX_int k)]
  have hbound : ∀ k, ∀ᵐ b ∂μ, |X (k + 1) b - X k b| ≤ ((fun _ : ℕ => (1 : ℝ≥0)) k : ℝ) := by
    intro k
    refine Eventually.of_forall fun b => ?_
    by_cases hk : k = 0
    · subst hk
      cases b <;> norm_num [X]
    · simp [X, hk]
  refine ⟨μ, ℱ, X, inferInstance, hX_mg, by norm_num [X],
    supermartingale_azumaExpProcess hX_mg.supermartingale hbound zero_le_one,
    isGoodRateFunction_quadraticRate 1, ?_⟩
  rw [quadraticRate_of_ne_zero one_ne_zero]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- Concrete non-vacuity witness on `Bool` exercising `antitoneLimit_optionalStopping_monotone`
with a strictly decreasing antitone filtration (`𝔽 0 = inferInstance`, `𝔽 (n + 1) = ⊥`) and strict
`L¹` norm contraction `0 = ∫ ‖Xlim‖ < 1 = ∫ ‖f‖`. -/
theorem exists_nontrivial_antitoneLimit_optionalStopping_witness :
    ∃ (μ : Measure Bool) (𝔽 : ℕ → MeasurableSpace Bool) (f Xlim : Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Antitone 𝔽 ∧
      (∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Bool)) ∧
      Integrable f μ ∧
      Integrable Xlim μ ∧
      (∀ᵐ b ∂μ, Tendsto (fun n => μ[f | 𝔽 n] b) atTop (𝓝 (Xlim b))) ∧
      ∫ b, ‖Xlim b‖ ∂μ < ∫ b, ‖f b‖ ∂μ := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hfin_t : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  have hfin_f : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  let 𝔽 : ℕ → MeasurableSpace Bool := fun n => if n = 0 then inferInstance else ⊥
  have h_anti : Antitone 𝔽 := fun i j hij => by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0 <;> simp [𝔽, hj]
    · have hj : j ≠ 0 := by omega
      simp [𝔽, hi, hj]
  have h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Bool) := fun n => by
    by_cases hn : n = 0 <;> simp [𝔽, hn]
  let f : Bool → ℝ := fun b => if b then 1 else -1
  have hf_int : Integrable f μ := Integrable.of_finite
  obtain ⟨Xlim, hXlim_int, hXlim_tendsto, hle1, -⟩ :=
    antitoneLimit_optionalStopping_monotone h_anti h_le hf_int 1
      (isStoppingTime_const _ 0) (isStoppingTime_const _ 1)
      (fun _ => bot_le) (fun _ => le_rfl)
  have hce1 : ∫ b, ‖μ[f | revFiltration 𝔽 h_anti h_le 1 0] b‖ ∂μ = 0 := by
    rw [revFiltration_zero]
    have hF1 : 𝔽 1 = ⊥ := by simp [𝔽]
    rw [hF1, condExp_bot' f]
    have hintf : ∫ b, f b ∂μ = 0 := by
      simp only [μ]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num [f]
    simp [hintf]
  have hnorm_lim : ∫ b, ‖Xlim b‖ ∂μ = 0 := by
    have hle0 : ∫ b, ‖Xlim b‖ ∂μ ≤ 0 := by
      simpa only [stoppedValue, WithTop.untopD_coe, hce1] using hle1
    exact le_antisymm hle0 (integral_nonneg fun _ => norm_nonneg _)
  have hnorm_f : ∫ b, ‖f b‖ ∂μ = 1 := by
    simp only [μ]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [f]
  refine ⟨μ, 𝔽, f, Xlim, inferInstance, h_anti, h_le, hf_int, hXlim_int, hXlim_tendsto, ?_⟩
  rw [hnorm_lim, hnorm_f]
  norm_num

end Witnesses

end ProbabilityTheory.LdpMartingaleInterop
