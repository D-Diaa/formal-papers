module

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Heinrich's Block-Splitting Characteristic Function Approximation

This module proves Heinrich's block-splitting characteristic function approximation
(`[HL, Lemma 1]`) for multiplicatively `ψ`-mixing random variables
(`ProbabilityTheory.IsPsiMixing`):

* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le`: explicit quantitative bound
  on `‖E[exp(i ∑_{j < N} X_j)] - exp(∑_{j < N} E[e^{i X_j} - 1])‖` for any block length
  `P_blk ≥ 1`, gap `m ≥ 1`, and per-variable bounds `ε` on `E‖e^{i X_j} - 1‖` and `δ` on
  `E(1 - cos X_j)`.
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_of_lt_one`: geometric-damping
  `(1 - ρ)⁻¹` bound when `ρ < 1`.
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_linear`: linear-in-`N` bound.
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_of_sup_inf`: `Finset.sup'` /
  `Finset.inf'` specialization in terms of `max_{j < N} E‖e^{i X_j} - 1‖` and
  `min_{j < N} E(1 - cos X_j)`.
* `ProbabilityTheory.isBigO_norm_integral_exp_sum_sub_exp_sum_integral` and
  `ProbabilityTheory.isBigO_norm_integral_exp_sum_sub_exp_sum_integral_of_card_le`:
  asymptotic `O((log k)^2 / k)` approximations under exponential `ψ`-mixing `ψ d ≤ C_ψ * θ ^ d`.

## Main declarations

* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le`
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_of_lt_one`
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_linear`
* `ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le_of_sup_inf`
* `ProbabilityTheory.isBigO_norm_integral_exp_sum_sub_exp_sum_integral`
* `ProbabilityTheory.isBigO_norm_integral_exp_sum_sub_exp_sum_integral_of_card_le`
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped Asymptotics Topology

namespace ProbabilityTheory

private noncomputable def blockCharExp' {Ω : Type*} (X : ℕ → Ω → ℝ) (u v : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * ∑ j ∈ Finset.Ico u v, (X j ω : ℂ))

private lemma norm_blockCharExp' {Ω : Type*} (X : ℕ → Ω → ℝ) (u v : ℕ) (ω : Ω) :
    ‖blockCharExp' X u v ω‖ = 1 := by
  rw [blockCharExp', ← Complex.ofReal_sum, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma blockCharExp'_add {Ω : Type*} {X : ℕ → Ω → ℝ} {u v w : ℕ}
    (huv : u ≤ v) (hvw : v ≤ w) (ω : Ω) :
    blockCharExp' X u w ω = blockCharExp' X u v ω * blockCharExp' X v w ω := by
  simp only [blockCharExp', ← Complex.exp_add, ← mul_add]
  congr 2; exact (Finset.sum_Ico_consecutive (fun j ↦ (X j ω : ℂ)) huv hvw).symm

private lemma measurable_blockCharExp' {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (u v : ℕ) :
    Measurable (blockCharExp' X u v) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ Complex.continuous_ofReal.measurable.comp (hX j)))

private lemma integrable_blockCharExp' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (u v : ℕ) :
    Integrable (blockCharExp' X u v) P :=
  Integrable.mono' (integrable_const (1 : ℝ)) (measurable_blockCharExp' hX u v).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_blockCharExp' X u v ω).le)

/-- **Heinrich's block-splitting characteristic function bound** (`[HL, Lemma 1]`, quantitative
form): for measurable `ψ`-mixing random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` with `0 ≤ ψ`,
block size `P_blk ≥ 1`, gap `m ≥ 1`, and per-variable bounds `ε` on `E‖e^{i X_j} - 1‖` and
`δ` on `E(1 - cos X_j)`, let `R := (N + P_blk - 1) / P_blk`,
`S_m := ∑ d ∈ Finset.Icc 1 (m - 1), ψ d`, `S_P := 1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d`, and
`ρ := min 1 (Real.exp (-(P_blk : ℝ) * δ) + (P_blk : ℝ) * ε ^ 2 * S_P)`. Then
`‖E[exp(i ∑_{j < N} X_j)] - exp(∑_{j < N} E[e^{i X_j} - 1])‖` is at most
`(∑ r ∈ Finset.range (R - 1), ρ ^ r) * ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) +`
`min ((N : ℝ) * ε ^ 2 * S_P) ((∑ r ∈ Finset.range R, ρ ^ r) * ((P_blk : ℝ) * ε ^ 2 * S_P))`. -/
theorem norm_integral_exp_sum_sub_exp_sum_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ} (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N P_blk m : ℕ} (hP : 1 ≤ P_blk) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    (hδ_le : ∀ j < N, δ ≤ ∫ ω, (1 - Real.cos (X j ω)) ∂P) :
    let R : ℕ := (N + P_blk - 1) / P_blk
    let S_m : ℝ := ∑ d ∈ Finset.Icc 1 (m - 1), ψ d
    let S_P : ℝ := 1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d
    let ρ : ℝ := min 1 (Real.exp (-(P_blk : ℝ) * δ) + (P_blk : ℝ) * ε ^ 2 * S_P)
    ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range N, (X j ω : ℂ)) ∂P) -
        Complex.exp (∑ j ∈ Finset.range N, ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)‖ ≤
      (∑ r ∈ Finset.range (R - 1), ρ ^ r) *
          ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) +
        min ((N : ℝ) * ε ^ 2 * S_P)
          ((∑ r ∈ Finset.range R, ρ ^ r) * ((P_blk : ℝ) * ε ^ 2 * S_P)) := by
  intro R S_m S_P ρ
  have hS_m_nn : 0 ≤ S_m := Finset.sum_nonneg fun d _ ↦ hψ_nn d
  have hS_P_nn : 0 ≤ S_P := add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ hψ_nn d)
  have hρ_nn : 0 ≤ ρ := le_min zero_le_one (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hR0 : R = 0 := by
      dsimp only [R]; rw [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
    simp [hR0]
  have hR_pos : 0 < R := Nat.div_pos (by omega) hP
  let a : ℕ → ℕ := fun r ↦ r * P_blk
  let b : ℕ → ℕ := fun r ↦ min ((r + 1) * P_blk) N
  have hN_le_RP : N ≤ R * P_blk := by
    have := Nat.lt_div_mul_add hP (a := N + P_blk - 1); dsimp only [R]; omega
  have hr_lt_R_mul {r : ℕ} (hr : r < R) : r * P_blk < N := by
    have hR1 : R - 1 = (N - 1) / P_blk := by
      dsimp only [R]
      rw [show N + P_blk - 1 = (N - 1) + P_blk by omega, Nat.add_div_right _ hP,
        Nat.add_sub_cancel]
    calc r * P_blk ≤ ((N - 1) / P_blk) * P_blk := Nat.mul_le_mul_right P_blk (by omega)
      _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) P_blk
      _ < N := by omega
  have hab_lt {r : ℕ} (hr : r < R) : a r < b r := by
    dsimp only [a, b]
    exact lt_min (by rw [Nat.add_mul, one_mul]; omega) (hr_lt_R_mul hr)
  have hb_le_N (r : ℕ) : b r ≤ N := min_le_right _ _
  have hb_sub_a_le (r : ℕ) : b r - a r ≤ P_blk := by
    have : b r ≤ (r + 1) * P_blk := min_le_left _ _
    dsimp only [a]; rw [Nat.add_mul, one_mul] at this; omega
  have ha_step (r : ℕ) (hr : r + 1 < R) : b r = a (r + 1) := by
    dsimp only [a, b]; exact min_eq_left (hr_lt_R_mul hr).le
  have hb_last : b (R - 1) = N := by
    dsimp only [b]; rw [Nat.sub_add_cancel hR_pos]; exact min_eq_right hN_le_RP
  let μ : ℕ → ℂ := fun r ↦ ∫ ω, blockCharExp' X (a r) (b r) ω ∂P
  let e : ℕ → ℂ := fun r ↦
    Complex.exp (∑ j ∈ Finset.Ico (a r) (b r),
      ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)
  have hμ_le_one (r : ℕ) : ‖μ r‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans (by simp [norm_blockCharExp'])
  have he_le_one (r : ℕ) : ‖e r‖ ≤ 1 := by
    dsimp only [e]; rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (∑ j ∈ Finset.Ico (a r) (b r),
        ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P).re =
        ∑ j ∈ Finset.Ico (a r) (b r), - ∫ ω, (1 - Real.cos (X j ω)) ∂P := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ integral_exp_I_mul_sub_one_re_eq (X j) (hX j)
    rw [hre]
    exact Finset.sum_nonpos fun j _ ↦ neg_nonpos.mpr (integral_nonneg fun ω ↦
      sub_nonneg.mpr (Real.cos_le_one _))
  have hμ_sub_e (r : ℕ) (hr : r < R) :
      ‖μ r - e r‖ ≤ ((b r - a r : ℕ) : ℝ) * ε ^ 2 * S_P := by
    refine (norm_integral_exp_Ico_sub_exp_sum_le hmix hX hψ_nn hε hε_le
      (hab_lt hr).le (hb_le_N r)).trans ?_
    have hsum_sub : ∑ d ∈ Finset.Icc 1 (b r - a r), ψ d ≤ ∑ d ∈ Finset.Icc 1 P_blk, ψ d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (hb_sub_a_le r))
        fun d _ _ ↦ hψ_nn d
    have hS : 1 / 2 + ∑ d ∈ Finset.Icc 1 (b r - a r), ψ d ≤ S_P := by
      dsimp only [S_P]; linarith
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hμ_full_le_ρ {s : ℕ} (hs : s < R - 1) : ‖μ s‖ ≤ ρ := by
    have hsR : s < R := hs.trans (Nat.sub_lt hR_pos zero_lt_one)
    have hfull : b s - a s = P_blk := by
      have := (hr_lt_R_mul (by omega : s + 1 < R)).le
      dsimp only [a, b]; rw [min_eq_left this, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    have he_s : ‖e s‖ ≤ Real.exp (-(P_blk : ℝ) * δ) := by
      dsimp only [e]; rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (∑ j ∈ Finset.Ico (a s) (b s),
          ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P).re =
          - ∑ j ∈ Finset.Ico (a s) (b s), ∫ ω, (1 - Real.cos (X j ω)) ∂P := by
        rw [Complex.re_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ integral_exp_I_mul_sub_one_re_eq (X j) (hX j)
      rw [hre]
      have hsum_δ : (P_blk : ℝ) * δ ≤
          ∑ j ∈ Finset.Ico (a s) (b s), ∫ ω, (1 - Real.cos (X j ω)) ∂P :=
        calc (P_blk : ℝ) * δ = ∑ _j ∈ Finset.Ico (a s) (b s), δ := by
              rw [Finset.sum_const, Nat.card_Ico, hfull, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Ico (a s) (b s), ∫ ω, (1 - Real.cos (X j ω)) ∂P :=
              Finset.sum_le_sum fun j hj ↦
                hδ_le j ((Finset.mem_Ico.mp hj).2.trans_le (hb_le_N s))
      linarith
    have hμ_sub_s := hμ_sub_e s hsR; rw [hfull] at hμ_sub_s
    refine le_min (hμ_le_one s) ?_
    calc ‖μ s‖ = ‖e s + (μ s - e s)‖ := by ring_nf
      _ ≤ ‖e s‖ + ‖μ s - e s‖ := norm_add_le _ _
      _ ≤ Real.exp (-(P_blk : ℝ) * δ) + (P_blk : ℝ) * ε ^ 2 * S_P := add_le_add he_s hμ_sub_s
  have hLHS_eq :
      (∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range N, (X j ω : ℂ)) ∂P) =
        ∫ ω, blockCharExp' X 0 N ω ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by simp [blockCharExp', Nat.Ico_zero_eq_range])
  have he_prod_eq :
      (∏ r ∈ Finset.range R, e r) =
        Complex.exp (∑ j ∈ Finset.range N,
          ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P) := by
    dsimp only [e]; rw [← Complex.exp_sum]; congr 1
    have hconsec : ∀ k ≤ R,
        ∑ r ∈ Finset.range k, ∑ j ∈ Finset.Ico (a r) (b r),
          ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P =
        ∑ j ∈ Finset.Ico 0 (if k = 0 then 0 else b (k - 1)),
          ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [a]
        · have hprev : b (k - 1) = a k := by
            have := ha_step (k - 1) (by omega)
            rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
          simp only [hk0, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, hprev]
          exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hab_lt (by omega)).le
    simpa [hR_pos.ne', hb_last, Nat.Ico_zero_eq_range] using hconsec R le_rfl
  let B_dec : ℝ := (P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m
  have h_decouple_ind : ∀ d ≤ R - 1,
      ‖(∫ ω, blockCharExp' X (a (R - 1 - d)) N ω ∂P) -
          ∏ s ∈ Finset.Ico (R - 1 - d) R, μ s‖ ≤
        (∑ j ∈ Finset.range d, ρ ^ j) * B_dec := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, zero_mul,
        show Finset.Ico (R - 1) R = {R - 1} by
          ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
        Finset.prod_singleton]
      simp [μ, hb_last]
    | succ d ih =>
      let r : ℕ := R - 1 - (d + 1)
      have hr_lt : r < R - 1 := by dsimp only [r]; omega
      have hr_step : r + 1 = R - 1 - d := by dsimp only [r]; omega
      have hrR : r < R := hr_lt.trans (Nat.sub_lt hR_pos zero_lt_one)
      have hUr_int := integrable_blockCharExp' hX (a r) (b r) (P := P)
      have hZb_int := integrable_blockCharExp' hX (b r) N (P := P)
      have hmul_int : Integrable (fun ω ↦ blockCharExp' X (a r) (b r) ω *
          blockCharExp' X (b r) N ω) P :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((measurable_blockCharExp' hX (a r) (b r)).mul
            (measurable_blockCharExp' hX (b r) N)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [norm_mul, norm_blockCharExp', norm_blockCharExp', mul_one])
      have hprod_eq : blockCharExp' X (a r) N =
          fun ω ↦ blockCharExp' X (a r) (b r) ω * blockCharExp' X (b r) N ω := by
        ext ω; exact blockCharExp'_add (hab_lt hrR).le (hb_le_N r) ω
      have hcov_split :
          (∫ ω, blockCharExp' X (a r) N ω ∂P) - ∏ s ∈ Finset.Ico r R, μ s =
            ((∫ ω, (blockCharExp' X (a r) (b r) ω - 1) * blockCharExp' X (b r) N ω ∂P) -
              (∫ ω, (blockCharExp' X (a r) (b r) ω - 1) ∂P) *
                (∫ ω, blockCharExp' X (b r) N ω ∂P)) +
            μ r * ((∫ ω, blockCharExp' X (a (r + 1)) N ω ∂P) -
              ∏ s ∈ Finset.Ico (r + 1) R, μ s) := by
        rw [Finset.prod_eq_prod_Ico_succ_bot hrR, ← ha_step r (by omega), hprod_eq]
        have h1 : (∫ ω, (blockCharExp' X (a r) (b r) ω - 1) * blockCharExp' X (b r) N ω ∂P) =
            (∫ ω, blockCharExp' X (a r) (b r) ω * blockCharExp' X (b r) N ω ∂P) -
              (∫ ω, blockCharExp' X (b r) N ω ∂P) := by
          simp_rw [sub_mul, one_mul]; exact integral_sub hmul_int hZb_int
        have h2 : (∫ ω, (blockCharExp' X (a r) (b r) ω - 1) ∂P) = μ r - 1 := by
          rw [integral_sub hUr_int (integrable_const 1), integral_const, probReal_univ, one_smul]
        rw [h1, h2]; ring
      have hb_lt_N : b r < N := (min_le_left _ _).trans_lt (hr_lt_R_mul (by omega))
      have hfull : b r - a r = P_blk := by
        have := (hr_lt_R_mul (by omega : r + 1 < R)).le
        dsimp only [a, b]; rw [min_eq_left this, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hcov_r := norm_cov_exp_Ico_sub_one_tail_le hmix hX hψ_nn hε hε_le
        (hab_lt hrR) hm hb_lt_N
      rw [hfull] at hcov_r
      have ih_r := ih (Nat.le_of_succ_le hd)
      rw [← hr_step] at ih_r
      have h_geom_shift : (1 : ℝ) + ρ * ∑ j ∈ Finset.range d, ρ ^ j =
          ∑ j ∈ Finset.range (d + 1), ρ ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      change ‖(∫ ω, blockCharExp' X (a r) N ω ∂P) - ∏ s ∈ Finset.Ico r R, μ s‖ ≤ _
      rw [hcov_split]
      calc ‖((∫ ω, (blockCharExp' X (a r) (b r) ω - 1) * blockCharExp' X (b r) N ω ∂P) -
              (∫ ω, (blockCharExp' X (a r) (b r) ω - 1) ∂P) *
                (∫ ω, blockCharExp' X (b r) N ω ∂P)) +
            μ r * ((∫ ω, blockCharExp' X (a (r + 1)) N ω ∂P) -
              ∏ s ∈ Finset.Ico (r + 1) R, μ s)‖
          ≤ B_dec + ρ * ((∑ j ∈ Finset.range d, ρ ^ j) * B_dec) :=
            (norm_add_le _ _).trans (add_le_add hcov_r (by
              rw [norm_mul]
              exact mul_le_mul (hμ_full_le_ρ hr_lt) ih_r (norm_nonneg _) hρ_nn))
        _ = (∑ j ∈ Finset.range (d + 1), ρ ^ j) * B_dec := by rw [← h_geom_shift]; ring
  have h_decouple :
      ‖(∫ ω, blockCharExp' X 0 N ω ∂P) - ∏ r ∈ Finset.range R, μ r‖ ≤
        (∑ r ∈ Finset.range (R - 1), ρ ^ r) * B_dec := by
    have h0 := h_decouple_ind (R - 1) le_rfl
    simpa [a, Nat.sub_self, Nat.Ico_zero_eq_range] using h0
  have h_prod_diff :
      ‖(∏ r ∈ Finset.range R, μ r) - ∏ r ∈ Finset.range R, e r‖ ≤
        min ((N : ℝ) * ε ^ 2 * S_P)
          ((∑ r ∈ Finset.range R, ρ ^ r) * ((P_blk : ℝ) * ε ^ 2 * S_P)) := by
    refine le_min ?_ ?_
    · refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.range R)
        (fun r _ ↦ hμ_le_one r) (fun r _ ↦ he_le_one r)).trans ?_
      refine (Finset.sum_le_sum fun r hr ↦ hμ_sub_e r (Finset.mem_range.mp hr)).trans ?_
      have hsum_len : ∑ r ∈ Finset.range R, ((b r - a r : ℕ) : ℝ) = (N : ℝ) := by
        have hconsec : ∀ k ≤ R,
            ∑ r ∈ Finset.range k, (b r - a r) = if k = 0 then 0 else b (k - 1) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
            rcases eq_or_ne k 0 with rfl | hk0
            · simp [a]
            · have hprev : b (k - 1) = a k := by
                have := ha_step (k - 1) (by omega)
                rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
              have hle : a k ≤ b k := (hab_lt (by omega)).le
              simp only [hk0, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, hprev]; omega
        have hnat := hconsec R le_rfl
        simp only [hR_pos.ne', ↓reduceIte, hb_last] at hnat
        rw [← Nat.cast_sum, hnat]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_len]
    · have h_ind : ∀ d ≤ R, d ≥ 1 →
          ‖(∏ s ∈ Finset.Ico (R - d) R, μ s) - ∏ s ∈ Finset.Ico (R - d) R, e s‖ ≤
            (∑ j ∈ Finset.range d, ρ ^ j) * ((P_blk : ℝ) * ε ^ 2 * S_P) := by
        intro d hd hd1
        induction d with
        | zero => omega
        | succ d ih =>
          rcases eq_or_ne d 0 with rfl | hd0
          · rw [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
              show Finset.Ico (R - 1) R = {R - 1} by
                ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
              Finset.prod_singleton, Finset.prod_singleton]
            refine (hμ_sub_e (R - 1) (Nat.sub_lt hR_pos zero_lt_one)).trans ?_
            gcongr; exact_mod_cast hb_sub_a_le (R - 1)
          · let r : ℕ := R - (d + 1)
            have hr_lt : r < R - 1 := by dsimp only [r]; omega
            have hrR : r < R := hr_lt.trans (Nat.sub_lt hR_pos zero_lt_one)
            have hr_step : r + 1 = R - d := by dsimp only [r]; omega
            have ih_r := ih (Nat.le_of_succ_le hd) (Nat.pos_of_ne_zero hd0)
            rw [← hr_step] at ih_r
            have h_geom_shift : (1 : ℝ) + ρ * ∑ j ∈ Finset.range d, ρ ^ j =
                ∑ j ∈ Finset.range (d + 1), ρ ^ j := by
              rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hsplit : (∏ s ∈ Finset.Ico r R, μ s) - ∏ s ∈ Finset.Ico r R, e s =
                (μ r - e r) * ∏ s ∈ Finset.Ico (r + 1) R, e s +
                  μ r * ((∏ s ∈ Finset.Ico (r + 1) R, μ s) -
                    ∏ s ∈ Finset.Ico (r + 1) R, e s) := by
              rw [Finset.prod_eq_prod_Ico_succ_bot hrR, Finset.prod_eq_prod_Ico_succ_bot hrR]; ring
            have hdiff_r : ‖μ r - e r‖ ≤ (P_blk : ℝ) * ε ^ 2 * S_P := by
              refine (hμ_sub_e r hrR).trans ?_; gcongr; exact_mod_cast hb_sub_a_le r
            have hprod_e : ‖∏ s ∈ Finset.Ico (r + 1) R, e s‖ ≤ 1 :=
              TauCeti.norm_prod_le_one fun s _ ↦ he_le_one s
            change ‖(∏ s ∈ Finset.Ico r R, μ s) - ∏ s ∈ Finset.Ico r R, e s‖ ≤ _
            rw [hsplit]
            calc ‖(μ r - e r) * ∏ s ∈ Finset.Ico (r + 1) R, e s +
                  μ r * ((∏ s ∈ Finset.Ico (r + 1) R, μ s) -
                    ∏ s ∈ Finset.Ico (r + 1) R, e s)‖
                ≤ ((P_blk : ℝ) * ε ^ 2 * S_P) * 1 +
                    ρ * ((∑ j ∈ Finset.range d, ρ ^ j) * ((P_blk : ℝ) * ε ^ 2 * S_P)) := by
                  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [norm_mul]
                    exact mul_le_mul hdiff_r hprod_e (norm_nonneg _) (by positivity)
                  · rw [norm_mul]
                    exact mul_le_mul (hμ_full_le_ρ hr_lt) ih_r (norm_nonneg _) hρ_nn
              _ = (∑ j ∈ Finset.range (d + 1), ρ ^ j) * ((P_blk : ℝ) * ε ^ 2 * S_P) := by
                  rw [mul_one, ← h_geom_shift]; ring
      simpa [Nat.sub_self, Nat.Ico_zero_eq_range] using h_ind R le_rfl hR_pos
  rw [hLHS_eq, ← he_prod_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∏ r ∈ Finset.range R, μ r) _).trans
    (add_le_add h_decouple h_prod_diff)

/-- Geometric-damping form of Heinrich's block-splitting characteristic function bound when
`ρ < 1`, replacing the finite geometric sums by `(1 - ρ)⁻¹`. -/
theorem norm_integral_exp_sum_sub_exp_sum_integral_le_of_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ} (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N P_blk m : ℕ} (hP : 1 ≤ P_blk) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    (hδ_le : ∀ j < N, δ ≤ ∫ ω, (1 - Real.cos (X j ω)) ∂P)
    (hρ : Real.exp (-(P_blk : ℝ) * δ) +
      (P_blk : ℝ) * ε ^ 2 * (1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d) < 1) :
    let S_m : ℝ := ∑ d ∈ Finset.Icc 1 (m - 1), ψ d
    let S_P : ℝ := 1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d
    let ρ : ℝ := Real.exp (-(P_blk : ℝ) * δ) + (P_blk : ℝ) * ε ^ 2 * S_P
    ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range N, (X j ω : ℂ)) ∂P) -
        Complex.exp (∑ j ∈ Finset.range N, ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)‖ ≤
      (1 - ρ)⁻¹ * ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * (S_m + S_P)) := by
  intro S_m S_P ρ
  have hS_m_nn : 0 ≤ S_m := Finset.sum_nonneg fun d _ ↦ hψ_nn d
  have hS_P_nn : 0 ≤ S_P := add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ hψ_nn d)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hgeom (k : ℕ) : ∑ r ∈ Finset.range k, ρ ^ r ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_nn k)) (sub_pos.mpr hρ).le
  have hbase := norm_integral_exp_sum_sub_exp_sum_integral_le hmix hX hψ_nn hP hm hε hε_le hδ_le
  dsimp only at hbase
  rw [min_eq_right hρ.le] at hbase
  refine hbase.trans ?_
  have hterm_nn : 0 ≤ (P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m :=
    add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (hψ_nn m))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hS_m_nn)
  have h1 : (∑ r ∈ Finset.range ((N + P_blk - 1) / P_blk - 1), ρ ^ r) *
      ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) ≤
      (1 - ρ)⁻¹ * ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) :=
    mul_le_mul_of_nonneg_right (hgeom _) hterm_nn
  have h2 : min ((N : ℝ) * ε ^ 2 * S_P)
      ((∑ r ∈ Finset.range ((N + P_blk - 1) / P_blk), ρ ^ r) * ((P_blk : ℝ) * ε ^ 2 * S_P)) ≤
      (1 - ρ)⁻¹ * ((P_blk : ℝ) * ε ^ 2 * S_P) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (hgeom _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hS_P_nn))
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Linear-in-`N` form of Heinrich's block-splitting characteristic function bound, obtained from
`ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le` using `ρ ≤ 1` and
`((N + P_blk - 1) / P_blk - 1) * P_blk ≤ N`. -/
theorem norm_integral_exp_sum_sub_exp_sum_integral_le_linear
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ} (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N P_blk m : ℕ} (hP : 1 ≤ P_blk) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε) :
    ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range N, (X j ω : ℂ)) ∂P) -
        Complex.exp (∑ j ∈ Finset.range N, ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)‖ ≤
      (N : ℝ) * ε * ψ m +
        (N : ℝ) * ε ^ 2 *
          (1 / 2 + ∑ d ∈ Finset.Icc 1 (m - 1), ψ d + ∑ d ∈ Finset.Icc 1 P_blk, ψ d) := by
  have hδ_le : ∀ j < N, (0 : ℝ) ≤ ∫ ω, (1 - Real.cos (X j ω)) ∂P := fun j _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have hbase := norm_integral_exp_sum_sub_exp_sum_integral_le
    hmix hX hψ_nn hP hm hε hε_le hδ_le
  dsimp only at hbase
  let R : ℕ := (N + P_blk - 1) / P_blk
  let S_m : ℝ := ∑ d ∈ Finset.Icc 1 (m - 1), ψ d
  let S_P : ℝ := 1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d
  let ρ : ℝ := min 1 (Real.exp (-(P_blk : ℝ) * 0) + (P_blk : ℝ) * ε ^ 2 * S_P)
  have hS_m_nn : 0 ≤ S_m := Finset.sum_nonneg fun d _ ↦ hψ_nn d
  have hS_P_nn : 0 ≤ S_P := add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ hψ_nn d)
  have hgeom : ∑ r ∈ Finset.range (R - 1), ρ ^ r ≤ ((R - 1 : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.range (R - 1), ρ ^ r ≤ ∑ _r ∈ Finset.range (R - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦
            pow_le_one₀ (le_min zero_le_one (by positivity)) (min_le_left _ _)
      _ = ((R - 1 : ℕ) : ℝ) := by simp
  have hRP_le_N : ((R - 1 : ℕ) : ℝ) * (P_blk : ℝ) ≤ (N : ℝ) := by
    norm_cast
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hR0 : R = 0 := by
        dsimp only [R]; rw [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
      simp [hR0]
    · have hR1 : R - 1 = (N - 1) / P_blk := by
        dsimp only [R]
        rw [show N + P_blk - 1 = (N - 1) + P_blk by omega, Nat.add_div_right _ hP,
          Nat.add_sub_cancel]
      rw [hR1]; exact (Nat.div_mul_le_self (N - 1) P_blk).trans (Nat.sub_le N 1)
  have hterm_nn : 0 ≤ (P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m :=
    add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (hψ_nn m))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hS_m_nn)
  have hterm_nn' : 0 ≤ ε * ψ m + ε ^ 2 * S_m :=
    add_nonneg (mul_nonneg hε (hψ_nn m)) (mul_nonneg (sq_nonneg _) hS_m_nn)
  have h1 : (∑ r ∈ Finset.range (R - 1), ρ ^ r) *
      ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) ≤
      (N : ℝ) * ε * ψ m + (N : ℝ) * ε ^ 2 * S_m := by
    calc (∑ r ∈ Finset.range (R - 1), ρ ^ r) *
          ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m)
          ≤ ((R - 1 : ℕ) : ℝ) * ((P_blk : ℝ) * ε * ψ m + (P_blk : ℝ) * ε ^ 2 * S_m) :=
            mul_le_mul_of_nonneg_right hgeom hterm_nn
      _ = (((R - 1 : ℕ) : ℝ) * (P_blk : ℝ)) * (ε * ψ m + ε ^ 2 * S_m) := by ring
      _ ≤ (N : ℝ) * (ε * ψ m + ε ^ 2 * S_m) :=
            mul_le_mul_of_nonneg_right hRP_le_N hterm_nn'
      _ = (N : ℝ) * ε * ψ m + (N : ℝ) * ε ^ 2 * S_m := by ring
  refine hbase.trans ((add_le_add h1 (min_le_left _ _)).trans_eq ?_)
  dsimp only [S_m, S_P]; ring

/-- `Finset.sup'` / `Finset.inf'` specialization of
`ProbabilityTheory.norm_integral_exp_sum_sub_exp_sum_integral_le` in terms of
`max_{j < N} E‖e^{i X_j} - 1‖` and `min_{j < N} E(1 - cos X_j)` for `0 < N`. -/
theorem norm_integral_exp_sum_sub_exp_sum_integral_le_of_sup_inf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ} (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N P_blk m : ℕ} (hN : 0 < N) (hP : 1 ≤ P_blk) (hm : 1 ≤ m) :
    let hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN.ne'
    let ε_max : ℝ :=
      (Finset.range N).sup' hne fun j ↦ ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P
    let δ_min : ℝ := (Finset.range N).inf' hne fun j ↦ ∫ ω, (1 - Real.cos (X j ω)) ∂P
    let R : ℕ := (N + P_blk - 1) / P_blk
    let S_m : ℝ := ∑ d ∈ Finset.Icc 1 (m - 1), ψ d
    let S_P : ℝ := 1 / 2 + ∑ d ∈ Finset.Icc 1 P_blk, ψ d
    let ρ : ℝ := min 1 (Real.exp (-(P_blk : ℝ) * δ_min) + (P_blk : ℝ) * ε_max ^ 2 * S_P)
    ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range N, (X j ω : ℂ)) ∂P) -
        Complex.exp (∑ j ∈ Finset.range N, ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)‖ ≤
      (∑ r ∈ Finset.range (R - 1), ρ ^ r) *
          ((P_blk : ℝ) * ε_max * ψ m + (P_blk : ℝ) * ε_max ^ 2 * S_m) +
        min ((N : ℝ) * ε_max ^ 2 * S_P)
          ((∑ r ∈ Finset.range R, ρ ^ r) * ((P_blk : ℝ) * ε_max ^ 2 * S_P)) := by
  intro hne ε_max δ_min R S_m S_P ρ
  have hε_nn : 0 ≤ ε_max := (integral_nonneg fun _ ↦ norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P)
      (Finset.mem_range.mpr hN))
  exact norm_integral_exp_sum_sub_exp_sum_integral_le hmix hX hψ_nn hP hm hε_nn
    (fun j hj ↦ Finset.le_sup' (fun j ↦ ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P)
      (Finset.mem_range.mpr hj))
    (fun j hj ↦ Finset.inf'_le (fun j ↦ ∫ ω, (1 - Real.cos (X j ω)) ∂P)
      (Finset.mem_range.mpr hj))

private lemma exp_neg_sqrt_div_log_le_const_div_cube {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (-a * √((k : ℝ) / Real.log k)) ≤
        (40320 * 256 / a ^ 8) * ((k : ℝ) ^ 3)⁻¹ := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hx_nn : 0 ≤ a * √((k : ℝ) / Real.log k) := by positivity
  have hx_pos : 0 < a * √((k : ℝ) / Real.log k) := by positivity
  have hpow8 := Real.pow_div_factorial_le_exp (a * √((k : ℝ) / Real.log k)) hx_nn 8
  rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num [Nat.factorial]] at hpow8
  have hexp_le : Real.exp (-a * √((k : ℝ) / Real.log k)) ≤
      40320 / (a * √((k : ℝ) / Real.log k)) ^ 8 := by
    rw [show -a * √((k : ℝ) / Real.log k) = -(a * √((k : ℝ) / Real.log k)) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (div_pos (pow_pos hx_pos 8) (by norm_num)) hpow8
    simpa [div_eq_mul_inv, inv_div] using hinv
  have hpow8_eq : (a * √((k : ℝ) / Real.log k)) ^ 8 =
      a ^ 8 * ((k : ℝ) / Real.log k) ^ 4 := by
    rw [mul_pow, show (8 : ℕ) = 2 * 4 by rfl]
    simp_rw [pow_mul, Real.sq_sqrt (div_nonneg hk_pos.le hlog_pos.le)]
  have hlog_le : Real.log k ≤ 4 * √(√(k : ℝ)) := by
    have hsqrt1 : 0 < √(√(k : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
    have hlog_eq : Real.log k = 4 * Real.log (√(√(k : ℝ))) := by
      have h1 : (√(k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have h2 : (√(√(k : ℝ))) ^ 2 = √(k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc Real.log k = Real.log ((√(k : ℝ)) ^ 2) := by rw [h1]
        _ = 2 * Real.log (√(k : ℝ)) := by rw [Real.log_pow]; norm_num
        _ = 2 * Real.log ((√(√(k : ℝ))) ^ 2) := by rw [h2]
        _ = 2 * (2 * Real.log (√(√(k : ℝ)))) := by rw [Real.log_pow]; norm_num
        _ = 4 * Real.log (√(√(k : ℝ))) := by ring
    rw [hlog_eq]
    linarith [Real.log_le_sub_one_of_pos hsqrt1]
  have hlog4_le : (Real.log k) ^ 4 ≤ 256 * (k : ℝ) := by
    have hpow4 : (Real.log k) ^ 4 ≤ (4 * √(√(k : ℝ))) ^ 4 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 4
    have hrt4 : (4 * √(√(k : ℝ))) ^ 4 = 256 * (k : ℝ) := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl]
      simp_rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg (k : ℝ)), Real.sq_sqrt hk_pos.le]; norm_num
    linarith
  refine hexp_le.trans ?_; rw [hpow8_eq]
  calc 40320 / (a ^ 8 * ((k : ℝ) / Real.log k) ^ 4)
        = (40320 / a ^ 8) * ((Real.log k) ^ 4 / (k : ℝ) ^ 4) := by
          field_simp [hlog_pos.ne', ha.ne']
    _ ≤ (40320 / a ^ 8) * ((256 * (k : ℝ)) / (k : ℝ) ^ 4) := by gcongr
    _ = (40320 * 256 / a ^ 8) * ((k : ℝ) ^ 3)⁻¹ := by field_simp [hk_pos.ne']

private lemma one_sub_exp_neg_ge_half_min {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * min 1 x ≤ 1 - Real.exp (-x) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [min_eq_right hx1]
    have hquad : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := by
        intro t
        exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_id t).neg.exp)).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
      have hg_mono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop : Continuous g).continuousOn
          (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
          fun t _ ↦ by rw [(hg_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
      have h0 : g 0 ≤ g x := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
      dsimp only [g] at h0; norm_num at h0; linarith
    nlinarith [sq_nonneg x]
  · rw [min_eq_left hx1.le]
    have hexp1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
    linarith

private lemma geom_psi_sum_le {ψ : ℕ → ℝ} {C_ψ θ : ℝ} (hC_ψ : 0 ≤ C_ψ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hψ_le : ∀ d, 1 ≤ d → ψ d ≤ C_ψ * θ ^ d) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ψ d ≤ C_ψ / (1 - θ) := by
  calc ∑ d ∈ Finset.Icc 1 M, ψ d ≤ ∑ d ∈ Finset.Icc 1 M, C_ψ * θ ^ d :=
        Finset.sum_le_sum fun d hd ↦ hψ_le d (Finset.mem_Icc.mp hd).1
    _ = C_ψ * ∑ d ∈ Finset.Icc 1 M, θ ^ d := by rw [Finset.mul_sum]
    _ ≤ C_ψ * ∑ d ∈ Finset.range (M + 1), θ ^ d := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hd; omega))
          fun d _ _ ↦ pow_nonneg hθ0 d) hC_ψ
    _ ≤ C_ψ * (1 - θ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hC_ψ
        rw [geom_sum_eq hθ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hθ0 (M + 1))) (sub_pos.mpr hθ1).le
    _ = C_ψ / (1 - θ) := div_eq_mul_inv _ _

private lemma psi_tail_eventually_le {m : ℕ → ℕ} {ψ : ℕ → ℝ} {C_ψ θ C_ε c_m A_pre : ℝ}
    (hC_ψ : 0 ≤ C_ψ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hψ_le : ∀ d, 1 ≤ d → ψ d ≤ C_ψ * θ ^ d)
    (hc_m : 0 < c_m) (hA_pre : 0 ≤ A_pre) (hC_ε : 0 ≤ C_ε)
    (hm_blk : ∀ᶠ k in atTop, 1 ≤ m k ∧ c_m * √((k : ℝ) / Real.log k) ≤ (m k : ℝ)) :
    ∀ᶠ k : ℕ in atTop,
      A_pre * (k : ℝ) * (C_ε * (Real.log k / k)) * ψ (m k) ≤ (Real.log k) ^ 2 / k := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · filter_upwards [hm_blk, eventually_ge_atTop 2] with k ⟨hm1, _⟩ hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
    have hψ0 : ψ (m k) ≤ 0 := by simpa [zero_pow (by omega : m k ≠ 0)] using hψ_le (m k) hm1
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hψ0).trans (by positivity)
  · let a : ℝ := -Real.log θ * c_m
    have hlogθ : Real.log θ < 0 := Real.log_neg hθ_pos hθ1
    have ha : 0 < a := mul_pos (neg_pos.mpr hlogθ) hc_m
    let M_exp : ℝ := 40320 * 256 / a ^ 8
    have hM_exp : 0 ≤ M_exp := by positivity
    let K_const : ℝ := A_pre * C_ε * C_ψ * M_exp
    have h_pre_le : ∀ᶠ k : ℕ in atTop, K_const * ((k : ℝ) ^ 2)⁻¹ ≤ 1 := by
      filter_upwards [eventually_ge_atTop (Nat.ceil √K_const + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsqrt_le_n : √K_const ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil √K_const ≤ n))
      have hsq_le : K_const ≤ (n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_n 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [← div_eq_mul_inv, div_le_one (sq_pos_of_pos hn_pos)]
      exact hsq_le
    filter_upwards [hm_blk, exp_neg_sqrt_div_log_le_const_div_cube ha, h_pre_le,
      eventually_ge_atTop 3] with k ⟨hm1, hmk_ge⟩ hexp_k hK_le hk3
    have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog1 : 1 ≤ Real.log k := by
      rw [← Real.exp_le_exp, Real.exp_log hk_pos]; linarith [Real.exp_one_lt_three]
    have hθ_pow_le : θ ^ (m k) ≤ Real.exp (-a * √((k : ℝ) / Real.log k)) := by
      rw [← Real.exp_log hθ_pos, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : -a * √((k : ℝ) / Real.log k) = Real.log θ * (c_m * √((k : ℝ) / Real.log k)) := by
        dsimp only [a]; ring
      rw [this, mul_comm (m k : ℝ) (Real.log θ)]
      exact mul_le_mul_of_nonpos_left hmk_ge hlogθ.le
    have hψ_cube : ψ (m k) ≤ C_ψ * (M_exp * ((k : ℝ) ^ 3)⁻¹) :=
      (hψ_le (m k) hm1).trans (mul_le_mul_of_nonneg_left (hθ_pow_le.trans hexp_k) hC_ψ)
    have hlog_le_sq : Real.log k / (k : ℝ) ≤ (Real.log k) ^ 2 / k := by
      gcongr; exact le_self_pow₀ hlog1 (by norm_num)
    have h_alg : A_pre * (k : ℝ) * (C_ε * (Real.log k / k)) *
        (C_ψ * (M_exp * ((k : ℝ) ^ 3)⁻¹)) =
        (K_const * ((k : ℝ) ^ 2)⁻¹) * (Real.log k / (k : ℝ)) := by
      dsimp only [K_const]; field_simp [hk_pos.ne']
    calc A_pre * (k : ℝ) * (C_ε * (Real.log k / k)) * ψ (m k)
          ≤ A_pre * (k : ℝ) * (C_ε * (Real.log k / k)) *
              (C_ψ * (M_exp * ((k : ℝ) ^ 3)⁻¹)) := by gcongr
      _ = (K_const * ((k : ℝ) ^ 2)⁻¹) * (Real.log k / (k : ℝ)) := h_alg
      _ ≤ 1 * ((Real.log k) ^ 2 / k) :=
            mul_le_mul hK_le hlog_le_sq (by positivity) zero_le_one
      _ = (Real.log k) ^ 2 / k := one_mul _

/-- **Heinrich's `[HL, Lemma 1]` asymptotic `O((log k)^2 / k)` characteristic function
approximation** using big blocks of size `P_blk k ≈ √(k / log k)`, gaps of size
`m k ≫ √(k / log k)`, exponential `ψ`-mixing `ψ d ≤ C_ψ * θ ^ d` (`0 ≤ θ < 1`),
`max_{j < N k} E‖e^{i X_{k,j}} - 1‖ ≪ (log k) / k`, and
`min_{j < N k} E(1 - cos X_{k,j}) ≫ 1 / k`. No upper bound on `N k` is required. -/
theorem isBigO_norm_integral_exp_sum_sub_exp_sum_integral
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {X : (k : ℕ) → ℕ → Ω k → ℝ} {ψ : ℕ → ℝ}
    {N P_blk m : ℕ → ℕ} {C_ψ θ C_P C_ε c_m c_δ : ℝ}
    (hmix : ∀ k, IsPsiMixing (X k) (P k) ψ) (hX : ∀ k j, Measurable (X k j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) (hC_ψ : 0 ≤ C_ψ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hψ_le : ∀ d, 1 ≤ d → ψ d ≤ C_ψ * θ ^ d)
    (hc_m : 0 < c_m) (hc_δ : 0 < c_δ) (hC_P : 0 ≤ C_P) (hC_ε : 0 ≤ C_ε)
    (hP_blk : ∀ᶠ k in atTop,
      1 ≤ P_blk k ∧ (P_blk k : ℝ) ≤ C_P * √((k : ℝ) / Real.log k))
    (hm_blk : ∀ᶠ k in atTop, 1 ≤ m k ∧ c_m * √((k : ℝ) / Real.log k) ≤ (m k : ℝ))
    (hε_le : ∀ᶠ k in atTop,
      ∀ j < N k, ∫ ω, ‖Complex.exp (Complex.I * (X k j ω : ℂ)) - 1‖ ∂(P k) ≤
        C_ε * (Real.log k / k))
    (hδ_le : ∀ᶠ k in atTop,
      ∀ j < N k, c_δ / k ≤ ∫ ω, (1 - Real.cos (X k j ω)) ∂(P k)) :
    (fun k : ℕ ↦ ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range (N k), (X k j ω : ℂ)) ∂(P k)) -
        Complex.exp (∑ j ∈ Finset.range (N k),
          ∫ ω, (Complex.exp (Complex.I * (X k j ω : ℂ)) - 1) ∂(P k))‖)
      =O[atTop] fun k : ℕ ↦ (Real.log k) ^ 2 / k := by
  let S_bound : ℝ := 1 / 2 + C_ψ / (1 - θ)
  have hS_bound_pos : 0 < S_bound := by positivity
  have hlog_div_tendsto : Tendsto (fun k : ℕ ↦ (Real.log k) ^ 2 / k) atTop (𝓝 0) := by
    have h1 : ∀ᶠ k : ℕ in atTop, 0 ≤ (Real.log k) ^ 2 / (k : ℝ) ∧
        (Real.log k) ^ 2 / (k : ℝ) ≤ 16 / √(k : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
      have hlog_sqrt : Real.log k ≤ 4 * √(√(k : ℝ)) := by
        have h1 : (√(k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
        have h2 : (√(√(k : ℝ))) ^ 2 = √(k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
        have hlog_eq : Real.log k = 4 * Real.log (√(√(k : ℝ))) := by
          calc Real.log k = Real.log ((√(k : ℝ)) ^ 2) := by rw [h1]
            _ = 2 * Real.log (√(k : ℝ)) := by rw [Real.log_pow]; norm_num
            _ = 2 * Real.log ((√(√(k : ℝ))) ^ 2) := by rw [h2]
            _ = 2 * (2 * Real.log (√(√(k : ℝ)))) := by rw [Real.log_pow]; norm_num
            _ = 4 * Real.log (√(√(k : ℝ))) := by ring
        rw [hlog_eq]
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos))]
      refine ⟨by positivity, ?_⟩
      have hsq : (Real.log k) ^ 2 ≤ 16 * √(k : ℝ) := by
        calc (Real.log k) ^ 2 ≤ (4 * √(√(k : ℝ))) ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_sqrt 2
          _ = 16 * √(k : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg (k : ℝ))]; norm_num
      calc (Real.log k) ^ 2 / (k : ℝ) ≤ (16 * √(k : ℝ)) / (k : ℝ) := by gcongr
        _ = 16 / √(k : ℝ) := by
          rw [div_eq_div_iff hk_pos.ne' (Real.sqrt_pos.mpr hk_pos).ne']
          nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  have h_small_eps : ∀ᶠ k : ℕ in atTop,
      (P_blk k : ℝ) * (C_ε * (Real.log k / k)) ^ 2 * S_bound ≤
        (1 / 4 : ℝ) * min 1 ((P_blk k : ℝ) * (c_δ / k)) := by
    have h_ratio :
        Tendsto (fun k : ℕ ↦ C_ε ^ 2 * S_bound * ((Real.log k) ^ 2 / k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_ε ^ 2 * S_bound)).mul hlog_div_tendsto
    have h_p_eps : ∀ᶠ k : ℕ in atTop,
        (P_blk k : ℝ) * (C_ε * (Real.log k / k)) ^ 2 * S_bound ≤ 1 / 4 := by
      have h_zero : Tendsto (fun k : ℕ ↦ C_P * C_ε ^ 2 * S_bound *
          (√((k : ℝ) / Real.log k) * ((Real.log k) ^ 2 / k ^ 2))) atTop (𝓝 0) := by
        have h_sub : ∀ᶠ k : ℕ in atTop,
            0 ≤ √((k : ℝ) / Real.log k) * ((Real.log k) ^ 2 / (k : ℝ) ^ 2) ∧
            √((k : ℝ) / Real.log k) * ((Real.log k) ^ 2 / (k : ℝ) ^ 2) ≤
              (Real.log k) ^ 2 / (k : ℝ) := by
          filter_upwards [eventually_ge_atTop 3] with k hk
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          have hlog1 : 1 ≤ Real.log k := by
            rw [← Real.exp_le_exp, Real.exp_log hk_pos]; linarith [Real.exp_one_lt_three]
          have hlog_pos : 0 < Real.log k := by linarith
          have hsqrt_le : √((k : ℝ) / Real.log k) ≤ (k : ℝ) := by
            rw [Real.sqrt_le_left hk_pos.le]
            exact (div_le_self hk_pos.le hlog1).trans (le_self_pow₀ (by linarith) (by norm_num))
          refine ⟨by positivity, ?_⟩
          calc √((k : ℝ) / Real.log k) * ((Real.log k) ^ 2 / (k : ℝ) ^ 2)
              ≤ (k : ℝ) * ((Real.log k) ^ 2 / (k : ℝ) ^ 2) := by gcongr
            _ = (Real.log k) ^ 2 / (k : ℝ) := by field_simp [hk_pos.ne']
        simpa only [mul_zero] using (tendsto_const_nhds (x := C_P * C_ε ^ 2 * S_bound)).mul
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div_tendsto
            (h_sub.mono fun _ h ↦ h.1) (h_sub.mono fun _ h ↦ h.2))
      filter_upwards [hP_blk, h_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_ge_atTop 2] with k ⟨_, hPk_le⟩ hlt hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
      calc (P_blk k : ℝ) * (C_ε * (Real.log k / k)) ^ 2 * S_bound
          ≤ (C_P * √((k : ℝ) / Real.log k)) * (C_ε * (Real.log k / k)) ^ 2 * S_bound := by gcongr
        _ = C_P * C_ε ^ 2 * S_bound *
              (√((k : ℝ) / Real.log k) * ((Real.log k) ^ 2 / (k : ℝ) ^ 2)) := by ring
        _ ≤ 1 / 4 := hlt.le
    filter_upwards [h_p_eps,
      h_ratio.eventually (gt_mem_nhds (div_pos hc_δ (by norm_num : (0 : ℝ) < 4))),
      eventually_ge_atTop 2] with k h14 hrat hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine le_min (by linarith) ?_
    calc (P_blk k : ℝ) * (C_ε * (Real.log k / k)) ^ 2 * S_bound
        = ((P_blk k : ℝ) / k) * (C_ε ^ 2 * S_bound * ((Real.log k) ^ 2 / k)) := by
          field_simp [hk_pos.ne']
      _ ≤ ((P_blk k : ℝ) / k) * (c_δ / 4) :=
            mul_le_mul_of_nonneg_left hrat.le (by positivity)
      _ = (1 / 4 : ℝ) * ((P_blk k : ℝ) * (c_δ / k)) := by ring
  let A_pre : ℝ := 4 * (C_P + 1 / c_δ)
  have hA_pre : 0 ≤ A_pre := by positivity
  have h_psi := psi_tail_eventually_le hC_ψ hθ0 hθ1 hψ_le hc_m hA_pre hC_ε hm_blk
  let C_total : ℝ := 1 + 4 * (C_P + 1 / c_δ) * C_ε ^ 2 * (2 * (C_ψ / (1 - θ)) + 1 / 2)
  refine Asymptotics.isBigO_iff.mpr ⟨C_total, ?_⟩
  filter_upwards [hP_blk, hm_blk, hε_le, hδ_le, h_small_eps, h_psi,
    eventually_ge_atTop 3] with k ⟨hPk1, hPk_le⟩ ⟨hmk1, _⟩ hε_k hδ_k h_small h_psi_k hk3
  have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log k := by
    rw [← Real.exp_le_exp, Real.exp_log hk_pos]; linarith [Real.exp_one_lt_three]
  let ε_k : ℝ := C_ε * (Real.log k / k)
  let δ_k : ℝ := c_δ / k
  have hε_nn : 0 ≤ ε_k := by positivity
  have hS_P_le : 1 / 2 + ∑ d ∈ Finset.Icc 1 (P_blk k), ψ d ≤ S_bound := by
    have := geom_psi_sum_le hC_ψ hθ0 hθ1 hψ_le (P_blk k)
    dsimp only [S_bound]; linarith
  have hS_m_le : ∑ d ∈ Finset.Icc 1 (m k - 1), ψ d ≤ C_ψ / (1 - θ) :=
    geom_psi_sum_le hC_ψ hθ0 hθ1 hψ_le (m k - 1)
  have hx_pos : 0 < (P_blk k : ℝ) * δ_k := by positivity
  have hmin_pos : 0 < min 1 ((P_blk k : ℝ) * δ_k) := lt_min zero_lt_one hx_pos
  have h1_sub_exp := one_sub_exp_neg_ge_half_min hx_pos.le
  rw [← neg_mul] at h1_sub_exp
  let S_P := 1 / 2 + ∑ d ∈ Finset.Icc 1 (P_blk k), ψ d
  let ρ_k : ℝ := Real.exp (-(P_blk k : ℝ) * δ_k) + (P_blk k : ℝ) * ε_k ^ 2 * S_P
  have hρ_gap : (1 / 4 : ℝ) * min 1 ((P_blk k : ℝ) * δ_k) ≤ 1 - ρ_k := by
    have h_eps_S : (P_blk k : ℝ) * ε_k ^ 2 * S_P ≤
        (1 / 4 : ℝ) * min 1 ((P_blk k : ℝ) * δ_k) :=
      (mul_le_mul_of_nonneg_left hS_P_le (by positivity)).trans
        (by simpa only [ε_k, δ_k] using h_small)
    dsimp only [ρ_k]; linarith
  have hρ_lt_one : ρ_k < 1 := by linarith
  have hinv_le : (1 - ρ_k)⁻¹ ≤ 4 * (1 + k / ((P_blk k : ℝ) * c_δ)) := by
    have hinv1 := inv_anti₀ (by positivity : 0 < (1 / 4 : ℝ) * min 1 ((P_blk k : ℝ) * δ_k)) hρ_gap
    have hmin_inv : (min 1 ((P_blk k : ℝ) * δ_k))⁻¹ ≤ 1 + k / ((P_blk k : ℝ) * c_δ) := by
      rcases le_total 1 ((P_blk k : ℝ) * δ_k) with hle | hle
      · rw [min_eq_left hle, inv_one]
        linarith [show 0 ≤ (k : ℝ) / ((P_blk k : ℝ) * c_δ) by positivity]
      · rw [min_eq_right hle]
        have h_eq : ((P_blk k : ℝ) * δ_k)⁻¹ = (k : ℝ) / ((P_blk k : ℝ) * c_δ) := by
          dsimp only [δ_k]; field_simp [hk_pos.ne', hc_δ.ne']
        rw [h_eq]; linarith
    calc (1 - ρ_k)⁻¹ ≤ ((1 / 4 : ℝ) * min 1 ((P_blk k : ℝ) * δ_k))⁻¹ := hinv1
      _ = 4 * (min 1 ((P_blk k : ℝ) * δ_k))⁻¹ := by ring
      _ ≤ 4 * (1 + k / ((P_blk k : ℝ) * c_δ)) := by gcongr
  have hPk_inv_le : (1 - ρ_k)⁻¹ * (P_blk k : ℝ) ≤ A_pre * (k : ℝ) := by
    have hsqrt_le_k : √((k : ℝ) / Real.log k) ≤ (k : ℝ) := by
      rw [Real.sqrt_le_left hk_pos.le]
      exact (div_le_self hk_pos.le hlog1).trans (le_self_pow₀ (by linarith) (by norm_num))
    calc (1 - ρ_k)⁻¹ * (P_blk k : ℝ)
        ≤ 4 * (1 + k / ((P_blk k : ℝ) * c_δ)) * (P_blk k : ℝ) := by gcongr
      _ = 4 * ((P_blk k : ℝ) + k / c_δ) := by
            have hPk_pos : (0 : ℝ) < (P_blk k : ℝ) := by positivity
            field_simp [hPk_pos.ne', hc_δ.ne']
      _ ≤ 4 * (C_P * √((k : ℝ) / Real.log k) + k / c_δ) := by gcongr
      _ ≤ 4 * (C_P * (k : ℝ) + (1 / c_δ) * (k : ℝ)) := by gcongr; rw [one_div_mul_eq_div]
      _ = A_pre * (k : ℝ) := by dsimp only [A_pre]; ring
  have hmain := norm_integral_exp_sum_sub_exp_sum_integral_le_of_lt_one
    (hmix k) (hX k) hψ_nn hPk1 hmk1 hε_nn hε_k hδ_k hρ_lt_one
  dsimp only at hmain
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hk_pos.le)]
  refine hmain.trans ?_
  have h_sum_bound : (∑ d ∈ Finset.Icc 1 (m k - 1), ψ d) + S_P ≤ 2 * (C_ψ / (1 - θ)) + 1 / 2 := by
    dsimp only [S_P, S_bound] at hS_P_le ⊢
    linarith [hS_m_le, hS_P_le]
  calc (1 - ρ_k)⁻¹ * ((P_blk k : ℝ) * ε_k * ψ (m k) +
          (P_blk k : ℝ) * ε_k ^ 2 * ((∑ d ∈ Finset.Icc 1 (m k - 1), ψ d) + S_P))
      = ((1 - ρ_k)⁻¹ * (P_blk k : ℝ)) * (ε_k * ψ (m k)) +
          ((1 - ρ_k)⁻¹ * (P_blk k : ℝ)) *
            (ε_k ^ 2 * ((∑ d ∈ Finset.Icc 1 (m k - 1), ψ d) + S_P)) := by ring
    _ ≤ (A_pre * (k : ℝ)) * (ε_k * ψ (m k)) +
          (A_pre * (k : ℝ)) * (ε_k ^ 2 * (2 * (C_ψ / (1 - θ)) + 1 / 2)) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right hPk_inv_le (mul_nonneg hε_nn (hψ_nn _))) ?_
            exact mul_le_mul hPk_inv_le (mul_le_mul_of_nonneg_left h_sum_bound (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun d _ ↦ hψ_nn d)
                (add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ hψ_nn d))))
              (by positivity)
    _ ≤ (Real.log k) ^ 2 / k +
          (4 * (C_P + 1 / c_δ) * C_ε ^ 2 * (2 * (C_ψ / (1 - θ)) + 1 / 2)) *
            ((Real.log k) ^ 2 / k) := by
            refine add_le_add ?_ ?_
            · simpa only [mul_assoc, ε_k] using h_psi_k
            · dsimp only [A_pre, ε_k]
              have h_alg : 4 * (C_P + 1 / c_δ) * (k : ℝ) *
                  ((C_ε * (Real.log k / k)) ^ 2 * (2 * (C_ψ / (1 - θ)) + 1 / 2)) =
                  4 * (C_P + 1 / c_δ) * C_ε ^ 2 * (2 * (C_ψ / (1 - θ)) + 1 / 2) *
                    ((Real.log k) ^ 2 / k) := by field_simp [hk_pos.ne']
              exact h_alg.le
    _ = C_total * ((Real.log k) ^ 2 / k) := by dsimp only [C_total]; ring

/-- Linear-in-`N` `O((log k)^2 / k)` specialization of Heinrich's `[HL, Lemma 1]` when
`N k ≤ C_N * k`, `1 ≤ P_blk k`, `m k ≥ c_m * √(k / log k)`, `ψ d ≤ C_ψ * θ ^ d` (`0 ≤ θ < 1`),
and `max_{j < N k} E‖e^{i X_{k,j}} - 1‖ ≤ C_ε * (log k / k)`. -/
theorem isBigO_norm_integral_exp_sum_sub_exp_sum_integral_of_card_le
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {X : (k : ℕ) → ℕ → Ω k → ℝ} {ψ : ℕ → ℝ}
    {N P_blk m : ℕ → ℕ} {C_ψ θ C_N C_ε c_m : ℝ}
    (hmix : ∀ k, IsPsiMixing (X k) (P k) ψ) (hX : ∀ k j, Measurable (X k j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) (hC_ψ : 0 ≤ C_ψ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hψ_le : ∀ d, 1 ≤ d → ψ d ≤ C_ψ * θ ^ d)
    (hc_m : 0 < c_m) (hC_N : 0 ≤ C_N) (hC_ε : 0 ≤ C_ε)
    (hN_le : ∀ᶠ k in atTop, (N k : ℝ) ≤ C_N * k)
    (hP_blk : ∀ᶠ k in atTop, 1 ≤ P_blk k)
    (hm_blk : ∀ᶠ k in atTop, 1 ≤ m k ∧ c_m * √((k : ℝ) / Real.log k) ≤ (m k : ℝ))
    (hε_le : ∀ᶠ k in atTop,
      ∀ j < N k, ∫ ω, ‖Complex.exp (Complex.I * (X k j ω : ℂ)) - 1‖ ∂(P k) ≤
        C_ε * (Real.log k / k)) :
    (fun k : ℕ ↦ ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.range (N k), (X k j ω : ℂ)) ∂(P k)) -
        Complex.exp (∑ j ∈ Finset.range (N k),
          ∫ ω, (Complex.exp (Complex.I * (X k j ω : ℂ)) - 1) ∂(P k))‖)
      =O[atTop] fun k : ℕ ↦ (Real.log k) ^ 2 / k := by
  have h_psi := psi_tail_eventually_le hC_ψ hθ0 hθ1 hψ_le hc_m hC_N hC_ε hm_blk
  let C_total : ℝ := 1 + C_N * C_ε ^ 2 * (1 / 2 + 2 * (C_ψ / (1 - θ)))
  refine Asymptotics.isBigO_iff.mpr ⟨C_total, ?_⟩
  filter_upwards [hN_le, hP_blk, hm_blk, hε_le, h_psi,
    eventually_ge_atTop 2] with k hNk hPk1 ⟨hmk1, _⟩ hε_k h_psi_k hk2
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
  let ε_k : ℝ := C_ε * (Real.log k / k)
  have hε_nn : 0 ≤ ε_k := by positivity
  have hbase := norm_integral_exp_sum_sub_exp_sum_integral_le_linear
    (hmix k) (hX k) hψ_nn hPk1 hmk1 hε_nn hε_k
  have hS_m : ∑ d ∈ Finset.Icc 1 (m k - 1), ψ d ≤ C_ψ / (1 - θ) :=
    geom_psi_sum_le hC_ψ hθ0 hθ1 hψ_le (m k - 1)
  have hS_P : ∑ d ∈ Finset.Icc 1 (P_blk k), ψ d ≤ C_ψ / (1 - θ) :=
    geom_psi_sum_le hC_ψ hθ0 hθ1 hψ_le (P_blk k)
  have hsum_nn :
      0 ≤ 1 / 2 + ∑ d ∈ Finset.Icc 1 (m k - 1), ψ d + ∑ d ∈ Finset.Icc 1 (P_blk k), ψ d :=
    add_nonneg (add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ hψ_nn d))
      (Finset.sum_nonneg fun d _ ↦ hψ_nn d)
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hk_pos.le)]
  refine hbase.trans ?_
  calc (N k : ℝ) * ε_k * ψ (m k) +
        (N k : ℝ) * ε_k ^ 2 *
          (1 / 2 + ∑ d ∈ Finset.Icc 1 (m k - 1), ψ d + ∑ d ∈ Finset.Icc 1 (P_blk k), ψ d)
      ≤ (C_N * (k : ℝ)) * ε_k * ψ (m k) +
          (C_N * (k : ℝ)) * ε_k ^ 2 * (1 / 2 + 2 * (C_ψ / (1 - θ))) := by
            refine add_le_add (by gcongr; exact hψ_nn _) ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_right hNk (sq_nonneg _))
              (by linarith [hS_m, hS_P]) hsum_nn (by positivity)
    _ ≤ (Real.log k) ^ 2 / k +
          (C_N * C_ε ^ 2 * (1 / 2 + 2 * (C_ψ / (1 - θ)))) * ((Real.log k) ^ 2 / k) := by
            refine add_le_add ?_ ?_
            · simpa only [mul_assoc, ε_k] using h_psi_k
            · dsimp only [ε_k]
              have h_alg : C_N * (k : ℝ) * (C_ε * (Real.log k / k)) ^ 2 *
                  (1 / 2 + 2 * (C_ψ / (1 - θ))) =
                  C_N * C_ε ^ 2 * (1 / 2 + 2 * (C_ψ / (1 - θ))) * ((Real.log k) ^ 2 / k) := by
                field_simp [hk_pos.ne']
              exact h_alg.le
    _ = C_total * ((Real.log k) ^ 2 / k) := by dsimp only [C_total]; ring

end ProbabilityTheory
