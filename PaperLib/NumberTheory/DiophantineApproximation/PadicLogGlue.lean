module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
import PaperLib.NumberTheory.DiophantineApproximation.PadicHankelVal
import PaperLib.NumberTheory.DiophantineApproximation.PadicInterpDet
import PaperLib.NumberTheory.DiophantineApproximation.PadicLogReduce
import PaperLib.NumberTheory.DiophantineApproximation.PadicParamBnd
import PaperLib.NumberTheory.DiophantineApproximation.PadicSublatDet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Binomial
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.NumberTheory.Padics.PadicValRat
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# Explicit $p$-Adic Valuation Unification for Two Rational Logarithms

Assembles the odd-prime ($p \ge 3$) sublattice trapezoid interpolation-determinant closure and the
$2$-adic ($p = 2$) Minkowski-reduced lifted-triangle interpolation-determinant closure to prove the
explicit Bugeaud–Laurent upper bound on $v_p(\alpha_1^{b_1} - \alpha_2^{b_2})$ over $\mathbb{Q}$
under standard Lean axioms.

## Main declarations

- `normLogRatio`, `normLogRatio_def`, `normLogRatio_symm`, `ten_le_normLogRatio`,
  `fourteen_lt_normLogRatio_two`, `normLogRatio_three_one_one_three_three`.
- `padicValRat_pow_sub_pow_le_normLogRatio`, `padicValRat_pow_sub_pow_le_explicit`.
- `exists_gt_padicLogBound_of_logHeight_gt`.
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix

namespace NumberTheory.DiophantineApproximation.PadicLogGlue

/-! ### 1. Normalized Logarithmic Factor and Ground Producers -/

/-- Normalized logarithmic factor $H = B' / \log p$, where
$B' = \max(\log(b_1 / \log A_2 + b_2 / \log A_1) + \log\log p + 0.4, 10, 10 \log p)$. -/
noncomputable def normLogRatio (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  max (Real.log ((b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁) + Real.log (Real.log p) + 0.4)
    (max 10 (10 * Real.log p)) / Real.log p

/-- Definitional unfolding of `normLogRatio`. -/
theorem normLogRatio_def (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    normLogRatio p b₁ b₂ A₁ A₂ =
      max (Real.log ((b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁) +
          Real.log (Real.log p) + 0.4)
        (max 10 (10 * Real.log p)) / Real.log p := rfl

/-- Symmetry of `normLogRatio` under swapping $(b_1, A_1)$ and $(b_2, A_2)$. -/
theorem normLogRatio_symm (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    normLogRatio p b₁ b₂ A₁ A₂ = normLogRatio p b₂ b₁ A₂ A₁ := by
  simp only [normLogRatio, add_comm ((b₁ : ℝ) / Real.log A₂)]

/-- Lower bound $10 \le \mathrm{normLogRatio}(p, b_1, b_2, A_1, A_2)$ for every prime $p$. -/
theorem ten_le_normLogRatio {p : ℕ} (hp : p.Prime) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    10 ≤ normLogRatio p b₁ b₂ A₁ A₂ := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  rw [normLogRatio, le_div_iff₀ hlogp]
  exact (le_max_right 10 (10 * Real.log (p : ℝ))).trans (le_max_right _ _)

/-- Strict $2$-adic lower bound $14 < \mathrm{normLogRatio}(2, b_1, b_2, A_1, A_2)$. -/
theorem fourteen_lt_normLogRatio_two (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    14 < normLogRatio 2 b₁ b₂ A₁ A₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h10 : 10 / Real.log 2 ≤ normLogRatio 2 b₁ b₂ A₁ A₂ := by
    rw [normLogRatio]
    simp only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right ((le_max_left 10 _).trans (le_max_right _ _)) hlog2.le
  exact PadicParamBnd.ten_div_log_two_gt_fourteen.trans_le h10

/-- Exact closed ground evaluation $\mathrm{normLogRatio}(3, 1, 1, 3, 3) = 10$. -/
theorem normLogRatio_three_one_one_three_three :
    normLogRatio 3 1 1 3 3 = 10 := by
  have hlog3_gt : (1.098 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  rw [normLogRatio]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hsum : (1 : ℝ) / Real.log 3 + 1 / Real.log 3 = 2 / Real.log 3 := by ring
  have hmax_in : max (10 : ℝ) (10 * Real.log 3) = 10 * Real.log 3 := max_eq_right (by linarith)
  rw [hsum, Real.log_div two_ne_zero hlog3_pos.ne', hmax_in, max_eq_right (by linarith)]
  exact mul_div_cancel_right₀ 10 hlog3_pos.ne'

/-! ### 2. Exponent GCD Valuation, Scaling, and Chebyshev Helpers -/

private theorem two_mul_div_two_choose (N : ℕ) : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, mul_assoc 2 m (2 * m - 1), Nat.mul_div_right _ Nat.zero_lt_two]
  · rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_right _ Nat.zero_lt_two]

private theorem mul_logp_le_exp_sub {p b₁ : ℕ} (b₂ : ℕ) (hp : p.Prime) (hb₁ : 1 ≤ b₁)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 < A₂) :
    let b' : ℝ := (b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁
    let H : ℝ := normLogRatio p b₁ b₂ A₁ A₂
    0 < b' ∧ Real.log (b' * Real.log p) ≤ H * Real.log p ∧
      b' * Real.log p ≤ Real.exp (H * Real.log p - 2 / 5) := by
  intro b' H
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have ha₁ : 0 < Real.log A₁ := Real.log_pos hA₁
  have ha₂ : 0 < Real.log A₂ := Real.log_pos hA₂
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁
  have hb'_pos : 0 < b' :=
    add_pos_of_pos_of_nonneg (div_pos hb₁_pos ha₂) (div_nonneg (Nat.cast_nonneg b₂) ha₁.le)
  have hH_mul : H * Real.log (p : ℝ) =
      max (Real.log b' + Real.log (Real.log (p : ℝ)) + 0.4) (max 10 (10 * Real.log (p : ℝ))) :=
    div_mul_cancel₀ _ hlogp.ne'
  have hlog_le : Real.log (b' * Real.log (p : ℝ)) + 2 / 5 ≤ H * Real.log (p : ℝ) := by
    rw [hH_mul, Real.log_mul hb'_pos.ne' hlogp.ne', show (2 / 5 : ℝ) = 0.4 by norm_num]
    exact le_max_left _ _
  refine ⟨hb'_pos, by linarith, ?_⟩
  rw [← Real.exp_log (mul_pos hb'_pos hlogp)]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem padicValNat_gcd_le {p b₁ b₂ : ℕ} (hp : p.Prime) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 < A₂)
    (hu₁ : 1 ≤ Real.log A₁ / Real.log p) (hu₂ : 1 ≤ Real.log A₂ / Real.log p) :
    (padicValNat p (Nat.gcd b₁ b₂) : ℝ) ≤
      normLogRatio p b₁ b₂ A₁ A₂ + min (Real.log A₁ / Real.log p) (Real.log A₂ / Real.log p) := by
  have : Fact p.Prime := ⟨hp⟩
  set logp : ℝ := Real.log (p : ℝ)
  have hlogp : 0 < logp := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hlog2_le : Real.log 2 ≤ logp :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hp.two_le)
  set u₁ : ℝ := Real.log A₁ / logp
  set u₂ : ℝ := Real.log A₂ / logp
  set b' : ℝ := (b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁
  set H : ℝ := normLogRatio p b₁ b₂ A₁ A₂
  obtain ⟨hb'_pos, hlog_bp, _⟩ := mul_logp_le_exp_sub b₂ hp hb₁ hA₁ hA₂
  set k : ℕ := padicValNat p (Nat.gcd b₁ b₂)
  have hdvd : p ^ k ∣ Nat.gcd b₁ b₂ := by
    rw [show k = multiplicity p (Nat.gcd b₁ b₂) from Nat.padicValNat_def]
    exact pow_multiplicity_dvd p (Nat.gcd b₁ b₂)
  have hpk_b₁ : (p : ℝ) ^ k ≤ (b₁ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hb₁ (hdvd.trans (Nat.gcd_dvd_left b₁ b₂))
  have hpk_b₂ : (p : ℝ) ^ k ≤ (b₂ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hb₂ (hdvd.trans (Nat.gcd_dvd_right b₁ b₂))
  have ha₁_pos : 0 < Real.log A₁ := Real.log_pos hA₁
  have ha₂_pos : 0 < Real.log A₂ := Real.log_pos hA₂
  have hb₁_ub : (b₁ : ℝ) ≤ (b' * logp) * u₂ := by
    have h1 : (b₁ : ℝ) / Real.log A₂ ≤ b' :=
      le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg b₂) ha₁_pos.le)
    have h2 : (b₁ : ℝ) ≤ b' * Real.log A₂ := (div_le_iff₀ ha₂_pos).mp h1
    have ha₂_eq : Real.log A₂ = logp * u₂ := by
      dsimp only [u₂]
      field_simp [hlogp.ne']
    linarith [show b' * Real.log A₂ = (b' * logp) * u₂ by rw [ha₂_eq, mul_assoc]]
  have hb₂_ub : (b₂ : ℝ) ≤ (b' * logp) * u₁ := by
    have h1 : (b₂ : ℝ) / Real.log A₁ ≤ b' :=
      le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg b₁) ha₂_pos.le)
    have h2 : (b₂ : ℝ) ≤ b' * Real.log A₁ := (div_le_iff₀ ha₁_pos).mp h1
    have ha₁_eq : Real.log A₁ = logp * u₁ := by
      dsimp only [u₁]
      field_simp [hlogp.ne']
    linarith [show b' * Real.log A₁ = (b' * logp) * u₁ by rw [ha₁_eq, mul_assoc]]
  set m : ℝ := min u₁ u₂
  have hm_ge1 : 1 ≤ m := le_min hu₁ hu₂
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  have hpk_min : (p : ℝ) ^ k ≤ (b' * logp) * m := by
    rcases min_choice u₁ u₂ with hm | hm
    · rw [show m = u₁ from hm]
      exact hpk_b₂.trans hb₂_ub
    · rw [show m = u₂ from hm]
      exact hpk_b₁.trans hb₁_ub
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_pk := Real.log_le_log (pow_pos hp_pos k) hpk_min
  rw [Real.log_pow, Real.log_mul (mul_pos hb'_pos hlogp).ne' hm_pos.ne'] at hlog_pk
  have hlog_m : Real.log m ≤ m * logp := by
    have hsub := Real.log_le_sub_one_of_pos (half_pos hm_pos)
    rw [Real.log_div hm_pos.ne' two_ne_zero] at hsub
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm_log2 : m / 2 - 1 + Real.log 2 ≤ m * Real.log 2 := by nlinarith
    have hm_logp : m * Real.log 2 ≤ m * logp := mul_le_mul_of_nonneg_left hlog2_le hm_pos.le
    linarith
  have hprod_le : (k : ℝ) * logp ≤ (H + m) * logp := by nlinarith
  exact le_of_mul_le_mul_right hprod_le hlogp

private theorem diamond_linComb_le {u₁ u₂ T c₁ c₂ B : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hB : c₂ / u₁ + c₁ / u₂ ≤ B) {r s : ℤ}
    (hmem : u₁ * |(r : ℝ)| + u₂ * |(s : ℝ)| ≤ T) :
    |(r : ℝ) * c₂ + (s : ℝ) * c₁| ≤ T * B := by
  have htri : |(r : ℝ) * c₂ + (s : ℝ) * c₁| ≤ |(r : ℝ)| * c₂ + |(s : ℝ)| * c₁ :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hc₂, abs_of_nonneg hc₁])
  have hid : |(r : ℝ)| * c₂ + |(s : ℝ)| * c₁ =
      (u₁ * |(r : ℝ)|) * (c₂ / u₁) + (u₂ * |(s : ℝ)|) * (c₁ / u₂) := by
    field_simp [hu₁.ne', hu₂.ne']
  have hprod : (u₁ * |(r : ℝ)|) * (c₂ / u₁) + (u₂ * |(s : ℝ)|) * (c₁ / u₂) ≤
      (u₁ * |(r : ℝ)| + u₂ * |(s : ℝ)|) * (c₂ / u₁ + c₁ / u₂) := by
    have hr_nn : 0 ≤ u₁ * |(r : ℝ)| := by positivity
    have hs_nn : 0 ≤ u₂ * |(s : ℝ)| := by positivity
    have hq₁ : 0 ≤ c₂ / u₁ := div_nonneg hc₂ hu₁.le
    have hq₂ : 0 ≤ c₁ / u₂ := div_nonneg hc₁ hu₂.le
    nlinarith
  have hT_nn : 0 ≤ u₁ * |(r : ℝ)| + u₂ * |(s : ℝ)| := by positivity
  have hq_nn : 0 ≤ c₂ / u₁ + c₁ / u₂ := add_nonneg (div_nonneg hc₂ hu₁.le) (div_nonneg hc₁ hu₂.le)
  exact htri.trans (hid.trans_le (hprod.trans (mul_le_mul hmem hB hq_nn (hT_nn.trans hmem))))

private theorem odd_sr2_sqrt_scale {d N : ℕ} (hd : 1 ≤ d) {u₁ u₂ T_u logp L₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hT : 0 ≤ T_u) (hlogp : 0 < logp) (hL₂ : 0 ≤ L₂) :
    let ch_u := PadicSublatDet.sublatCosetShift d u₁ u₂
    let R_u := T_u + (u₁ + u₂) / 2 + ch_u
    let R_a := T_u * logp + (u₁ * logp + u₂ * logp) / 2 +
      PadicSublatDet.sublatCosetShift d (u₁ * logp) (u₂ * logp)
    let sr2_u := 9 / 25 * (N : ℝ) * R_u ^ 2 + 1432 / 9375 * R_u ^ 4 / ((d : ℝ) * u₁ * u₂)
    let sr2_a := 9 / 25 * (N : ℝ) * R_a ^ 2 +
      1432 / 9375 * R_a ^ 4 / ((d : ℝ) * (u₁ * logp) * (u₂ * logp))
    2 * Real.sqrt (2 * L₂ * sr2_a) = 2 * Real.sqrt (2 * L₂ * sr2_u) * logp := by
  intro ch_u R_u R_a sr2_u sr2_a
  have hch_a : PadicSublatDet.sublatCosetShift d (u₁ * logp) (u₂ * logp) = ch_u * logp := by
    dsimp only [ch_u]
    rw [PadicSublatDet.sublatCosetShift_def, PadicSublatDet.sublatCosetShift_def]
    split_ifs
    · ring
    · have hmax_eq : max (u₁ * logp) (u₂ * logp) = max u₁ u₂ * logp := by
        rcases le_total u₁ u₂ with hu | hu
        · rw [max_eq_right hu, max_eq_right (mul_le_mul_of_nonneg_right hu hlogp.le)]
        · rw [max_eq_left hu, max_eq_left (mul_le_mul_of_nonneg_right hu hlogp.le)]
      rw [hmax_eq]
      ring
  have hRa : R_a = R_u * logp := by
    dsimp only [R_a, R_u]
    rw [hch_a]
    ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsr2_eq : sr2_a = sr2_u * logp ^ 2 := by
    dsimp only [sr2_a, sr2_u]
    rw [hRa]
    field_simp [hd_ne, hu₁.ne', hu₂.ne', hlogp.ne']
  have hch_nn : 0 ≤ ch_u := PadicSublatDet.sublatCosetShift_nonneg d (Or.inl hu₁.le)
  have hRu_nn : 0 ≤ R_u := by positivity
  have hsr2_nn : 0 ≤ sr2_u := by
    dsimp only [sr2_u]
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  rw [hsr2_eq, show 2 * L₂ * (sr2_u * logp ^ 2) = (2 * L₂ * sr2_u) * logp ^ 2 by ring,
    Real.sqrt_mul (by positivity) (logp ^ 2), Real.sqrt_sq hlogp.le]
  ring

private theorem even_K4_scale {u₁' u₂' T_u log2 L43 : ℝ}
    (hu₁' : 0 < u₁') (hu₂' : 0 < u₂') (hT : 0 ≤ T_u) (hlog2 : 0 < log2)
    (hu₁'_lt : u₁' < T_u) (hu₂'_lt : u₂' < T_u) :
    let a₁' := u₁' * log2
    let a₂' := u₂' * log2
    let T_a := T_u * log2
    let a_t₁ := min a₁' (T_a + 1)
    let a_t₂ := min a₂' (T_a + 1)
    L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a_t₁ * a_t₂))) ^ ((1 : ℝ) / 4) *
        (T_a + (a_t₁ + a_t₂) / 2) ^ ((3 : ℝ) / 2) =
      (L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (u₁' * u₂'))) ^ ((1 : ℝ) / 4) *
        (T_u + (u₁' + u₂') / 2) ^ ((3 : ℝ) / 2)) * log2 := by
  intro a₁' a₂' T_a a_t₁ a_t₂
  have ht₁ : a_t₁ = a₁' :=
    min_eq_left ((mul_lt_mul_of_pos_right hu₁'_lt hlog2).le.trans (by linarith))
  have ht₂ : a_t₂ = a₂' :=
    min_eq_left ((mul_lt_mul_of_pos_right hu₂'_lt hlog2).le.trans (by linarith))
  rw [ht₁, ht₂]
  set R_u : ℝ := T_u + (u₁' + u₂') / 2
  have hRu_nn : 0 ≤ R_u := by positivity
  have hRt : T_a + (a₁' + a₂') / 2 = R_u * log2 := by
    dsimp only [T_a, a₁', a₂', R_u]
    ring
  have hRt_pow : (R_u * log2) ^ ((3 : ℝ) / 2) =
      R_u ^ ((3 : ℝ) / 2) * (log2 ^ ((1 : ℝ) / 2) * log2) := by
    rw [Real.mul_rpow hRu_nn hlog2.le,
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hlog2, Real.rpow_one]
  have hden_pow : (2 / (15 * (a₁' * a₂'))) ^ ((1 : ℝ) / 4) * log2 ^ ((1 : ℝ) / 2) =
      (2 / (15 * (u₁' * u₂'))) ^ ((1 : ℝ) / 4) := by
    have hsq : log2 ^ ((1 : ℝ) / 2) = (log2 ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog2.le]
      norm_num
    rw [hsq, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    dsimp only [a₁', a₂']
    field_simp [hu₁'.ne', hu₂'.ne', hlog2.ne']
  rw [hRt, hRt_pow]
  calc L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a₁' * a₂'))) ^ ((1 : ℝ) / 4) *
        (R_u ^ ((3 : ℝ) / 2) * (log2 ^ ((1 : ℝ) / 2) * log2))
      = L43 ^ ((3 : ℝ) / 4) *
          ((2 / (15 * (a₁' * a₂'))) ^ ((1 : ℝ) / 4) * log2 ^ ((1 : ℝ) / 2)) *
          R_u ^ ((3 : ℝ) / 2) * log2 := by ring
    _ = (L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (u₁' * u₂'))) ^ ((1 : ℝ) / 4) *
          R_u ^ ((3 : ℝ) / 2)) * log2 := by
        rw [hden_pow]

private theorem L₂_nonneg_of_one_le {M q c₀ : ℕ} (hM : 1 ≤ M) :
    0 ≤ (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
      ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsub : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hM1)
  positivity

private theorem single_log_bound_le {H Ap v k : ℝ} (hH : 14 ≤ H) (hAp : 1 ≤ Ap)
    (hv : v ≤ Ap + 1) (hk : k ≤ H + Ap) :
    v + k ≤ 24 * H ^ 2 * Ap := by
  have hH2 : 196 ≤ H ^ 2 := by nlinarith only [hH]
  have hHH2 : H ≤ H ^ 2 := by nlinarith only [hH]
  have hHA : H ≤ H * Ap := le_mul_of_one_le_right (by linarith only [hH]) hAp
  have hH_le : H ≤ H ^ 2 * Ap :=
    hHA.trans (mul_le_mul_of_nonneg_right hHH2 (by linarith only [hAp]))
  have hH2A : 196 * Ap ≤ H ^ 2 * Ap := mul_le_mul_of_nonneg_right hH2 (by linarith only [hAp])
  linarith only [hv, hk, hH_le, hH2A, hAp]

private theorem sign_inv_unit_props {γ : ℚ} (hγ : γ ≠ 0) (hvγ : padicValRat 2 γ = 0)
    (hγi : PadicHankelVal.IsPadicInt 2 γ) (hγc : PadicHankelVal.PadicCongr 2 2 γ 1)
    (P : Prop) [Decidable P] :
    (if P then γ else γ⁻¹) ≠ 0 ∧ padicValRat 2 (if P then γ else γ⁻¹) = 0 ∧
      PadicHankelVal.IsPadicInt 2 (if P then γ else γ⁻¹) ∧
      PadicHankelVal.PadicCongr 2 2 (if P then γ else γ⁻¹) 1 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (if P then γ else γ⁻¹) = γ ^ ε := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  split_ifs
  · exact ⟨hγ, hvγ, hγi, hγc, 1, Or.inl rfl, (zpow_one γ).symm⟩
  · exact ⟨inv_ne_zero hγ, by rw [padicValRat.inv, hvγ, neg_zero],
      by simpa only [zpow_neg_one] using
        PadicHankelVal.isPadicInt_zpow_of_padicCongr_one Nat.prime_two (by norm_num) hγi hγc (-1),
      by simpa only [zpow_neg_one] using
        PadicHankelVal.padicCongr_zpow_one Nat.prime_two (by norm_num) hγi hγc (-1),
      -1, Or.inr rfl, (zpow_neg_one γ).symm⟩

/-! ### 3. Odd-Prime ($p \ge 3$) Sublattice Trapezoid Closure -/

private theorem padicValRat_le_odd_wlog {p g b₁ b₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    {A₁ A₂ : ℝ} (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂)
    (hndvd₁ : ¬ p ∣ (b₁ / Nat.gcd b₁ b₂)) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * (normLogRatio p b₁ b₂ A₁ A₂) ^ 2 *
        (Real.log A₁ / Real.log p) * (Real.log A₂ / Real.log p) := by
  set logp : ℝ := Real.log (p : ℝ)
  have hlogp : 0 < logp := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hlog2_le : Real.log 2 ≤ logp :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hp.two_le)
  set a₁ : ℝ := Real.log A₁
  set a₂ : ℝ := Real.log A₂
  set u₁ : ℝ := a₁ / logp
  set u₂ : ℝ := a₂ / logp
  have hu₁ : 1 ≤ u₁ := (one_le_div hlogp).mpr ((le_max_right _ _).trans hA₁)
  have hu₂ : 1 ≤ u₂ := (one_le_div hlogp).mpr ((le_max_right _ _).trans hA₂)
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁
  have hu₂_pos : 0 < u₂ := zero_lt_one.trans_le hu₂
  have ha₁_eq : a₁ = u₁ * logp := (div_mul_cancel₀ a₁ hlogp.ne').symm
  have ha₂_eq : a₂ = u₂ * logp := (div_mul_cancel₀ a₂ hlogp.ne').symm
  have ha₁_pos : 0 < a₁ := Real.log_pos hA₁_gt
  have ha₂_pos : 0 < a₂ := Real.log_pos hA₂_gt
  set H : ℝ := normLogRatio p b₁ b₂ A₁ A₂
  have hH10 : 10 ≤ H := ten_le_normLogRatio hp b₁ b₂ A₁ A₂
  set L := PadicLogReduce.ordKernel p α₁ α₂
  obtain ⟨d, hd_card⟩ : ∃ d : ℕ, Nat.card ((ℤ × ℤ) ⧸ L) = d := ⟨_, rfl⟩
  obtain ⟨_, hd_pos, hd_dvd_eff, hd_le_eff⟩ :=
    PadicLogReduce.ordKernel_quotient_cyclic hp hg hindep.1 hindep.2.1 hv₁ hv₂
      (fun _ ↦ hord) (fun h2 ↦ absurd h2 (by omega))
  rw [hd_card] at hd_pos hd_dvd_eff hd_le_eff
  have hd_le_g : d ≤ g := hd_le_eff.trans (PadicLogReduce.effOrder_bounds hp hg).2.1
  set A : ℝ := (d : ℝ) * u₁ * u₂
  have hRHS_ge : 24 * H ^ 2 * A ≤
      24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * H ^ 2 * u₁ * u₂ := by
    have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hd_r : (d : ℝ) ≤ (g : ℝ) := by exact_mod_cast hd_le_g
    have hd_pg : (d : ℝ) ≤ (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
      nlinarith
    have hfac : 0 ≤ 24 * H ^ 2 * u₁ * u₂ := by positivity
    have hm := mul_le_mul_of_nonneg_right hd_pg hfac
    dsimp only [A]
    linarith [show (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * (24 * H ^ 2 * u₁ * u₂) =
        24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * H ^ 2 * u₁ * u₂ by ring,
      show (d : ℝ) * (24 * H ^ 2 * u₁ * u₂) = 24 * H ^ 2 * ((d : ℝ) * u₁ * u₂) by ring]
  refine le_trans ?_ hRHS_ge
  have hA_pos : 0 < A := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    positivity
  by_cases hval0 : padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤ 0
  · exact (Int.cast_nonpos.mpr hval0).trans (by positivity)
  have hval1 : 1 ≤ padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) := by omega
  set d₁ : ℕ := b₁ / Nat.gcd b₁ b₂
  set d₂ : ℕ := b₂ / Nat.gcd b₁ b₂
  set k_gcd : ℕ := padicValNat p (Nat.gcd b₁ b₂)
  obtain ⟨hd₁_pos, hd₂_pos, hcop_d⟩ := PadicLogReduce.coprime_exp_bounds hb₁ hb₂
  change 1 ≤ d₁ at hd₁_pos
  change 1 ≤ d₂ at hd₂_pos
  change Nat.Coprime d₁ d₂ at hcop_d
  set t_ord : ℕ := addOrderOf (QuotientAddGroup.mk ((d₁ : ℤ), -(d₂ : ℤ)) : (ℤ × ℤ) ⧸ L)
  obtain ⟨ht_pos, ht_dvd, ht_char⟩ :=
    PadicSublatDet.ordKernel_addOrderOf_dvd hp hp3 hg hindep.1 hindep.2.1 hv₁ hv₂ hord d₁ d₂
  change 1 ≤ t_ord at ht_pos
  rw [hd_card] at ht_dvd
  change t_ord ∣ d at ht_dvd
  change ∀ m : ℤ, m • ((d₁ : ℤ), -(d₂ : ℤ)) ∈ L → (t_ord : ℤ) ∣ m at ht_char
  have hlte :=
    PadicSublatDet.padicValRat_lte_odd_ordKernel hp hp3 hg hb₁ hb₂ hv₁ hv₂ hindep hord hval1
  set v₀ : ℤ := padicValRat p (α₁ ^ (t_ord * d₁) - α₂ ^ (t_ord * d₂))
  change padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) = v₀ + (k_gcd : ℤ) at hlte
  rw [hlte, Int.cast_add, Int.cast_natCast]
  have hk_le : (k_gcd : ℝ) ≤ H + min u₁ u₂ :=
    padicValNat_gcd_le hp hb₁ hb₂ hA₁_gt hA₂_gt hu₁ hu₂
  set M : ℕ := PadicParamBnd.oddPrimeStepM H
  set q : ℕ := PadicParamBnd.oddPrimeSlopeQ A
  set c₀ : ℕ := (q * M) / 2
  set ch_u : ℝ := PadicSublatDet.sublatCosetShift d u₁ u₂
  set T₁_u : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch_u
  set L_req2 : ℕ := q * M ^ 2 + 2 * M * c₀
  set T₂_u : ℝ := (Real.sqrt (((d * L_req2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁ * u₂) + ch_u
  set T_u : ℝ := T₁_u + T₂_u
  by_cases hsmall : (t_ord : ℝ) * ((d₁ : ℝ) * u₁ + (d₂ : ℝ) * u₂) ≤ 2 * T_u
  · have htd₁_pos : 1 ≤ t_ord * d₁ := Nat.mul_pos ht_pos hd₁_pos
    have hdiff_ne : α₁ ^ ((t_ord * d₁ : ℕ) : ℤ) - α₂ ^ ((t_ord * d₂ : ℕ) : ℤ) ≠ 0 := by
      intro h0
      have hmul : α₁ ^ ((t_ord * d₁ : ℕ) : ℤ) * α₂ ^ (-((t_ord * d₂ : ℕ) : ℤ)) = 1 := by
        rw [zpow_neg, sub_eq_zero.mp h0,
          mul_inv_cancel₀ (zpow_ne_zero _ hindep.2.1)]
      have hk := (hindep.2.2 _ _ hmul).1
      omega
    have hliouv := PadicInterpDet.padicValRat_pow_sub_pow_le_liouville hp hindep.1 hindep.2.1
      ((t_ord * d₁ : ℕ) : ℤ) ((t_ord * d₂ : ℕ) : ℤ) hdiff_ne
    rw [zpow_natCast, zpow_natCast] at hliouv
    have habs1 : |(((t_ord * d₁ : ℕ) : ℤ) : ℝ)| = (t_ord : ℝ) * (d₁ : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    have habs2 : |(((t_ord * d₂ : ℕ) : ℤ) : ℝ)| = (t_ord : ℝ) * (d₂ : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    rw [habs1, habs2] at hliouv
    have hht₁ : Height.logHeight₁ α₁ ≤ u₁ * logp := ha₁_eq ▸ (le_max_left _ _).trans hA₁
    have hht₂ : Height.logHeight₁ α₂ ≤ u₂ * logp := ha₂_eq ▸ (le_max_left _ _).trans hA₂
    have hv₀_logp : (v₀ : ℝ) * logp ≤ (2 * T_u + 1) * logp := by
      have hm1 := mul_le_mul_of_nonneg_left hht₁ (by positivity : 0 ≤ (t_ord : ℝ) * (d₁ : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hht₂ (by positivity : 0 ≤ (t_ord : ℝ) * (d₂ : ℝ))
      have hsm := mul_le_mul_of_nonneg_right hsmall hlogp.le
      nlinarith
    have hv₀_le : (v₀ : ℝ) ≤ 2 * T_u + 1 := le_of_mul_le_mul_right hv₀_logp hlogp
    have hlt_main : 2 * T_u + 1 + H + min u₁ u₂ < 24 * H ^ 2 * A :=
      PadicParamBnd.oddPrime_liouville_lt hd_pos hH10 hu₁ hu₂ rfl
    linarith
  · push Not at hsmall
    by_contra hgt
    push Not at hgt
    have hstep_bds : 13 ≤ M ∧ 14 ≤ q ∧ 1 ≤ c₀ :=
      PadicParamBnd.oddPrime_step_bounds hd_pos hH10 hu₁ hu₂ rfl
    obtain ⟨hM13, hq14, hc₀1⟩ := hstep_bds
    set N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    set c_ord : ℝ := (24 * H ^ 2 * A - H - min u₁ u₂) / (N : ℝ)
    have hc_bds : 1 / 3 ≤ c_ord ∧ c_ord ≤ 1 :=
      PadicParamBnd.oddPrime_c_bounds hd_pos hH10 hu₁ hu₂ rfl
    obtain ⟨hc_lo, hc_hi⟩ := hc_bds
    have hN_card : N = q * M ^ 2 + (2 * M + 1) * (c₀ + 1) :=
      LaurentZero.card_liftedTriSet M q c₀
    have hN3 : 3 ≤ N := by
      have : 14 * 1 ≤ q * M ^ 2 := Nat.mul_le_mul hq14 (Nat.one_le_pow 2 M (by omega))
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcN_eq : c_ord * (N : ℝ) = 24 * H ^ 2 * A - H - min u₁ u₂ :=
      div_mul_cancel₀ _ hN_pos.ne'
    have hcN_lt : c_ord * (N : ℝ) < (v₀ : ℝ) := by linarith only [hcN_eq, hgt, hk_le]
    have hcN_pos : 0 < c_ord * (N : ℝ) := mul_pos (by linarith only [hc_lo]) hN_pos
    have hv₀_nn : 0 ≤ v₀ := by
      have : (0 : ℝ) < (v₀ : ℝ) := hcN_pos.trans hcN_lt
      exact_mod_cast this.le
    set n : ℕ := v₀.toNat
    have hn_eq_v₀ : (n : ℤ) = v₀ := Int.toNat_of_nonneg hv₀_nn
    have hn_real : (n : ℝ) = (v₀ : ℝ) := by exact_mod_cast hn_eq_v₀
    let idx := (LaurentZero.liftedTriSet M q c₀).equivFin.symm
    obtain ⟨pts, hpts_inj, hpts_u, hdet⟩ :=
      PadicSublatDet.exists_rat_nonzero_interp_det_sublattice (c₀ := c₀)
        (by omega : 1 ≤ M) (by omega : 3 ≤ q) hd_pos ht_pos L hd_card
        hindep.1 hindep.2.1 hindep.2.2 hu₁_pos hu₂_pos
        (by exact_mod_cast hd₁_pos : (0 : ℤ) < (d₁ : ℤ))
        (by exact_mod_cast hd₂_pos : (0 : ℤ) < (d₂ : ℤ))
        (by simpa [Int.gcd_natCast_natCast] using hcop_d.gcd_eq_one)
        ht_char (by simpa only [Int.cast_natCast] using hsmall) idx
    change ∀ j : Fin N, pts j ∈ LaurentZero.latticeDiamond u₁ u₂ T_u ∧ pts j ∈ L at hpts_u
    set M_mat : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * (d₂ : ℤ) + (pts j).2 * (d₁ : ℤ) : ℤ) : ℚ) *
        (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))
    change M_mat.det ≠ 0 at hdet
    have hcop_pd : Nat.Coprime p (d * d₁) :=
      ((PadicLogReduce.effOrder_odd_prime hp hg hp3).1.coprime_dvd_right hd_dvd_eff).mul_right
        (hp.coprime_iff_not_dvd.mpr hndvd₁)
    have h0d_mem : ((0 : ℤ), (d : ℤ)) ∈ L := by
      have hd_mem : d • ((0 : ℤ), (1 : ℤ)) ∈ L := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hd_card]
        exact card_nsmul_eq_zero'
      simpa using hd_mem
    obtain ⟨hz_int, hz_1⟩ :=
      PadicSublatDet.ordKernel_zpow_padicCongr_one hp hindep.1 hindep.2.1 hv₁ hv₂ h0d_mem
    rw [zpow_zero, one_mul, zpow_natCast] at hz_int hz_1
    have hp2 : p ≠ 2 := by omega
    have hn_ge : c_ord * (((if p = 2 then 2 else 1) * N : ℕ) : ℝ) ≤ (n : ℝ) := by
      simp only [hp2, ↓reduceIte, one_mul]
      linarith only [hcN_lt, hn_real]
    have hge := PadicSublatDet.padicValRat_interp_det_ge_two_bucket hp hN3
      (Nat.mul_pos hd_pos hd₁_pos) hcop_pd
      (fun i : Fin N ↦ (idx i).1.1)
      (fun i : Fin N ↦ ((idx i).1.2 : ℤ) - (M : ℤ))
      (fun j : Fin N ↦ (pts j).1 * (d₂ : ℤ) + (pts j).2 * (d₁ : ℤ))
      (α₂ ^ d) (fun j : Fin N ↦ α₁ ^ (pts j).1 * α₂ ^ (pts j).2)
      hz_int hz_1
      (fun j ↦ PadicSublatDet.ordKernel_zpow_padicCongr_one hp hindep.1 hindep.2.1
        hv₁ hv₂ (hpts_u j).2)
      (fun j ↦ PadicSublatDet.padicCongr_sublat_zpow hp ht_dvd hindep.1 hindep.2.1
        hv₁ hv₂ hn_eq_v₀.le (pts j).1 (pts j).2)
      hc_lo hc_hi hn_ge hdet
    set sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)
    have hsum_k_eq : ∑ i : Fin N, ((idx i).1.1 : ℝ) = sum_k :=
      (Equiv.sum_comp idx (fun u : ↥(LaurentZero.liftedTriSet M q c₀) ↦ (u.1.1 : ℝ))).trans
        (Finset.sum_coe_sort (LaurentZero.liftedTriSet M q c₀) (fun u : ℕ × ℕ ↦ (u.1 : ℝ)))
    set v_det : ℝ := (padicValRat p M_mat.det : ℝ)
    have hge' : ((1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k ≤ v_det := by
      simpa only [hp2, ↓reduceIte, Nat.cast_one, one_mul, hsum_k_eq] using hge
    have hch_nn : 0 ≤ ch_u := PadicSublatDet.sublatCosetShift_nonneg d (Or.inl hu₁_pos.le)
    have hTu_pos : 0 < T_u := by
      have : 0 < Real.sqrt (u₁ * u₂) := Real.sqrt_pos.mpr (mul_pos hu₁_pos hu₂_pos)
      dsimp only [T_u, T₁_u, T₂_u]
      positivity
    set T_a : ℝ := T_u * logp
    set B_cheb : ℝ := T_u * Real.exp (H * logp - 2 / 5)
    have hB_pos : 0 < B_cheb := mul_pos hTu_pos (Real.exp_pos _)
    obtain ⟨_, _, hexp_ge⟩ := mul_logp_le_exp_sub b₂ hp hb₁ hA₁_gt hA₂_gt
    have hpts_a : ∀ j : Fin N, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T_a := fun j ↦ by
      rw [LaurentZero.mem_latticeDiamond ha₁_pos ha₂_pos]
      have hm := (LaurentZero.mem_latticeDiamond hu₁_pos hu₂_pos).mp (hpts_u j).1
      have hmul := mul_le_mul_of_nonneg_right hm hlogp.le
      rw [ha₁_eq, ha₂_eq]
      dsimp only [T_a]
      linarith
    have hx_le : ∀ j : Fin N,
        |(((pts j).1 * (d₂ : ℤ) + (pts j).2 * (d₁ : ℤ) : ℤ) : ℝ)| ≤ B_cheb := fun j ↦ by
      have hm := (LaurentZero.mem_latticeDiamond hu₁_pos hu₂_pos).mp (hpts_u j).1
      have hd₁_le : (d₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast Nat.div_le_self b₁ _
      have hd₂_le : (d₂ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast Nat.div_le_self b₂ _
      have hlin : (d₂ : ℝ) / u₁ + (d₁ : ℝ) / u₂ ≤ Real.exp (H * logp - 2 / 5) := by
        have h1 : (d₂ : ℝ) / u₁ + (d₁ : ℝ) / u₂ ≤ (b₂ : ℝ) / u₁ + (b₁ : ℝ) / u₂ :=
          add_le_add (div_le_div_of_nonneg_right hd₂_le hu₁_pos.le)
            (div_le_div_of_nonneg_right hd₁_le hu₂_pos.le)
        have h2 : (b₂ : ℝ) / u₁ + (b₁ : ℝ) / u₂ =
            ((b₁ : ℝ) / a₂ + (b₂ : ℝ) / a₁) * logp := by
          rw [ha₁_eq, ha₂_eq]
          field_simp [hu₁_pos.ne', hu₂_pos.ne', hlogp.ne']
          ring
        linarith
      push_cast
      exact diamond_linComb_le hu₁_pos hu₂_pos (Nat.cast_nonneg d₁) (Nat.cast_nonneg d₂) hlin hm
    set sum_dl : ℕ := ∑ l ∈ Finset.range (2 * M + 1), LaurentZero.liftedTriDeg M q c₀ l
    set R_u : ℝ := T_u + (u₁ + u₂) / 2 + ch_u
    set L₂ : ℝ := (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
      ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3
    set sr2_u : ℝ := 9 / 25 * (N : ℝ) * R_u ^ 2 + 1432 / 9375 * R_u ^ 4 / A
    set R_a : ℝ := T_a + (a₁ + a₂) / 2 + PadicSublatDet.sublatCosetShift d a₁ a₂
    set sr2_a : ℝ := 9 / 25 * (N : ℝ) * R_a ^ 2 + 1432 / 9375 * R_a ^ 4 / ((d : ℝ) * a₁ * a₂)
    have hle_det : v_det * logp ≤
        (sum_k * Real.log (B_cheb / 2) - sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) +
          (N : ℝ) * Real.log (2 * (N : ℝ))) + 2 * Real.sqrt (2 * L₂ * sr2_a) :=
      PadicSublatDet.padicValRat_interp_det_le_l2_sublattice hp
        (by omega) (by omega) hc₀1 hd_pos L hd_card idx ha₁_pos ha₂_pos (mul_pos hTu_pos hlogp).le
        hB_pos hindep.1 hindep.2.1 ((le_max_left _ _).trans hA₁) ((le_max_left _ _).trans hA₂)
        hpts_inj hpts_a (fun j ↦ (hpts_u j).2) hx_le hdet
    have hlog_B : Real.log (B_cheb / 2) = (Real.log (T_u / 2) - 2 / 5) + H * logp := by
      rw [show B_cheb / 2 = (T_u / 2) * Real.exp (H * logp - 2 / 5) by
        dsimp only [B_cheb]
        ring, Real.log_mul (half_pos hTu_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hL₂_nn : 0 ≤ L₂ := L₂_nonneg_of_one_le (by omega)
    have hsqrt_scale : 2 * Real.sqrt (2 * L₂ * sr2_a) = 2 * Real.sqrt (2 * L₂ * sr2_u) * logp := by
      have hsc := odd_sr2_sqrt_scale (N := N) hd_pos hu₁_pos hu₂_pos hTu_pos.le hlogp hL₂_nn
      simpa only [← ha₁_eq, ← ha₂_eq] using hsc
    have hBD_le : sum_k * (Real.log (T_u / 2) - 2 / 5) -
        sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) + (N : ℝ) * Real.log (2 * (N : ℝ)) ≤ 0 :=
      PadicParamBnd.oddPrime_BD_nonpos hd_pos hH10 hu₁ hu₂ rfl
    have hmain_lt : sum_k * H + 2 * Real.sqrt (2 * L₂ * sr2_u) <
        ((1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k :=
      PadicParamBnd.oddPrime_main_lt_keff hd_pos hH10 hu₁ hu₂ rfl
    rw [hlog_B, hsqrt_scale] at hle_det
    have hdet_mul : v_det * logp ≤ (sum_k * H + 2 * Real.sqrt (2 * L₂ * sr2_u)) * logp := by
      linarith only [hle_det, hBD_le]
    have hdet_ub := le_of_mul_le_mul_right hdet_mul hlogp
    linarith only [hdet_ub, hmain_lt, hge']

private theorem padicValRat_le_odd {p g b₁ b₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    {A₁ A₂ : ℝ} (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * (normLogRatio p b₁ b₂ A₁ A₂) ^ 2 *
        (Real.log A₁ / Real.log p) * (Real.log A₂ / Real.log p) := by
  by_cases hndvd₁ : ¬ p ∣ (b₁ / Nat.gcd b₁ b₂)
  · exact padicValRat_le_odd_wlog hp hp3 hg hb₁ hb₂ hv₁ hv₂ hindep hord
      hA₁_gt hA₂_gt hA₁ hA₂ hndvd₁
  · push Not at hndvd₁
    obtain ⟨_, _, hcop⟩ := PadicLogReduce.coprime_exp_bounds hb₁ hb₂
    have hndvd₂ : ¬ p ∣ (b₂ / Nat.gcd b₂ b₁) := fun hdvd₂ ↦ by
      rw [Nat.gcd_comm b₂ b₁] at hdvd₂
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hndvd₁ hdvd₂)
    have hindep_symm :
        α₂ ≠ 0 ∧ α₁ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₂ ^ k₁ * α₁ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 :=
      ⟨hindep.2.1, hindep.1, fun k₁ k₂ hm ↦
        (hindep.2.2 k₂ k₁ (by rwa [mul_comm] at hm)).symm⟩
    have hsymm := padicValRat_le_odd_wlog hp hp3 hg hb₂ hb₁ hv₂ hv₁ hindep_symm hord.symm
      hA₂_gt hA₁_gt hA₂ hA₁ hndvd₂
    have hval_eq : padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) = padicValRat p (α₂ ^ b₂ - α₁ ^ b₁) := by
      rw [show α₁ ^ b₁ - α₂ ^ b₂ = -(α₂ ^ b₂ - α₁ ^ b₁) by ring, padicValRat.neg]
    rw [hval_eq, normLogRatio_symm p b₁ b₂ A₁ A₂]
    linarith [hsymm, show 24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) *
        (normLogRatio p b₂ b₁ A₂ A₁) ^ 2 * (Real.log A₂ / Real.log p) *
        (Real.log A₁ / Real.log p) =
      24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) *
        (normLogRatio p b₂ b₁ A₂ A₁) ^ 2 * (Real.log A₁ / Real.log p) *
        (Real.log A₂ / Real.log p) by ring]

/-! ### 4. Even-Prime ($p = 2$) Reduced Lifted-Triangle Closure -/

private theorem padicValRat_le_even_coprime_wlog {δ₁ δ₂ : ℚ} {e₁ e₂ k_gcd : ℕ}
    {H b' u₁' u₂' : ℝ} (hH14 : 14 ≤ H) (hu₁' : 1 ≤ u₁') (hu₂' : 1 ≤ u₂')
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (hcop_e : Nat.Coprime e₁ e₂) (hndvd₁ : ¬ 2 ∣ e₁)
    (hexp_ge : b' * Real.log 2 ≤ Real.exp (H * Real.log 2 - 2 / 5))
    (hb'_e : (e₁ : ℝ) / (u₂' * Real.log 2) + (e₂ : ℝ) / (u₁' * Real.log 2) ≤ 2 * b')
    (hk_le : (k_gcd : ℝ) ≤ H + min u₁' u₂')
    (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hvδ₁ : padicValRat 2 δ₁ = 0) (hvδ₂ : padicValRat 2 δ₂ = 0)
    (hδ_ind : ∀ k₁ k₂ : ℤ, δ₁ ^ k₁ * δ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hht₁ : Height.logHeight₁ δ₁ ≤ u₁' * Real.log 2)
    (hht₂ : Height.logHeight₁ δ₂ ≤ u₂' * Real.log 2)
    (hδ₁_int : PadicHankelVal.IsPadicInt 2 δ₁) (hδ₁_1 : PadicHankelVal.PadicCongr 2 2 δ₁ 1)
    (hδ₂_int : PadicHankelVal.IsPadicInt 2 δ₂) (hδ₂_1 : PadicHankelVal.PadicCongr 2 2 δ₂ 1) :
    (padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) : ℝ) + (k_gcd : ℝ) ≤ 24 * H ^ 2 * (u₁' * u₂') := by
  set log2 : ℝ := Real.log 2
  have hlog2 : 0 < log2 := Real.log_pos one_lt_two
  have hu₁'_pos : 0 < u₁' := zero_lt_one.trans_le hu₁'
  have hu₂'_pos : 0 < u₂' := zero_lt_one.trans_le hu₂'
  set Ap : ℝ := u₁' * u₂'
  have hAp_pos : 0 < Ap := mul_pos hu₁'_pos hu₂'_pos
  set M : ℕ := PadicParamBnd.evenPrimeStepM H
  set q : ℕ := PadicParamBnd.evenPrimeSlopeQ Ap
  set N : ℕ := (LaurentZero.liftedTriSet M q 0).card
  set τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
  set T_u : ℝ := τ * Real.sqrt Ap
  set T₁_u : ℝ := (Real.sqrt ((M : ℝ) + 1) + 1 / 2) * Real.sqrt (u₁' * u₂')
  set T₂_u : ℝ := (Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1 / 2) * Real.sqrt (u₁' * u₂')
  have hT_sum : T₁_u + T₂_u = T_u := by
    dsimp only [T₁_u, T₂_u, T_u, τ, Ap]
    ring
  by_cases hsmall : (e₁ : ℝ) * u₁' + (e₂ : ℝ) * u₂' ≤ 2 * T_u
  · have hdiff_ne : δ₁ ^ (e₁ : ℤ) - δ₂ ^ (e₂ : ℤ) ≠ 0 := fun h0 ↦ by
      have hm : δ₁ ^ (e₁ : ℤ) * δ₂ ^ (-(e₂ : ℤ)) = 1 := by
        rw [zpow_neg, sub_eq_zero.mp h0, mul_inv_cancel₀ (zpow_ne_zero _ hδ₂)]
      have hk := (hδ_ind _ _ hm).1
      omega
    have hliouv := PadicInterpDet.padicValRat_pow_sub_pow_le_liouville Nat.prime_two
      hδ₁ hδ₂ (e₁ : ℤ) (e₂ : ℤ) hdiff_ne
    rw [zpow_natCast, zpow_natCast, Int.cast_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg e₁), abs_of_nonneg (Nat.cast_nonneg e₂)] at hliouv
    have hlog2_nat : Real.log ((2 : ℕ) : ℝ) = log2 := by simp [log2]
    rw [hlog2_nat] at hliouv
    have hv_mul : (padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) : ℝ) * log2 ≤ (2 * T_u + 1) * log2 := by
      have hm1 := mul_le_mul_of_nonneg_left hht₁ (Nat.cast_nonneg e₁)
      have hm2 := mul_le_mul_of_nonneg_left hht₂ (Nat.cast_nonneg e₂)
      have hsm := mul_le_mul_of_nonneg_right hsmall hlog2.le
      nlinarith
    have hv_le : (padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) : ℝ) ≤ 2 * T_u + 1 :=
      le_of_mul_le_mul_right hv_mul hlog2
    have hlt_main : 2 * T_u + 2 + H + min u₁' u₂' < 24 * H ^ 2 * Ap :=
      PadicParamBnd.evenPrime_liouville_lt hH14 hu₁' hu₂' rfl
    linarith
  · push Not at hsmall
    by_contra hgt
    push Not at hgt
    have hstep_bds : 8 ≤ M ∧ 28 ≤ q ∧ 2 * (N : ℝ) ≤ 24 * H ^ 2 * Ap - H - min u₁' u₂' - 1 :=
      PadicParamBnd.evenPrime_step_and_n_bounds hH14 hu₁' hu₂' rfl
    obtain ⟨hM8, hq28, h2N_le⟩ := hstep_bds
    have hv_gt_2N : (2 * (N : ℝ)) < (padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) : ℝ) := by linarith
    have hv_ge_2N : ((2 * N : ℕ) : ℤ) ≤ padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) := by
      have : (((2 * N : ℕ) : ℤ) : ℝ) < (padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) : ℝ) := by
        simpa using hv_gt_2N
      exact le_of_lt (Int.cast_lt.mp this)
    have hcard₁ : 2 * M + 1 ≤ (LaurentZero.latticeDiamond u₁' u₂' T₁_u).card :=
      LaurentZero.card_latticeDiamond_ge hu₁'_pos hu₂'_pos le_rfl
    have hcard₂ : 2 * (q * M ^ 2) + 1 ≤ (LaurentZero.latticeDiamond u₁' u₂' T₂_u).card :=
      LaurentZero.card_latticeDiamond_ge hu₁'_pos hu₂'_pos
        (by simpa only [Nat.cast_mul, Nat.cast_pow] using le_rfl)
    have h2T_cast : 2 * (T₁_u + T₂_u) < ((e₁ : ℤ) : ℝ) * u₁' + ((e₂ : ℤ) : ℝ) * u₂' := by
      rw [hT_sum]
      simpa only [Int.cast_natCast] using hsmall
    let idx := (LaurentZero.liftedTriSet M q 0).equivFin.symm
    obtain ⟨pts, hpts_inj, hpts_u, hdet⟩ := PadicInterpDet.exists_rat_nonzero_interp_det
      hδ₁ hδ₂ hδ_ind (by omega : 1 ≤ M) (by omega : 3 ≤ q) hu₁'_pos hu₂'_pos
      (by exact_mod_cast he₁ : (0 : ℤ) < (e₁ : ℤ))
      (by exact_mod_cast he₂ : (0 : ℤ) < (e₂ : ℤ))
      (by simpa [Int.gcd_natCast_natCast] using hcop_e.gcd_eq_one)
      hcard₁ hcard₂ h2T_cast idx
    rw [hT_sum] at hpts_u
    set M_mat : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * (e₂ : ℤ) + (pts j).2 * (e₁ : ℤ) : ℤ) : ℚ) *
        (δ₁ ^ (pts j).1 * δ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))
    change M_mat.det ≠ 0 at hdet
    have hu_props : ∀ j : Fin N,
        PadicHankelVal.IsPadicInt 2 (δ₁ ^ (pts j).1 * δ₂ ^ (pts j).2) ∧
          PadicHankelVal.PadicCongr 2 2 (δ₁ ^ (pts j).1 * δ₂ ^ (pts j).2) 1 := fun j ↦ by
      have h1_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one Nat.prime_two
        (by norm_num) hδ₁_int hδ₁_1 (pts j).1
      have h2_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one Nat.prime_two
        (by norm_num) hδ₂_int hδ₂_1 (pts j).2
      have h1_c := PadicHankelVal.padicCongr_zpow_one Nat.prime_two
        (by norm_num) hδ₁_int hδ₁_1 (pts j).1
      have h2_c := PadicHankelVal.padicCongr_zpow_one Nat.prime_two
        (by norm_num) hδ₂_int hδ₂_1 (pts j).2
      exact ⟨h1_int.mul Nat.prime_two h2_int,
        by simpa only [one_mul] using h1_c.mul Nat.prime_two h1_int h2_int h2_c⟩
    have hpow_congr : ∀ j : Fin N,
        PadicHankelVal.PadicCongr 2 (2 * N)
          ((δ₁ ^ (pts j).1 * δ₂ ^ (pts j).2) ^ e₁)
          (δ₂ ^ ((pts j).1 * (e₂ : ℤ) + (pts j).2 * (e₁ : ℤ))) := fun j ↦ by
      have hc := PadicSublatDet.padicCongr_sublat_zpow (d := 1) (t_ord := 1) (n := 2 * N)
        Nat.prime_two (dvd_refl 1) hδ₁ hδ₂ hvδ₁ hvδ₂
        (by simpa only [one_mul] using hv_ge_2N) (pts j).1 (pts j).2
      simpa only [one_mul, pow_one] using hc
    have hge_int := (PadicHankelVal.padicValRat_interp_det_ge Nat.prime_two he₁
      (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd₁)
      (fun i : Fin N ↦ (idx i).1.1)
      (fun i : Fin N ↦ ((idx i).1.2 : ℤ) - (M : ℤ))
      (fun j : Fin N ↦ (pts j).1 * (e₂ : ℤ) + (pts j).2 * (e₁ : ℤ))
      δ₂ (fun j : Fin N ↦ δ₁ ^ (pts j).1 * δ₂ ^ (pts j).2)
      hδ₂_int hδ₂_1 hu_props hpow_congr le_rfl).2 hdet
    set v_det : ℝ := (padicValRat 2 M_mat.det : ℝ)
    change ((if 2 = 2 then 2 else 1 : ℕ) : ℤ) *
      (((N * (N - 1) / 2 : ℕ) : ℤ) - ∑ i : Fin N, ((idx i).1.1 : ℤ)) ≤
      padicValRat 2 M_mat.det at hge_int
    simp only [↓reduceIte, Nat.cast_ofNat] at hge_int
    have hN_card : N = q * M ^ 2 + (2 * M + 1) := by
      simpa using LaurentZero.card_liftedTriSet M q 0
    have hN_pos : 1 ≤ N := by omega
    have hN_even : 2 * (N * (N - 1) / 2) = N * (N - 1) := two_mul_div_two_choose N
    set sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q 0, (u.1 : ℝ)
    have hsum_k_eq : ∑ i : Fin N, ((idx i).1.1 : ℝ) = sum_k :=
      (Equiv.sum_comp idx (fun u : ↥(LaurentZero.liftedTriSet M q 0) ↦ (u.1.1 : ℝ))).trans
        (Finset.sum_coe_sort (LaurentZero.liftedTriSet M q 0) (fun u : ℕ × ℕ ↦ (u.1 : ℝ)))
    have hge_real : (N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k ≤ v_det := by
      have hcast :
          (2 : ℝ) * (((N * (N - 1) / 2 : ℕ) : ℝ) - ∑ i : Fin N, ((idx i).1.1 : ℝ)) ≤ v_det := by
        simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast,
          Int.cast_sum] using (Int.cast_le (R := ℝ)).mpr hge_int
      have h2N_r : (2 : ℝ) * ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        have h1 : (((2 * (N * (N - 1) / 2) : ℕ) : ℝ)) = (((N * (N - 1) : ℕ) : ℝ)) := by
          rw [hN_even]
        rw [Nat.cast_mul, Nat.cast_ofNat] at h1
        rw [h1, Nat.cast_mul, Nat.cast_sub hN_pos, Nat.cast_one]
      rw [mul_sub, h2N_r, hsum_k_eq] at hcast
      exact hcast
    set a₁' : ℝ := u₁' * log2
    set a₂' : ℝ := u₂' * log2
    have ha₁'_pos : 0 < a₁' := mul_pos hu₁'_pos hlog2
    have ha₂'_pos : 0 < a₂' := mul_pos hu₂'_pos hlog2
    have hTu_pos : 0 < T_u := by
      dsimp only [T_u, τ]
      positivity
    set T_a : ℝ := T_u * log2
    set B_cheb : ℝ := 2 * T_u * Real.exp (H * log2 - 2 / 5)
    have hB_pos : 0 < B_cheb := by positivity
    have hpts_a : ∀ j : Fin N, pts j ∈ LaurentZero.latticeDiamond a₁' a₂' T_a := fun j ↦ by
      rw [LaurentZero.mem_latticeDiamond ha₁'_pos ha₂'_pos]
      have hm := (LaurentZero.mem_latticeDiamond hu₁'_pos hu₂'_pos).mp (hpts_u j)
      have hmul := mul_le_mul_of_nonneg_right hm hlog2.le
      dsimp only [a₁', a₂', T_a]
      linarith
    have hx_le : ∀ j : Fin N,
        |(((pts j).1 * (e₂ : ℤ) + (pts j).2 * (e₁ : ℤ) : ℤ) : ℝ)| ≤ B_cheb := fun j ↦ by
      have hm := (LaurentZero.mem_latticeDiamond hu₁'_pos hu₂'_pos).mp (hpts_u j)
      have hlin : (e₂ : ℝ) / u₁' + (e₁ : ℝ) / u₂' ≤ 2 * Real.exp (H * log2 - 2 / 5) := by
        have hid : (e₂ : ℝ) / u₁' + (e₁ : ℝ) / u₂' =
            ((e₁ : ℝ) / (u₂' * log2) + (e₂ : ℝ) / (u₁' * log2)) * log2 := by
          field_simp [hu₁'_pos.ne', hu₂'_pos.ne', hlog2.ne']
          ring
        have hm_b := mul_le_mul_of_nonneg_right hb'_e hlog2.le
        linarith
      push_cast
      have hbd := diamond_linComb_le hu₁'_pos hu₂'_pos (Nat.cast_nonneg e₁) (Nat.cast_nonneg e₂)
        hlin hm
      dsimp only [B_cheb]
      linarith
    set a_t₁ : ℝ := min a₁' (T_a + 1)
    set a_t₂ : ℝ := min a₂' (T_a + 1)
    set L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    set K4_a : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a_t₁ * a_t₂))) ^ ((1 : ℝ) / 4) *
      (T_a + (a_t₁ + a_t₂) / 2) ^ ((3 : ℝ) / 2)
    have hle_det : v_det * Real.log (2 : ℕ) ≤
        (sum_k * Real.log (B_cheb / 2) -
          (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
            (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
          (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) + 4 * K4_a :=
      PadicInterpDet.padicValRat_interp_det_le Nat.prime_two
        (by omega) (by omega) idx ha₁'_pos ha₂'_pos (mul_pos hTu_pos hlog2).le hB_pos
        hδ₁ hδ₂ hht₁ hht₂ hpts_inj hpts_a hx_le hdet
    have hlog2_nat : Real.log ((2 : ℕ) : ℝ) = log2 := by simp [log2]
    rw [hlog2_nat] at hle_det
    have hlog_B : Real.log (B_cheb / 2) = (Real.log T_u - 2 / 5) + H * log2 := by
      rw [show B_cheb / 2 = T_u * Real.exp (H * log2 - 2 / 5) by
        dsimp only [B_cheb]
        ring, Real.log_mul hTu_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hlt_T : u₁' < T_u ∧ u₂' < T_u := PadicParamBnd.evenPrime_lt_T hH14 hu₁' hu₂' rfl
    set K4_u : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * Ap)) ^ ((1 : ℝ) / 4) *
      (T_u + (u₁' + u₂') / 2) ^ ((3 : ℝ) / 2)
    have hK4_eq : K4_a = K4_u * log2 :=
      even_K4_scale hu₁'_pos hu₂'_pos hTu_pos.le hlog2 hlt_T.1 hlt_T.2
    have hBD_le : sum_k * (Real.log T_u - 2 / 5) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 ≤ 0 :=
      PadicParamBnd.evenPrime_BD_nonpos hH14 hu₁' hu₂' rfl
    have hmain_lt : sum_k * H + 4 * K4_u < (N : ℝ) * ((N : ℝ) - 1) - 2 * sum_k :=
      PadicParamBnd.evenPrime_main_lt_keff hH14 hu₁' hu₂' rfl
    rw [hlog_B, hK4_eq] at hle_det
    have hlog2_rw : (N : ℝ) * Real.log 2 = (N : ℝ) * log2 := rfl
    rw [hlog2_rw] at hle_det hBD_le
    have hdet_mul : v_det * log2 ≤ (sum_k * H + 4 * K4_u) * log2 := by
      linarith only [hle_det, hBD_le]
    have hdet_ub := le_of_mul_le_mul_right hdet_mul hlog2
    linarith only [hdet_ub, hmain_lt, hge_real]

private theorem padicValRat_le_even {g b₁ b₂ : ℕ} (hg : 1 ≤ g) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {α₁ α₂ : ℚ} (hv₁ : padicValRat 2 α₁ = 0) (hv₂ : padicValRat 2 α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1))
    {A₁ A₂ : ℝ} (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log 2) ≤ Real.log A₂) :
    (padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      24 * ((2 : ℕ) : ℝ) * (g : ℝ) / (((2 : ℕ) : ℝ) - 1) * (normLogRatio 2 b₁ b₂ A₁ A₂) ^ 2 *
        (Real.log A₁ / Real.log 2) * (Real.log A₂ / Real.log 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set log2 : ℝ := Real.log 2
  have hlog2 : 0 < log2 := Real.log_pos one_lt_two
  set a₁ : ℝ := Real.log A₁
  set a₂ : ℝ := Real.log A₂
  have ha₁_pos : 0 < a₁ := Real.log_pos hA₁_gt
  have ha₂_pos : 0 < a₂ := Real.log_pos hA₂_gt
  set u₁ : ℝ := a₁ / log2
  set u₂ : ℝ := a₂ / log2
  have hu₁ : 1 ≤ u₁ := (one_le_div hlog2).mpr ((le_max_right _ _).trans hA₁)
  have hu₂ : 1 ≤ u₂ := (one_le_div hlog2).mpr ((le_max_right _ _).trans hA₂)
  set H : ℝ := normLogRatio 2 b₁ b₂ A₁ A₂
  have hH14 : 14 ≤ H := (fourteen_lt_normLogRatio_two b₁ b₂ A₁ A₂).le
  set L := PadicLogReduce.ordKernel 2 α₁ α₂
  obtain ⟨d, hd_card⟩ : ∃ d : ℕ, Nat.card ((ℤ × ℤ) ⧸ L) = d := ⟨_, rfl⟩
  obtain ⟨_, hd_pos, _, hd_le_eff⟩ :=
    PadicLogReduce.ordKernel_quotient_cyclic Nat.prime_two hg hindep.1 hindep.2.1 hv₁ hv₂
      (fun h3 ↦ absurd h3 (by omega)) (fun _ ↦ hord)
  rw [hd_card] at hd_pos hd_le_eff
  have hd_le_g : d ≤ g := hd_le_eff.trans (PadicLogReduce.effOrder_bounds Nat.prime_two hg).2.1
  obtain ⟨r₁, s₁, r₂, s₂, hmem₁, hmem₂, hdet, hprod⟩ :=
    PadicLogReduce.exists_lattice_basis_l1_bound L hd_pos hd_card ha₁_pos ha₂_pos
  set a₁' : ℝ := a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)|
  set a₂' : ℝ := a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)|
  set u₁' : ℝ := a₁' / log2
  set u₂' : ℝ := a₂' / log2
  set Ap : ℝ := u₁' * u₂'
  have hA₁_nat : max (Height.logHeight₁ α₁) (Real.log (2 : ℕ)) ≤ a₁ := by simpa using hA₁
  have hA₂_nat : max (Height.logHeight₁ α₂) (Real.log (2 : ℕ)) ≤ a₂ := by simpa using hA₂
  obtain ⟨hht_γ₁, hht_γ₂, _⟩ := PadicLogReduce.reduced_bases_heights Nat.prime_two hd_pos
    hd_le_eff hA₁_nat hA₂_nat hdet hprod
  simp only [Nat.cast_ofNat] at hht_γ₁ hht_γ₂
  have hu₁' : 1 ≤ u₁' := (one_le_div hlog2).mpr ((le_max_right _ _).trans hht_γ₁)
  have hu₂' : 1 ≤ u₂' := (one_le_div hlog2).mpr ((le_max_right _ _).trans hht_γ₂)
  have hAp_ge1 : 1 ≤ Ap := one_le_mul_of_one_le_of_one_le hu₁' hu₂'
  have hRHS_ge : 24 * H ^ 2 * Ap ≤
      24 * ((2 : ℕ) : ℝ) * (g : ℝ) / (((2 : ℕ) : ℝ) - 1) * H ^ 2 * u₁ * u₂ := by
    have hAp_ub : Ap ≤ 2 * (g : ℝ) * u₁ * u₂ := by
      have ha₁'_eq : a₁' = u₁' * log2 := (div_mul_cancel₀ a₁' hlog2.ne').symm
      have ha₂'_eq : a₂' = u₂' * log2 := (div_mul_cancel₀ a₂' hlog2.ne').symm
      have ha₁_eq : a₁ = u₁ * log2 := (div_mul_cancel₀ a₁ hlog2.ne').symm
      have ha₂_eq : a₂ = u₂ * log2 := (div_mul_cancel₀ a₂ hlog2.ne').symm
      have hd_r : (d : ℝ) ≤ (g : ℝ) := by exact_mod_cast hd_le_g
      have hpr : Ap * log2 ^ 2 ≤ (2 * (g : ℝ) * u₁ * u₂) * log2 ^ 2 := by
        have h1 : a₁' * a₂' = Ap * log2 ^ 2 := by
          rw [ha₁'_eq, ha₂'_eq]
          dsimp only [Ap]
          ring
        have h2 : 2 * (d : ℝ) * a₁ * a₂ ≤ (2 * (g : ℝ) * u₁ * u₂) * log2 ^ 2 := by
          rw [ha₁_eq, ha₂_eq]
          have hfac_nn : 0 ≤ 2 * (u₁ * log2) * (u₂ * log2) := by positivity
          have hm_dg := mul_le_mul_of_nonneg_right hd_r hfac_nn
          linarith only [hm_dg, show (d : ℝ) * (2 * (u₁ * log2) * (u₂ * log2)) =
              2 * (d : ℝ) * (u₁ * log2) * (u₂ * log2) by ring,
            show (g : ℝ) * (2 * (u₁ * log2) * (u₂ * log2)) =
              (2 * (g : ℝ) * u₁ * u₂) * log2 ^ 2 by ring]
        linarith only [hprod, h1, h2]
      exact le_of_mul_le_mul_right hpr (sq_pos_of_pos hlog2)
    have hfac : 0 ≤ 24 * H ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hAp_ub hfac
    have h2eq : 24 * H ^ 2 * (2 * (g : ℝ) * u₁ * u₂) =
        24 * ((2 : ℕ) : ℝ) * (g : ℝ) / (((2 : ℕ) : ℝ) - 1) * H ^ 2 * u₁ * u₂ := by
      push_cast
      ring
    linarith only [hm, h2eq]
  refine le_trans ?_ hRHS_ge
  have hdet_card : r₁ * s₂ - r₂ * s₁ = (Nat.card ((ℤ × ℤ) ⧸ L) : ℤ) :=
    hdet.trans (congrArg Nat.cast hd_card.symm)
  rcases PadicLogReduce.padicValRat_le_reduced_g_one Nat.prime_two hg hb₁ hb₂ hv₁ hv₂ hindep
      (fun h3 ↦ absurd h3 (by omega)) (fun _ ↦ hord) hmem₁ hmem₂ hdet_card with hle1 | hred
  · simp only [↓reduceIte] at hle1
    have h1 : (padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hH1 : 1 ≤ H ^ 2 := one_le_pow₀ (by linarith only [hH14])
    have hHAp : 1 ≤ H ^ 2 * Ap := one_le_mul_of_one_le_of_one_le hH1 hAp_ge1
    linarith only [h1, hHAp]
  · set γ₁ : ℚ := α₁ ^ r₁ * α₂ ^ s₁
    set γ₂ : ℚ := α₁ ^ r₂ * α₂ ^ s₂
    set c₁ : ℕ := b₁ / Nat.gcd b₁ b₂
    set c₂ : ℕ := b₂ / Nat.gcd b₁ b₂
    set k_gcd : ℕ := padicValNat 2 (Nat.gcd b₁ b₂)
    set m₁ : ℤ := PadicLogReduce.redExpOne r₁ s₁ r₂ s₂ c₁ c₂
    set m₂ : ℤ := PadicLogReduce.redExpTwo r₁ s₁ r₂ s₂ c₁ c₂
    change padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) ≤
      padicValRat 2 (γ₁ ^ m₁ * γ₂ ^ m₂ - 1) + (k_gcd : ℤ) at hred
    have hred_r : (padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
        (padicValRat 2 (γ₁ ^ m₁ * γ₂ ^ m₂ - 1) : ℝ) + (k_gcd : ℝ) := by exact_mod_cast hred
    refine hred_r.trans ?_
    have hmin_le : min u₁ u₂ ≤ min u₁' u₂' := by
      have hvec : ∀ r s : ℤ, (r, s) ≠ (0, 0) →
          min u₁ u₂ ≤ (a₁ * |(r : ℝ)| + a₂ * |(s : ℝ)|) / log2 := fun r s hrs ↦ by
        have h1Z : 1 ≤ r.natAbs + s.natAbs := by_contra fun h0 ↦
          hrs (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
        have hsum1 : (1 : ℝ) ≤ |(r : ℝ)| + |(s : ℝ)| := by
          rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
          exact_mod_cast h1Z
        rw [le_div_iff₀ hlog2]
        have hm1 : min u₁ u₂ * log2 ≤ a₁ := by
          have := mul_le_mul_of_nonneg_right (min_le_left u₁ u₂) hlog2.le
          rwa [div_mul_cancel₀ a₁ hlog2.ne'] at this
        have hm2 : min u₁ u₂ * log2 ≤ a₂ := by
          have := mul_le_mul_of_nonneg_right (min_le_right u₁ u₂) hlog2.le
          rwa [div_mul_cancel₀ a₂ hlog2.ne'] at this
        have hnn : 0 ≤ min u₁ u₂ * log2 :=
          mul_nonneg (le_min (by positivity) (by positivity)) hlog2.le
        nlinarith only [hm1, hm2, hsum1, hnn, abs_nonneg (r : ℝ), abs_nonneg (s : ℝ)]
      exact le_min
        (hvec r₁ s₁ fun h0 ↦
          absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] : r₁ * s₂ - r₂ * s₁ = 0)
            (by omega))
        (hvec r₂ s₂ fun h0 ↦
          absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] : r₁ * s₂ - r₂ * s₁ = 0)
            (by omega))
    have hk_le' : (k_gcd : ℝ) ≤ H + min u₁' u₂' := by
      have hk0 := padicValNat_gcd_le Nat.prime_two hb₁ hb₂ hA₁_gt hA₂_gt
        (by simpa [log2] using hu₁) (by simpa [log2] using hu₂)
      simp only [Nat.cast_ofNat] at hk0
      linarith
    obtain ⟨hγ₁_ne, hγ₂_ne, hvγ₁, hvγ₂⟩ :=
      PadicLogReduce.reduced_bases_units Nat.prime_two hindep.1 hindep.2.1 hv₁ hv₂ r₁ s₁ r₂ s₂
    change γ₁ ≠ 0 at hγ₁_ne
    change γ₂ ≠ 0 at hγ₂_ne
    change padicValRat 2 γ₁ = 0 at hvγ₁
    change padicValRat 2 γ₂ = 0 at hvγ₂
    have hγ_ind : ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 :=
      PadicLogReduce.reduced_bases_mulIndep hindep (by omega : r₁ * s₂ - r₂ * s₁ ≠ 0)
    obtain ⟨hc₁, _, _⟩ := PadicLogReduce.coprime_exp_bounds hb₁ hb₂
    obtain ⟨hcop_m, hndvd_m, hb'_m⟩ :=
      PadicLogReduce.redExp_coprime_and_bound c₂ Nat.prime_two hd_pos hc₁ ha₁_pos ha₂_pos hdet
    change Nat.Coprime m₁.natAbs m₂.natAbs at hcop_m
    change ¬ (2 : ℤ) ∣ m₁ ∨ ¬ (2 : ℤ) ∣ m₂ at hndvd_m
    change |(m₁ : ℝ)| / a₂' + |(m₂ : ℝ)| / a₁' ≤ 2 * ((c₁ : ℝ) / a₂ + (c₂ : ℝ) / a₁) at hb'_m
    obtain ⟨hγ₁_int, hγ₁_1⟩ := PadicSublatDet.ordKernel_zpow_padicCongr_one Nat.prime_two
      hindep.1 hindep.2.1 hv₁ hv₂ hmem₁
    obtain ⟨hγ₂_int, hγ₂_1⟩ := PadicSublatDet.ordKernel_zpow_padicCongr_one Nat.prime_two
      hindep.1 hindep.2.1 hv₁ hv₂ hmem₂
    simp only [↓reduceIte] at hγ₁_1 hγ₂_1
    change PadicHankelVal.IsPadicInt 2 γ₁ at hγ₁_int
    change PadicHankelVal.PadicCongr 2 2 γ₁ 1 at hγ₁_1
    change PadicHankelVal.IsPadicInt 2 γ₂ at hγ₂_int
    change PadicHankelVal.PadicCongr 2 2 γ₂ 1 at hγ₂_1
    change max (Height.logHeight₁ γ₁) log2 ≤ a₁' at hht_γ₁
    change max (Height.logHeight₁ γ₂) log2 ≤ a₂' at hht_γ₂
    have hc₁_le : (c₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast Nat.div_le_self b₁ _
    have hc₂_le : (c₂ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast Nat.div_le_self b₂ _
    have ha₁'_eq : a₁' = u₁' * log2 := (div_mul_cancel₀ a₁' hlog2.ne').symm
    have ha₂'_eq : a₂' = u₂' * log2 := (div_mul_cancel₀ a₂' hlog2.ne').symm
    obtain ⟨_, _, hexp_ge⟩ := mul_logp_le_exp_sub b₂ Nat.prime_two hb₁ hA₁_gt hA₂_gt
    simp only [Nat.cast_ofNat] at hexp_ge
    change ((b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁) * Real.log 2 ≤
      Real.exp (H * Real.log 2 - 2 / 5) at hexp_ge
    clear_value m₁ m₂ γ₁ γ₂ c₁ c₂ k_gcd a₁' a₂' u₁' u₂' H L
    by_cases hzero : m₁ = 0 ∨ m₂ = 0
    · have hsingle := PadicLogReduce.padicValRat_single_log_le Nat.prime_two hγ₁_ne hγ₂_ne
        hcop_m hzero
      simp only [Nat.cast_ofNat] at hsingle
      have hmax_ht : max (Height.logHeight₁ γ₁) (Height.logHeight₁ γ₂) ≤ max u₁' u₂' * log2 := by
        refine max_le ?_ ?_
        · exact ((le_max_left _ _).trans hht_γ₁).trans
            (ha₁'_eq.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog2.le))
        · exact ((le_max_left _ _).trans hht_γ₂).trans
            (ha₂'_eq.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog2.le))
      have hv_le : (padicValRat 2 (γ₁ ^ m₁ * γ₂ ^ m₂ - 1) : ℝ) ≤ max u₁' u₂' + 1 :=
        le_of_mul_le_mul_right
          (by linarith only [hsingle, hmax_ht] : _ * log2 ≤ (max u₁' u₂' + 1) * log2) hlog2
      have hu₁'_pos : 0 ≤ u₁' := by linarith only [hu₁']
      have hu₂'_pos : 0 ≤ u₂' := by linarith only [hu₂']
      have hmax_Ap : max u₁' u₂' ≤ Ap :=
        max_le (le_mul_of_one_le_right hu₁'_pos hu₂') (le_mul_of_one_le_left hu₂'_pos hu₁')
      have hmin_Ap : min u₁' u₂' ≤ Ap :=
        (min_le_left u₁' u₂').trans (le_mul_of_one_le_right hu₁'_pos hu₂')
      exact single_log_bound_le hH14 hAp_ge1 (by linarith only [hv_le, hmax_Ap])
        (by linarith only [hk_le', hmin_Ap])
    · push Not at hzero
      obtain ⟨hm₁_ne, hm₂_ne⟩ := hzero
      have hne1 : γ₁ ^ m₁ * γ₂ ^ m₂ - 1 ≠ 0 := fun h0 ↦
        hm₁_ne (hγ_ind m₁ m₂ (sub_eq_zero.mp h0)).1
      obtain ⟨hht_δ₁, hht_δ₂, hval_δ⟩ := PadicLogReduce.padicValRat_signed_zpow_eq_pow_sub_pow
        Nat.prime_two hγ₁_ne hγ₂_ne hvγ₁ hvγ₂ hm₁_ne hm₂_ne hne1
      set δ₁ : ℚ := if 0 < m₁ then γ₁ else γ₁⁻¹
      set δ₂ : ℚ := if 0 < m₂ then γ₂⁻¹ else γ₂
      set e₁ : ℕ := m₁.natAbs
      set e₂ : ℕ := m₂.natAbs
      rw [hval_δ]
      obtain ⟨hδ₁_ne, hvδ₁, hδ₁_int, hδ₁_1, ε₁, hε₁, hδ₁_pow⟩ :=
        sign_inv_unit_props hγ₁_ne hvγ₁ hγ₁_int hγ₁_1 (0 < m₁)
      change δ₁ ≠ 0 at hδ₁_ne
      change padicValRat 2 δ₁ = 0 at hvδ₁
      change PadicHankelVal.IsPadicInt 2 δ₁ at hδ₁_int
      change PadicHankelVal.PadicCongr 2 2 δ₁ 1 at hδ₁_1
      change δ₁ = γ₁ ^ ε₁ at hδ₁_pow
      obtain ⟨hδ₂_ne, hvδ₂, hδ₂_int, hδ₂_1, ε₂, hε₂, hδ₂_pow⟩ :=
        sign_inv_unit_props hγ₂_ne hvγ₂ hγ₂_int hγ₂_1 (¬ 0 < m₂)
      have hδ₂_eq : δ₂ = if ¬ 0 < m₂ then γ₂ else γ₂⁻¹ := by
        dsimp only [δ₂]
        split_ifs
        · rfl
        · rfl
      rw [← hδ₂_eq] at hδ₂_ne hvδ₂ hδ₂_int hδ₂_1 hδ₂_pow
      have hδ_ind : ∀ k₁ k₂ : ℤ, δ₁ ^ k₁ * δ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 := fun k₁ k₂ hm ↦ by
        rw [hδ₁_pow, hδ₂_pow, ← zpow_mul, ← zpow_mul] at hm
        obtain ⟨heq1, heq2⟩ := hγ_ind (ε₁ * k₁) (ε₂ * k₂) hm
        have hε₁_ne : ε₁ ≠ 0 := by
          rcases hε₁ with rfl | rfl
          · norm_num
          · norm_num
        have hε₂_ne : ε₂ ≠ 0 := by
          rcases hε₂ with rfl | rfl
          · norm_num
          · norm_num
        exact ⟨(mul_eq_zero.mp heq1).resolve_left hε₁_ne,
          (mul_eq_zero.mp heq2).resolve_left hε₂_ne⟩
      have he₁_pos : 1 ≤ e₁ := Int.natAbs_pos.mpr hm₁_ne
      have he₂_pos : 1 ≤ e₂ := Int.natAbs_pos.mpr hm₂_ne
      have hb'_e : (e₁ : ℝ) / (u₂' * log2) + (e₂ : ℝ) / (u₁' * log2) ≤
          2 * ((b₁ : ℝ) / a₂ + (b₂ : ℝ) / a₁) := by
        have hcb : (c₁ : ℝ) / a₂ + (c₂ : ℝ) / a₁ ≤ (b₁ : ℝ) / a₂ + (b₂ : ℝ) / a₁ :=
          add_le_add (div_le_div_of_nonneg_right hc₁_le ha₂_pos.le)
            (div_le_div_of_nonneg_right hc₂_le ha₁_pos.le)
        have he₁_abs : (e₁ : ℝ) = |(m₁ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        have he₂_abs : (e₂ : ℝ) = |(m₂ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← ha₂'_eq, ← ha₁'_eq, he₁_abs, he₂_abs]
        linarith only [hb'_m, hcb]
      have hht_δ₁' : Height.logHeight₁ δ₁ ≤ u₁' * log2 :=
        hht_δ₁.trans_le (((le_max_left _ _).trans hht_γ₁).trans_eq ha₁'_eq)
      have hht_δ₂' : Height.logHeight₁ δ₂ ≤ u₂' * log2 :=
        hht_δ₂.trans_le (((le_max_left _ _).trans hht_γ₂).trans_eq ha₂'_eq)
      by_cases h2e₁ : ¬ 2 ∣ e₁
      · exact padicValRat_le_even_coprime_wlog hH14 hu₁' hu₂' he₁_pos he₂_pos hcop_m h2e₁
          hexp_ge hb'_e hk_le' hδ₁_ne hδ₂_ne hvδ₁ hvδ₂ hδ_ind hht_δ₁' hht_δ₂'
          hδ₁_int hδ₁_1 hδ₂_int hδ₂_1
      · push Not at h2e₁
        have hm₁_dvd : (2 : ℤ) ∣ m₁ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2e₁)
        have h2e₂ : ¬ 2 ∣ e₂ := fun hd2 ↦
          (hndvd_m.resolve_left (not_not.mpr hm₁_dvd))
            (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd2))
        have hδ_ind_symm : ∀ k₁ k₂ : ℤ, δ₂ ^ k₁ * δ₁ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 :=
          fun k₁ k₂ hm ↦ (hδ_ind k₂ k₁ (by rwa [mul_comm] at hm)).symm
        have hsymm := padicValRat_le_even_coprime_wlog hH14 hu₂' hu₁' he₂_pos he₁_pos
          hcop_m.symm h2e₂ hexp_ge (by linarith only [hb'_e]) (by rwa [min_comm])
          hδ₂_ne hδ₁_ne hvδ₂ hvδ₁ hδ_ind_symm hht_δ₂' hht_δ₁' hδ₂_int hδ₂_1 hδ₁_int hδ₁_1
        have hval_neg : padicValRat 2 (δ₁ ^ e₁ - δ₂ ^ e₂) = padicValRat 2 (δ₂ ^ e₂ - δ₁ ^ e₁) := by
          rw [show δ₁ ^ e₁ - δ₂ ^ e₂ = -(δ₂ ^ e₂ - δ₁ ^ e₁) by ring, padicValRat.neg]
        rw [hval_neg]
        dsimp only [Ap]
        linarith [hsymm, mul_comm u₂' u₁']

/-! ### 5. Unified Explicit Two-Logarithm Theorems and Sharpness -/

/-- **Normalized Explicit Bugeaud–Laurent Bound for Two $p$-Adic Logarithms over $\mathbb{Q}$**:
bounds $v_p(\alpha_1^{b_1} - \alpha_2^{b_2})$ in terms of `normLogRatio`. -/
theorem padicValRat_pow_sub_pow_le_normLogRatio {p g b₁ b₂ : ℕ} (hp : p.Prime) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1))
    {A₁ A₂ : ℝ} (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      24 * (p : ℝ) * (g : ℝ) / ((p : ℝ) - 1) * (normLogRatio p b₁ b₂ A₁ A₂) ^ 2 *
        (Real.log A₁ / Real.log p) * (Real.log A₂ / Real.log p) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hA₁' : max (Height.logHeight₁ α₁) (Real.log 2) ≤ Real.log A₁ := by simpa using hA₁
    have hA₂' : max (Height.logHeight₁ α₂) (Real.log 2) ≤ Real.log A₂ := by simpa using hA₂
    simpa only [Nat.cast_ofNat] using padicValRat_le_even hg hb₁ hb₂ hv₁ hv₂ hindep
      (heven rfl) hA₁_gt hA₂_gt hA₁' hA₂'
  · have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
    exact padicValRat_le_odd hp hp3 hg hb₁ hb₂ hv₁ hv₂ hindep (hodd hp3)
      hA₁_gt hA₂_gt hA₁ hA₂

/-- **Explicit Bugeaud–Laurent Upper Bound for Two $p$-Adic Logarithms over $\mathbb{Q}$**:
full unnormalized form dividing by $(p - 1)(\log p)^4$. -/
theorem padicValRat_pow_sub_pow_le_explicit {p g b₁ b₂ : ℕ} (hp : p.Prime) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1))
    {A₁ A₂ : ℝ} (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      24 * (p : ℝ) * (g : ℝ) / (((p : ℝ) - 1) * (Real.log p) ^ 4) *
        (max (Real.log ((b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁) +
            Real.log (Real.log p) + 0.4)
          (max 10 (10 * Real.log p))) ^ 2 * Real.log A₁ * Real.log A₂ := by
  have h := padicValRat_pow_sub_pow_le_normLogRatio hp hg hb₁ hb₂ hv₁ hv₂ hindep
    hodd heven hA₁_gt hA₂_gt hA₁ hA₂
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  refine h.trans_eq ?_
  rw [normLogRatio_def]
  field_simp [hlogp.ne', hp1.ne']

/-- **Sharpness of the Weil Height Hypothesis $h(\alpha_1) \le \log A_1$**: at $p = 3, g = 1,
b_1 = b_2 = 1, A_1 = A_2 = 3$, there exist multiplicatively independent $3$-adic units
$\alpha_1, \alpha_2 \in \mathbb{Q}^\times$ with $v_3(\alpha_i - 1) \ge 1$ and
$h(\alpha_2) \le \log 3$, violating $h(\alpha_1) \le \log A_1$, for which
$v_3(\alpha_1 - \alpha_2) = 3601 > 3600$. -/
theorem exists_gt_padicLogBound_of_logHeight_gt :
    ∃ α₁ α₂ : ℚ,
      padicValRat 3 α₁ = 0 ∧ padicValRat 3 α₂ = 0 ∧
      (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) ∧
      1 ≤ padicValRat 3 (α₁ - 1) ∧ 1 ≤ padicValRat 3 (α₂ - 1) ∧
      24 * (3 : ℝ) * (1 : ℝ) / ((3 : ℝ) - 1) * (normLogRatio 3 1 1 3 3) ^ 2 *
        (Real.log 3 / Real.log 3) * (Real.log 3 / Real.log 3) <
        (padicValRat 3 (α₁ ^ 1 - α₂ ^ 1) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 3601 := ⟨3601, rfl⟩
  have hK_pos : 1 ≤ K := by omega
  let N : ℕ := 4 + 3 ^ K
  have hN_pos : 4 < N := by
    dsimp only [N]
    have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by norm_num)
    omega
  have hN_ndvd3 : ¬ 3 ∣ N := by
    dsimp only [N]
    intro hd
    have h3 : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have h4 : 3 ∣ 4 := (Nat.dvd_add_left h3).mp hd
    omega
  have hN_ndvd2 : ¬ 2 ∣ N := by
    have hpow_odd : 3 ^ K % 2 = 1 := by
      rw [Nat.pow_mod, show 3 % 2 = 1 by norm_num, one_pow]
      norm_num
    dsimp only [N]
    omega
  refine ⟨(N : ℚ), 4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hN_ndvd3, Nat.cast_zero]
  · rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4), Nat.cast_zero]
  · refine ⟨Nat.cast_ne_zero.mpr (by omega), by norm_num, fun k₁ k₂ hmul ↦ ?_⟩
    have hv2 := congrArg (padicValRat 2) hmul
    rw [padicValRat.mul (zpow_ne_zero k₁ (Nat.cast_ne_zero.mpr (by omega)))
      (zpow_ne_zero k₂ (by norm_num)), padicValRat.zpow, padicValRat.zpow, padicValRat.one] at hv2
    have hvN2 : padicValRat 2 (N : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hN_ndvd2, Nat.cast_zero]
    have hv42 : padicValRat 2 (4 : ℚ) = 2 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    rw [hvN2, hv42, mul_zero, zero_add] at hv2
    have hk₂ : k₂ = 0 := by omega
    subst hk₂
    rw [zpow_zero, mul_one] at hmul
    have hN_gt1 : (1 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 1 < N)
    refine ⟨?_, rfl⟩
    rcases lt_trichotomy k₁ 0 with hneg | rfl | hpos
    · exact absurd hmul (zpow_lt_one_of_neg₀ hN_gt1 hneg).ne
    · rfl
    · exact absurd hmul (one_lt_zpow₀ hN_gt1 hpos).ne'
  · have hsub : (N : ℚ) - 1 = (3 : ℚ) * ((1 + 3 ^ (K - 1) : ℕ) : ℚ) := by
      dsimp only [N]
      have hK_succ : K = (K - 1) + 1 := by omega
      nth_rw 1 [hK_succ]
      rw [pow_succ]
      push_cast
      ring
    have hq_ne : ((1 + 3 ^ (K - 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.add_pos_left zero_lt_one (3 ^ (K - 1))).ne'
    rw [hsub, padicValRat.mul (by norm_num) hq_ne,
      show padicValRat 3 (3 : ℚ) = 1 from by simpa using padicValRat.self (p := 3) (by norm_num),
      padicValRat.of_nat]
    linarith [Nat.cast_nonneg (α := ℤ) (multiplicity 3 (1 + 3 ^ (K - 1)))]
  · rw [show (4 : ℚ) - 1 = (3 : ℚ) by norm_num]
    have hv3 : padicValRat 3 (3 : ℚ) = 1 := by simpa using padicValRat.self (p := 3) (by norm_num)
    omega
  · have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [normLogRatio_three_one_one_three_three, div_self hlog3_ne, pow_one, pow_one]
    have hdiff : (N : ℚ) - 4 = (3 : ℚ) ^ K := by
      dsimp only [N]
      push_cast
      ring
    have hv : padicValRat 3 ((3 : ℚ) ^ K) = (K : ℤ) := by
      rw [padicValRat.pow,
        show padicValRat 3 (3 : ℚ) = 1 from by simpa using padicValRat.self (p := 3) (by norm_num),
        mul_one]
    rw [hdiff, hv, Int.cast_natCast, hK]
    norm_num

end NumberTheory.DiophantineApproximation.PadicLogGlue
