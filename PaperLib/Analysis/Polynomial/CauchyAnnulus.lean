module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.List.SignVariations

/-!
# Cauchy's Annular Root Bounds and Descartes Sign-Change Parity

Formalizes Cauchy's majorant and minorant polynomials `Polynomial.cauchyPlusPoly` and
`Polynomial.cauchyMinusPoly`, the associated inner and outer root-modulus bounds
`Polynomial.cauchyPlusRadius` and `Polynomial.cauchyMinusRadius`, Cauchy's annular
localization theorem (`Polynomial.mem_cauchyRadius_annulus_of_isRoot`), and the parity complement
to Descartes' Rule of Signs (`Polynomial.even_signVariations_sub_roots_countP_pos`,
`Polynomial.roots_countP_pos_eq_one_of_signVariations_eq_one`).

## Main declarations

- `Polynomial.cauchyPlusPoly`, `Polynomial.cauchyPlusPoly_def`, `Polynomial.coeff_cauchyPlusPoly`
- `Polynomial.cauchyMinusPoly`, `Polynomial.cauchyMinusPoly_def`, `Polynomial.coeff_cauchyMinusPoly`
- `Polynomial.cauchyPlusRadius`, `Polynomial.cauchyPlusRadius_def`,
  `Polynomial.cauchyPlusRadius_nonneg`, `Polynomial.cauchyPlusRadius_pos`,
  `Polynomial.eval_cauchyPlusPoly_cauchyPlusRadius`,
  `Polynomial.cauchyPlusRadius_le_norm`, `Polynomial.cauchyPlusRadius_le_norm_of_aeval_eq_zero`
- `Polynomial.cauchyMinusRadius`, `Polynomial.cauchyMinusRadius_def`,
  `Polynomial.cauchyMinusRadius_nonneg`, `Polynomial.cauchyMinusRadius_pos`,
  `Polynomial.eval_cauchyMinusPoly_cauchyMinusRadius`,
  `Polynomial.norm_le_cauchyMinusRadius`, `Polynomial.norm_le_cauchyMinusRadius_of_aeval_eq_zero`,
  `Polynomial.mem_cauchyRadius_annulus_of_isRoot`
- `Polynomial.even_signVariations_sub_roots_countP_pos`,
  `Polynomial.roots_countP_pos_eq_one_of_signVariations_eq_one`,
  `Polynomial.signVariations_eq_one_of_single_sign_change`
-/

public section

namespace Polynomial

section CauchyAnnulus

/-- Cauchy's majorant polynomial
`f₊(x) = ∑_{k=1}^{deg p} ‖a_k‖ x^k - ‖a_0‖` associated to `p ∈ ℂ[X]`. -/
noncomputable def cauchyPlusPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 p.natDegree, monomial k ‖p.coeff k‖ - C ‖p.coeff 0‖

/-- Definitional equality unfolding `Polynomial.cauchyPlusPoly`. -/
lemma cauchyPlusPoly_def (p : ℂ[X]) :
    p.cauchyPlusPoly =
      ∑ k ∈ Finset.Icc 1 p.natDegree, monomial k ‖p.coeff k‖ - C ‖p.coeff 0‖ := by
  rfl

/-- Coefficient formula for `Polynomial.cauchyPlusPoly`. -/
@[simp, grind =]
lemma coeff_cauchyPlusPoly (p : ℂ[X]) (k : ℕ) :
    p.cauchyPlusPoly.coeff k =
      if k = 0 then -‖p.coeff 0‖ else if k ≤ p.natDegree then ‖p.coeff k‖ else 0 := by
  rw [cauchyPlusPoly_def, coeff_sub, finsetSum_coeff]
  simp only [coeff_monomial_apply, coeff_C]
  split_ifs with hk0 hkle <;> simp_all

/-- Cauchy's minorant polynomial
`f₋(x) = ‖a_n‖ x^n - ∑_{k=0}^{n-1} ‖a_k‖ x^k` (`n = deg p`) associated to `p ∈ ℂ[X]`. -/
noncomputable def cauchyMinusPoly (p : ℂ[X]) : ℝ[X] :=
  monomial p.natDegree ‖p.coeff p.natDegree‖ -
    ∑ k ∈ Finset.range p.natDegree, monomial k ‖p.coeff k‖

/-- Definitional equality unfolding `Polynomial.cauchyMinusPoly`. -/
lemma cauchyMinusPoly_def (p : ℂ[X]) :
    p.cauchyMinusPoly =
      monomial p.natDegree ‖p.coeff p.natDegree‖ -
        ∑ k ∈ Finset.range p.natDegree, monomial k ‖p.coeff k‖ := by
  rfl

/-- Coefficient formula for `Polynomial.cauchyMinusPoly`. -/
@[simp, grind =]
lemma coeff_cauchyMinusPoly (p : ℂ[X]) (k : ℕ) :
    p.cauchyMinusPoly.coeff k =
      if k = p.natDegree then ‖p.coeff p.natDegree‖
      else if k < p.natDegree then -‖p.coeff k‖
      else 0 := by
  rw [cauchyMinusPoly_def, coeff_sub, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hkeq hklt <;> simp_all

private lemma eval_cauchyPlusPoly (p : ℂ[X]) (r : ℝ) :
    p.cauchyPlusPoly.eval r =
      (∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * r ^ k) - ‖p.coeff 0‖ := by
  rw [cauchyPlusPoly_def, eval_sub, eval_finsetSum, eval_C]
  refine congrArg (· - ‖p.coeff 0‖) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [eval_monomial]

private lemma eval_cauchyMinusPoly (p : ℂ[X]) (r : ℝ) :
    p.cauchyMinusPoly.eval r =
      ‖p.coeff p.natDegree‖ * r ^ p.natDegree -
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * r ^ k := by
  rw [cauchyMinusPoly_def, eval_sub, eval_monomial, eval_finsetSum]
  refine congrArg (‖p.coeff p.natDegree‖ * r ^ p.natDegree - ·)
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [eval_monomial]

private lemma cauchyPlusPoly_strictMonoOn {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree) :
    StrictMonoOn (fun r ↦ p.cauchyPlusPoly.eval r) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [eval_cauchyPlusPoly, eval_cauchyPlusPoly]
  suffices hsum : ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * x ^ k <
      ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * y ^ k by linarith
  have hp : p ≠ 0 := by rintro rfl; simp at hdeg
  have hlc : 0 < ‖p.coeff p.natDegree‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hdeg, le_rfl⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le k) (norm_nonneg _)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) hlc

private lemma cauchyPlusPoly_existsUnique_pos_root {p : ℂ[X]} (h0 : p.coeff 0 ≠ 0)
    (hdeg : 1 ≤ p.natDegree) : ∃! r : ℝ, 0 < r ∧ p.cauchyPlusPoly.eval r = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hdeg
  have hlc : 0 < ‖p.coeff p.natDegree‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have h0pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr h0
  have heval0 : p.cauchyPlusPoly.eval 0 < 0 := by
    rw [eval_cauchyPlusPoly]
    have hsum0 : ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * (0 : ℝ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega), mul_zero]
    linarith
  let B : ℝ := max 1 (‖p.coeff 0‖ / ‖p.coeff p.natDegree‖ + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hevalB : 0 < p.cauchyPlusPoly.eval B := by
    rw [eval_cauchyPlusPoly]
    have hmem : p.natDegree ∈ Finset.Icc 1 p.natDegree := Finset.mem_Icc.mpr ⟨hdeg, le_rfl⟩
    have hterm : ‖p.coeff p.natDegree‖ * B ^ p.natDegree ≤
        ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * B ^ k :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hBpos.le k)) hmem
    have hBpow : B ≤ B ^ p.natDegree := le_self_pow₀ hB1 (by omega)
    have hBgt : ‖p.coeff 0‖ / ‖p.coeff p.natDegree‖ < B := by
      linarith [le_max_right (1 : ℝ) (‖p.coeff 0‖ / ‖p.coeff p.natDegree‖ + 1)]
    have hmul : ‖p.coeff 0‖ < ‖p.coeff p.natDegree‖ * B := (div_lt_iff₀' hlc).mp hBgt
    nlinarith
  obtain ⟨r, hr, hreval⟩ := intermediate_value_Ioo hBpos.le p.cauchyPlusPoly.continuousOn
    (Set.mem_Ioo.mpr ⟨heval0, hevalB⟩)
  refine ⟨r, ⟨hr.1, hreval⟩, fun s ⟨hspos, hseval⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · exact absurd (cauchyPlusPoly_strictMonoOn hdeg hspos.le hr.1.le hlt) (by linarith)
  · rfl
  · exact absurd (cauchyPlusPoly_strictMonoOn hdeg hr.1.le hspos.le hgt) (by linarith)

private lemma cauchyMinusPoly_div_pow_strictMonoOn {p : ℂ[X]}
    (hlow : ∃ k < p.natDegree, p.coeff k ≠ 0) :
    StrictMonoOn (fun r ↦ p.cauchyMinusPoly.eval r / r ^ p.natDegree) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  dsimp only
  have heq : ∀ r > 0, p.cauchyMinusPoly.eval r / r ^ p.natDegree =
      ‖p.coeff p.natDegree‖ -
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * (r ^ (p.natDegree - k))⁻¹ := by
    intro r hr
    rw [eval_cauchyMinusPoly, sub_div, mul_div_cancel_right₀ _ (pow_pos hr _).ne',
      Finset.sum_div]
    refine congrArg (‖p.coeff p.natDegree‖ - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hklt : k < p.natDegree := Finset.mem_range.mp hk
    have hpow : r ^ p.natDegree = r ^ k * r ^ (p.natDegree - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hklt.le]
    rw [hpow, mul_comm ‖p.coeff k‖, mul_div_mul_left _ _ (pow_pos hr k).ne', div_eq_mul_inv]
  rw [heq x hx, heq y hy]
  suffices hsum :
      ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * (y ^ (p.natDegree - k))⁻¹ <
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * (x ^ (p.natDegree - k))⁻¹ by
    linarith
  obtain ⟨k₀, hk₀, hck₀⟩ := hlow
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_range.mpr hk₀, ?_⟩
  · have hpow : x ^ (p.natDegree - k) ≤ y ^ (p.natDegree - k) :=
      pow_le_pow_left₀ hx.le hxy.le _
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hx _) hpow) (norm_nonneg _)
  · have hpow : x ^ (p.natDegree - k₀) < y ^ (p.natDegree - k₀) :=
      pow_lt_pow_left₀ hxy hx.le (by omega)
    exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (pow_pos hx _) hpow) (norm_pos_iff.mpr hck₀)

private lemma cauchyMinusPoly_existsUnique_pos_root {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree)
    (hlow : ∃ k < p.natDegree, p.coeff k ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ p.cauchyMinusPoly.eval r = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hdeg
  have hlc : 0 < ‖p.coeff p.natDegree‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨k₀, hk₀, hck₀⟩ := hlow
  have hck₀_pos : 0 < ‖p.coeff k₀‖ := norm_pos_iff.mpr hck₀
  let ε : ℝ := min (1 / 2) ((‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖)) ^
    (1 / ((p.natDegree - k₀ : ℕ) : ℝ)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hck₀_pos (by linarith)) _)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_one : ε < 1 := by linarith
  have heval_ε : p.cauchyMinusPoly.eval ε < 0 := by
    rw [eval_cauchyMinusPoly]
    have hmem : k₀ ∈ Finset.range p.natDegree := Finset.mem_range.mpr hk₀
    have hterm : ‖p.coeff k₀‖ * ε ^ k₀ ≤
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ε ^ k :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hε_pos.le k)) hmem
    have hexp_pos : (0 : ℝ) < ((p.natDegree - k₀ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hε_le_rpow : ε ≤ (‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖)) ^
        (1 / ((p.natDegree - k₀ : ℕ) : ℝ)) := min_le_right _ _
    have hpow_le : ε ^ (p.natDegree - k₀) ≤ ‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖) := by
      calc ε ^ (p.natDegree - k₀)
          = ε ^ ((p.natDegree - k₀ : ℕ) : ℝ) := (Real.rpow_natCast ε _).symm
        _ ≤ ((‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖)) ^
              (1 / ((p.natDegree - k₀ : ℕ) : ℝ))) ^ ((p.natDegree - k₀ : ℕ) : ℝ) :=
            Real.rpow_le_rpow hε_pos.le hε_le_rpow hexp_pos.le
        _ = ‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖) := by
            rw [← Real.rpow_mul (div_nonneg hck₀_pos.le (by linarith)),
              one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
    have hsplit_pow : ε ^ p.natDegree = ε ^ k₀ * ε ^ (p.natDegree - k₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hk₀.le]
    have hcmp1 : ‖p.coeff p.natDegree‖ * ε ^ (p.natDegree - k₀) ≤ ‖p.coeff k₀‖ / 2 := by
      calc ‖p.coeff p.natDegree‖ * ε ^ (p.natDegree - k₀)
          ≤ ‖p.coeff p.natDegree‖ * (‖p.coeff k₀‖ / (2 * ‖p.coeff p.natDegree‖)) :=
            mul_le_mul_of_nonneg_left hpow_le hlc.le
        _ = ‖p.coeff k₀‖ / 2 := by field_simp
    have hcmp2 : ‖p.coeff p.natDegree‖ * ε ^ p.natDegree ≤ (‖p.coeff k₀‖ / 2) * ε ^ k₀ := by
      rw [hsplit_pow]
      calc ‖p.coeff p.natDegree‖ * (ε ^ k₀ * ε ^ (p.natDegree - k₀))
          = (‖p.coeff p.natDegree‖ * ε ^ (p.natDegree - k₀)) * ε ^ k₀ := by ring
        _ ≤ (‖p.coeff k₀‖ / 2) * ε ^ k₀ :=
            mul_le_mul_of_nonneg_right hcmp1 (pow_nonneg hε_pos.le k₀)
    have hstrict : (‖p.coeff k₀‖ / 2) * ε ^ k₀ < ‖p.coeff k₀‖ * ε ^ k₀ :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hε_pos k₀)
    linarith
  let S := ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖
  let B : ℝ := max 1 (S / ‖p.coeff p.natDegree‖ + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hε_lt_B : ε < B := lt_of_lt_of_le hε_lt_one hB1
  have heval_B : 0 < p.cauchyMinusPoly.eval B := by
    rw [eval_cauchyMinusPoly]
    have hsum_le :
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * B ^ k ≤ S * B ^ (p.natDegree - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hklt : k < p.natDegree := Finset.mem_range.mp hk
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (norm_nonneg _)
    have hBpow : B ^ p.natDegree = B * B ^ (p.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdeg, pow_succ']
    have hBgt : S / ‖p.coeff p.natDegree‖ < B := by
      linarith [le_max_right (1 : ℝ) (S / ‖p.coeff p.natDegree‖ + 1)]
    have hmul : S < ‖p.coeff p.natDegree‖ * B := (div_lt_iff₀' hlc).mp hBgt
    have hpow_pos : 0 < B ^ (p.natDegree - 1) := pow_pos hBpos _
    nlinarith
  obtain ⟨r, hr, hreval⟩ := intermediate_value_Ioo hε_lt_B.le p.cauchyMinusPoly.continuousOn
    (Set.mem_Ioo.mpr ⟨heval_ε, heval_B⟩)
  dsimp only at hreval
  have hrpos : 0 < r := lt_trans hε_pos hr.1
  refine ⟨r, ⟨hrpos, hreval⟩, fun s ⟨hspos, hseval⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · have hmono := cauchyMinusPoly_div_pow_strictMonoOn ⟨k₀, hk₀, hck₀⟩ hspos hrpos hlt
    dsimp only at hmono
    rw [hseval, hreval, zero_div, zero_div] at hmono
    exact absurd hmono (lt_irrefl 0)
  · rfl
  · have hmono := cauchyMinusPoly_div_pow_strictMonoOn ⟨k₀, hk₀, hck₀⟩ hrpos hspos hgt
    dsimp only at hmono
    rw [hseval, hreval, zero_div, zero_div] at hmono
    exact absurd hmono (lt_irrefl 0)

/-- Cauchy's inner root-modulus radius `f̂₊ ≥ 0`: the unique positive root of `p.cauchyPlusPoly`
when `p.coeff 0 ≠ 0` and `1 ≤ p.natDegree`, and `0` otherwise. -/
noncomputable def cauchyPlusRadius (p : ℂ[X]) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ p.cauchyPlusPoly.eval r = 0}

/-- Definitional equality unfolding `Polynomial.cauchyPlusRadius`. -/
lemma cauchyPlusRadius_def (p : ℂ[X]) :
    p.cauchyPlusRadius = sInf {r : ℝ | 0 < r ∧ p.cauchyPlusPoly.eval r = 0} := by
  rfl

/-- Cauchy's outer root-modulus radius `f̂₋ ≥ 0`: the unique positive root of `p.cauchyMinusPoly`
when `1 ≤ p.natDegree` and some lower coefficient `p.coeff k` (`k < p.natDegree`) is nonzero,
and `0` otherwise. -/
noncomputable def cauchyMinusRadius (p : ℂ[X]) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ p.cauchyMinusPoly.eval r = 0}

/-- Definitional equality unfolding `Polynomial.cauchyMinusRadius`. -/
lemma cauchyMinusRadius_def (p : ℂ[X]) :
    p.cauchyMinusRadius = sInf {r : ℝ | 0 < r ∧ p.cauchyMinusPoly.eval r = 0} := by
  rfl

/-- Characterization of `Polynomial.cauchyPlusRadius` when `p.coeff 0 ≠ 0` and
`1 ≤ p.natDegree`. -/
theorem cauchyPlusRadius_eq_of_isRoot {p : ℂ[X]} (h0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree)
    {r : ℝ} (hrpos : 0 < r) (hr : p.cauchyPlusPoly.eval r = 0) :
    p.cauchyPlusRadius = r := by
  obtain ⟨r₀, hr₀, huniq⟩ := cauchyPlusPoly_existsUnique_pos_root h0 hdeg
  have hr_eq : r = r₀ := huniq r ⟨hrpos, hr⟩
  have hset : {s : ℝ | 0 < s ∧ p.cauchyPlusPoly.eval s = 0} = {r} := by
    ext s
    refine ⟨fun hs ↦ (huniq s hs).trans hr_eq.symm, fun hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨hrpos, hr⟩
  rw [cauchyPlusRadius_def, hset, csInf_singleton]

/-- Characterization of `Polynomial.cauchyMinusRadius` when `1 ≤ p.natDegree` and at least one
lower-degree coefficient is nonzero. -/
theorem cauchyMinusRadius_eq_of_isRoot {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree)
    (hlow : ∃ k < p.natDegree, p.coeff k ≠ 0) {r : ℝ} (hrpos : 0 < r)
    (hr : p.cauchyMinusPoly.eval r = 0) :
    p.cauchyMinusRadius = r := by
  obtain ⟨r₀, hr₀, huniq⟩ := cauchyMinusPoly_existsUnique_pos_root hdeg hlow
  have hr_eq : r = r₀ := huniq r ⟨hrpos, hr⟩
  have hset : {s : ℝ | 0 < s ∧ p.cauchyMinusPoly.eval s = 0} = {r} := by
    ext s
    refine ⟨fun hs ↦ (huniq s hs).trans hr_eq.symm, fun hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨hrpos, hr⟩
  rw [cauchyMinusRadius_def, hset, csInf_singleton]

/-- `Polynomial.cauchyPlusRadius` is a root of `p.cauchyPlusPoly` whenever `p.coeff 0 ≠ 0` and
`1 ≤ p.natDegree`. -/
theorem eval_cauchyPlusPoly_cauchyPlusRadius {p : ℂ[X]} (h0 : p.coeff 0 ≠ 0)
    (hdeg : 1 ≤ p.natDegree) : p.cauchyPlusPoly.eval p.cauchyPlusRadius = 0 := by
  obtain ⟨r₀, hr₀, _⟩ := cauchyPlusPoly_existsUnique_pos_root h0 hdeg
  rw [cauchyPlusRadius_eq_of_isRoot h0 hdeg hr₀.1 hr₀.2, hr₀.2]

/-- `Polynomial.cauchyMinusRadius` is a root of `p.cauchyMinusPoly` whenever `1 ≤ p.natDegree` and
at least one lower-degree coefficient is nonzero. -/
theorem eval_cauchyMinusPoly_cauchyMinusRadius {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree)
    (hlow : ∃ k < p.natDegree, p.coeff k ≠ 0) :
    p.cauchyMinusPoly.eval p.cauchyMinusRadius = 0 := by
  obtain ⟨r₀, hr₀, _⟩ := cauchyMinusPoly_existsUnique_pos_root hdeg hlow
  rw [cauchyMinusRadius_eq_of_isRoot hdeg hlow hr₀.1 hr₀.2, hr₀.2]

/-- `Polynomial.cauchyPlusRadius` is always nonnegative. -/
theorem cauchyPlusRadius_nonneg (p : ℂ[X]) : 0 ≤ p.cauchyPlusRadius := by
  rw [cauchyPlusRadius_def]
  exact Real.sInf_nonneg fun r hr ↦ hr.1.le

/-- `Polynomial.cauchyPlusRadius` is strictly positive whenever `p.coeff 0 ≠ 0` and
`1 ≤ p.natDegree`. -/
theorem cauchyPlusRadius_pos {p : ℂ[X]} (h0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) :
    0 < p.cauchyPlusRadius := by
  obtain ⟨r₀, hr₀, _⟩ := cauchyPlusPoly_existsUnique_pos_root h0 hdeg
  rw [cauchyPlusRadius_eq_of_isRoot h0 hdeg hr₀.1 hr₀.2]
  exact hr₀.1

/-- `Polynomial.cauchyMinusRadius` is always nonnegative. -/
theorem cauchyMinusRadius_nonneg (p : ℂ[X]) : 0 ≤ p.cauchyMinusRadius := by
  rw [cauchyMinusRadius_def]
  exact Real.sInf_nonneg fun r hr ↦ hr.1.le

/-- `Polynomial.cauchyMinusRadius` is strictly positive whenever `1 ≤ p.natDegree` and at least
one lower-degree coefficient is nonzero. -/
theorem cauchyMinusRadius_pos {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree)
    (hlow : ∃ k < p.natDegree, p.coeff k ≠ 0) : 0 < p.cauchyMinusRadius := by
  obtain ⟨r₀, hr₀, _⟩ := cauchyMinusPoly_existsUnique_pos_root hdeg hlow
  rw [cauchyMinusRadius_eq_of_isRoot hdeg hlow hr₀.1 hr₀.2]
  exact hr₀.1

/-- **Cauchy's lower root-modulus bound**: every complex root `z` of a nonzero polynomial
`p ∈ ℂ[X]` satisfies `p.cauchyPlusRadius ≤ ‖z‖`. -/
theorem cauchyPlusRadius_le_norm {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    p.cauchyPlusRadius ≤ ‖z‖ := by
  by_cases hcond : p.coeff 0 ≠ 0 ∧ 1 ≤ p.natDegree
  · obtain ⟨h0, hdeg⟩ := hcond
    have hlb_pos : 0 < p.cauchyPlusRadius := cauchyPlusRadius_pos h0 hdeg
    have hlb_eval : p.cauchyPlusPoly.eval p.cauchyPlusRadius = 0 :=
      eval_cauchyPlusPoly_cauchyPlusRadius h0 hdeg
    by_contra hlt
    push Not at hlt
    have hz0 : z ≠ 0 := by
      intro hzeq
      rw [IsRoot.def, hzeq, ← coeff_zero_eq_eval_zero] at hz
      exact h0 hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have heval_neg : p.cauchyPlusPoly.eval ‖z‖ < 0 := by
      have hmono := cauchyPlusPoly_strictMonoOn hdeg hzpos.le hlb_pos.le hlt
      linarith [hlb_eval]
    rw [eval_cauchyPlusPoly] at heval_neg
    have hsplit : p.eval z =
        p.coeff 0 + ∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k := by
      rw [eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
      have hIco : Finset.Ico 1 (p.natDegree + 1) = Finset.Icc 1 p.natDegree := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco, pow_zero, mul_one]
    have h0eq : ‖p.coeff 0‖ = ‖∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k‖ := by
      rw [IsRoot.def, hsplit] at hz
      rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    have hle_sum : ‖∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k‖ ≤
        ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k := by
      calc ‖∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow]
    linarith
  · push Not at hcond
    have hzero : p.cauchyPlusRadius = 0 := by
      rw [cauchyPlusRadius_def]
      by_cases hdeg : p.natDegree = 0
      · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg
        have hc : c ≠ 0 := by rintro rfl; simp at hp
        have hemp : {r : ℝ | 0 < r ∧ (C c).cauchyPlusPoly.eval r = 0} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _
          rw [eval_cauchyPlusPoly, natDegree_C, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
            zero_sub, coeff_C_zero]
          exact neg_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
        rw [hemp, Real.sInf_empty]
      · have h0 : p.coeff 0 = 0 := by
          by_contra hc0
          exact absurd (hcond hc0) (by omega)
        have hlc : 0 < ‖p.coeff p.natDegree‖ :=
          norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
        have hemp : {r : ℝ | 0 < r ∧ p.cauchyPlusPoly.eval r = 0} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hr
          rw [eval_cauchyPlusPoly, h0, norm_zero, sub_zero]
          have hmem : p.natDegree ∈ Finset.Icc 1 p.natDegree :=
            Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hdeg, le_rfl⟩
          have hterm : ‖p.coeff p.natDegree‖ * r ^ p.natDegree ≤
              ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ * r ^ k :=
            Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le k)) hmem
          have hpos : 0 < ‖p.coeff p.natDegree‖ * r ^ p.natDegree :=
            mul_pos hlc (pow_pos hr _)
          linarith
        rw [hemp, Real.sInf_empty]
    rw [hzero]
    exact norm_nonneg z

/-- **Cauchy's upper root-modulus bound**: every complex root `z` of a nonzero polynomial
`p ∈ ℂ[X]` satisfies `‖z‖ ≤ p.cauchyMinusRadius`. -/
theorem norm_le_cauchyMinusRadius {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    ‖z‖ ≤ p.cauchyMinusRadius := by
  by_cases hcond : 1 ≤ p.natDegree ∧ ∃ k < p.natDegree, p.coeff k ≠ 0
  · obtain ⟨hdeg, hlow⟩ := hcond
    have hub_pos : 0 < p.cauchyMinusRadius := cauchyMinusRadius_pos hdeg hlow
    have hub_eval : p.cauchyMinusPoly.eval p.cauchyMinusRadius = 0 :=
      eval_cauchyMinusPoly_cauchyMinusRadius hdeg hlow
    by_contra hlt
    push Not at hlt
    have hzpos : 0 < ‖z‖ := lt_trans hub_pos hlt
    have heval_pos : 0 < p.cauchyMinusPoly.eval ‖z‖ := by
      have hmono := cauchyMinusPoly_div_pow_strictMonoOn hlow hub_pos hzpos hlt
      dsimp only at hmono
      rw [hub_eval, zero_div, div_pos_iff_of_pos_right (pow_pos hzpos _)] at hmono
      exact hmono
    rw [eval_cauchyMinusPoly] at heval_pos
    have hsplit : p.eval z =
        p.coeff p.natDegree * z ^ p.natDegree +
          ∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    have htop_eq : ‖p.coeff p.natDegree * z ^ p.natDegree‖ =
        ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖ := by
      rw [IsRoot.def, hsplit] at hz
      rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    have hle_sum : ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖ ≤
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k := by
      calc ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow]
    rw [norm_mul, norm_pow] at htop_eq
    linarith
  · push Not at hcond
    by_cases hdeg0 : p.natDegree = 0
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
      rw [IsRoot.def, eval_C] at hz
      exact absurd (C_eq_zero.mpr hz) hp
    · have hlow0 : ∀ k < p.natDegree, p.coeff k = 0 := hcond (Nat.one_le_iff_ne_zero.mpr hdeg0)
      have hp_mon : p = monomial p.natDegree (p.coeff p.natDegree) := by
        ext k
        rw [coeff_monomial_apply]
        split_ifs with hkeq
        · subst hkeq; rfl
        · by_cases hklt : k < p.natDegree
          · exact hlow0 k hklt
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp_mon, IsRoot.def, eval_monomial, mul_eq_zero, pow_eq_zero_iff (by omega)] at hz
      rcases hz with hlc | hzeq
      · exact absurd (by rw [hp_mon, hlc, monomial_zero_right]) hp
      · rw [hzeq, norm_zero]
        exact cauchyMinusRadius_nonneg p

/-- **Cauchy's Annular Root Localization Theorem**: every complex root `z` of a nonzero
polynomial `p ∈ ℂ[X]` lies in the closed annulus
`p.cauchyPlusRadius ≤ ‖z‖ ≤ p.cauchyMinusRadius`. -/
theorem mem_cauchyRadius_annulus_of_isRoot {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    p.cauchyPlusRadius ≤ ‖z‖ ∧ ‖z‖ ≤ p.cauchyMinusRadius :=
  ⟨cauchyPlusRadius_le_norm hp hz, norm_le_cauchyMinusRadius hp hz⟩

/-- Specialization of Cauchy's lower root-modulus bound to `aeval z p = 0` for `p ∈ R[X]`. -/
theorem cauchyPlusRadius_le_norm_of_aeval_eq_zero {R : Type*} [CommSemiring R] [Algebra R ℂ]
    {p : R[X]} (hp : p.map (algebraMap R ℂ) ≠ 0) {z : ℂ} (hz : aeval z p = 0) :
    (p.map (algebraMap R ℂ)).cauchyPlusRadius ≤ ‖z‖ :=
  cauchyPlusRadius_le_norm hp (by rw [IsRoot.def, eval_map, ← aeval_def]; exact hz)

/-- Specialization of Cauchy's upper root-modulus bound to `aeval z p = 0` for `p ∈ R[X]`. -/
theorem norm_le_cauchyMinusRadius_of_aeval_eq_zero {R : Type*} [CommSemiring R] [Algebra R ℂ]
    {p : R[X]} (hp : p.map (algebraMap R ℂ) ≠ 0) {z : ℂ} (hz : aeval z p = 0) :
    ‖z‖ ≤ (p.map (algebraMap R ℂ)).cauchyMinusRadius :=
  norm_le_cauchyMinusRadius hp (by rw [IsRoot.def, eval_map, ← aeval_def]; exact hz)

end CauchyAnnulus

section DescartesParity

private lemma sign_parity (u v w : SignType) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ t : ℕ, (if u * v = -1 then 1 else 0) + (if v * w = -1 then 1 else 0) +
      (if u * w = -1 then 1 else 0) = 2 * t := by
  cases u <;> cases v <;> cases w <;>
    first | exact absurd rfl hu | exact absurd rfl hv | exact absurd rfl hw |
      exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

private lemma even_signVariations_add_first_last (L : List ℝ) (h0 : L.firstSign ≠ 0) :
    Even (L.signVariations + if L.firstSign * L.lastSign = -1 then 1 else 0) := by
  induction L with
  | nil => simp [List.firstSign_nil] at h0
  | cons a tl ih =>
    by_cases ha : a = 0
    · subst ha
      have htl0 : tl.firstSign ≠ 0 := by simpa [List.firstSign_zero_cons] using h0
      have htl_last : tl.lastSign ≠ 0 :=
        mt List.lastSign_eq_zero_iff_firstSign_eq_zero.mp htl0
      rw [List.firstSign_zero_cons, List.signVariations_zero_cons,
        List.lastSign_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h htl_last)]
      exact ih htl0
    · rw [List.firstSign_cons_of_ne_zero _ ha]
      by_cases htl0 : tl.firstSign = 0
      · have htl_zero : ∀ x ∈ tl, x = 0 := List.firstSign_eq_zero_iff.mp htl0
        have htl_var : tl.signVariations = 0 :=
          List.signVariations_eq_zero_of_forall_eq_zero htl_zero
        have htl_last : tl.lastSign = 0 := List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr htl0
        rw [List.signVariations_cons, htl0, mul_zero, htl_var,
          List.lastSign_cons, htl_last]
        have hnot : SignType.sign a * SignType.sign a ≠ -1 := by
          cases SignType.sign a <;> decide
        simp [hnot]
      · have htl_last : tl.lastSign ≠ 0 :=
          mt List.lastSign_eq_zero_iff_firstSign_eq_zero.mp htl0
        rw [List.signVariations_cons, List.lastSign_cons,
          ite_eq_right_iff.mpr (fun h ↦ absurd h htl_last)]
        obtain ⟨k, hk⟩ := ih htl0
        obtain ⟨t, ht⟩ := sign_parity (SignType.sign a) tl.firstSign tl.lastSign
          (sign_ne_zero.mpr ha) htl0 htl_last
        refine ⟨k + t - (if tl.firstSign * tl.lastSign = -1 then 1 else 0), ?_⟩
        omega

private lemma lastSign_eq_sign_getLast {L : List ℝ} (h0 : L ≠ []) (hlast : L.getLast h0 ≠ 0) :
    L.lastSign = SignType.sign (L.getLast h0) := by
  induction L using List.reverseRecOn with
  | nil => exact absurd rfl h0
  | append_singleton init b _ =>
    have hb : b ≠ 0 := by simpa using hlast
    rw [List.getLast_concat, List.lastSign_append, List.lastSign_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (sign_ne_zero.mpr hb))]

private lemma firstSign_eq_sign_head {L : List ℝ} (h0 : L ≠ []) (hhead : L.head h0 ≠ 0) :
    L.firstSign = SignType.sign (L.head h0) := by
  cases L with
  | nil => exact absurd rfl h0
  | cons a tl => exact List.firstSign_cons_of_ne_zero tl hhead

private lemma even_signVariations_coeffList (L : List ℝ) (h0 : L ≠ [])
    (hhead : L.head h0 ≠ 0) (hlast : L.getLast h0 ≠ 0) :
    Even (L.signVariations + if (0 < L.head h0) ↔ (0 < L.getLast h0) then 0 else 1) := by
  have hfirst : L.firstSign = SignType.sign (L.head h0) := firstSign_eq_sign_head h0 hhead
  have hlastS : L.lastSign = SignType.sign (L.getLast h0) := lastSign_eq_sign_getLast h0 hlast
  have hf0 : L.firstSign ≠ 0 := hfirst ▸ sign_ne_zero.mpr hhead
  have hmain := even_signVariations_add_first_last L hf0
  rw [hfirst, hlastS] at hmain
  have hiff : SignType.sign (L.head h0) * SignType.sign (L.getLast h0) = -1 ↔
      ¬ ((0 < L.head h0) ↔ (0 < L.getLast h0)) := by
    rcases lt_trichotomy (L.head h0) 0 with hh | hh | hh <;>
      rcases lt_trichotomy (L.getLast h0) 0 with hl | hl | hl
    · rw [sign_neg hh, sign_neg hl]; simp [hh.not_gt, hl.not_gt]
    · exact absurd hl hlast
    · rw [sign_neg hh, sign_pos hl]; simp [hh.not_gt, hl]
    · exact absurd hh hhead
    · exact absurd hh hhead
    · exact absurd hh hhead
    · rw [sign_pos hh, sign_neg hl]; simp [hh, hl.not_gt]
    · exact absurd hl hlast
    · rw [sign_pos hh, sign_pos hl]; simp [hh, hl]
  by_cases hcond : (0 < L.head h0) ↔ (0 < L.getLast h0)
  · simp only [hcond, ↓reduceIte]
    simpa only [hiff, hcond, not_true_eq_false, ↓reduceIte] using hmain
  · simp only [hcond, ↓reduceIte]
    simpa only [hiff, hcond, not_false_eq_true, ↓reduceIte] using hmain

private lemma exists_forall_eval_pos_sign_eq_leadingCoeff {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ B : ℝ, ∀ x ≥ B, (0 < P.eval x) ↔ (0 < P.leadingCoeff) := by
  by_cases hdeg : P.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg
    refine ⟨0, fun x _ ↦ ?_⟩
    simp [eval_C, leadingCoeff_C]
  · have hdeg1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
    let S : ℝ := ∑ k ∈ Finset.range P.natDegree, |P.coeff k|
    have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hlc_abs : 0 < |P.leadingCoeff| := abs_pos.mpr hlc_ne
    refine ⟨max 1 (2 * S / |P.leadingCoeff| + 1), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hsplit : P.eval x = P.leadingCoeff * x ^ P.natDegree +
        ∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, add_comm]
    have hrem : |∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k| ≤
        S * x ^ (P.natDegree - 1) := by
      calc |∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k|
          ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * x ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hxpos.le _)]
        _ ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * x ^ (P.natDegree - 1) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
        _ = S * x ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hgt : 2 * S / |P.leadingCoeff| < x := by
      linarith [le_trans (le_max_right (1 : ℝ) (2 * S / |P.leadingCoeff| + 1)) hx]
    have hmul : 2 * S < |P.leadingCoeff| * x := (div_lt_iff₀' hlc_abs).mp hgt
    have hpow_eq : x ^ P.natDegree = x * x ^ (P.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdeg1, pow_succ']
    have hpow_pos : 0 < x ^ (P.natDegree - 1) := pow_pos hxpos _
    have hdom : |∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k| <
        |P.leadingCoeff| * x ^ P.natDegree := by
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      rw [hpow_eq]
      nlinarith
    have hrem_bounds := abs_lt.mp hdom
    rw [hsplit]
    rcases lt_trichotomy P.leadingCoeff 0 with hneg | heq | hpos
    · have habs : |P.leadingCoeff| = -P.leadingCoeff := abs_of_neg hneg
      rw [habs] at hrem_bounds
      have hev_neg : P.leadingCoeff * x ^ P.natDegree +
          ∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k < 0 := by linarith
      exact ⟨fun h ↦ absurd h (not_lt_of_gt hev_neg), fun h ↦ absurd h (not_lt_of_gt hneg)⟩
    · exact absurd heq hlc_ne
    · have habs : |P.leadingCoeff| = P.leadingCoeff := abs_of_pos hpos
      rw [habs] at hrem_bounds
      have hev_pos : 0 < P.leadingCoeff * x ^ P.natDegree +
          ∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k := by linarith
      exact ⟨fun _ ↦ hpos, fun _ ↦ hev_pos⟩

private lemma exists_eq_X_pow_mul_coeff_zero_ne_zero {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ (m : ℕ) (Q : ℝ[X]), Q.coeff 0 ≠ 0 ∧ P = X ^ m * Q := by
  suffices h : ∀ (n : ℕ) (R : ℝ[X]), R.natDegree ≤ n → R ≠ 0 →
      ∃ (m : ℕ) (Q : ℝ[X]), Q.coeff 0 ≠ 0 ∧ R = X ^ m * Q from
    h P.natDegree P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro R hdeg hR
    refine ⟨0, R, ?_, by simp⟩
    have hdeg0 : R.natDegree = 0 := Nat.le_zero.mp hdeg
    intro h0
    apply hR
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
    rw [coeff_C_zero] at h0
    simp [h0]
  | succ n ih =>
    intro R hdeg hR
    by_cases h0 : R.coeff 0 = 0
    · obtain ⟨T, rfl⟩ := X_dvd_iff.mpr h0
      have hT : T ≠ 0 := right_ne_zero_of_mul hR
      have hdegT : T.natDegree ≤ n := by
        have hnat := natDegree_X_mul hT
        omega
      obtain ⟨m, Q, hQ0, hTeq⟩ := ih T hdegT hT
      refine ⟨m + 1, Q, hQ0, ?_⟩
      rw [hTeq, pow_succ', mul_assoc]
    · exact ⟨0, R, h0, by simp⟩

private lemma range_succ_eq_cons_map (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append, List.map_singleton]
    rfl

private lemma coeffList_mul_X {Q : ℝ[X]} (hQ : Q ≠ 0) :
    (Q * X).coeffList = Q.coeffList ++ [0] := by
  have hQX : Q * X ≠ 0 := mul_ne_zero hQ X_ne_zero
  rw [coeffList_of_ne_zero hQX, coeffList_of_ne_zero hQ, natDegree_mul_X hQ,
    range_succ_eq_cons_map, List.reverse_cons, List.map_append, List.map_reverse, List.map_map,
    List.map_singleton, mul_comm Q X, coeff_X_mul_zero]
  congr 1
  rw [← List.map_reverse]
  refine List.map_congr_left fun k _ ↦ ?_
  dsimp only [Function.comp_def]
  exact coeff_X_mul Q k

private lemma signVariations_mul_X_pow (Q : ℝ[X]) (m : ℕ) :
    (Q * X ^ m).signVariations = Q.signVariations := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  induction m with
  | zero => simp
  | succ m ih =>
    have hQm : Q * X ^ m ≠ 0 := mul_ne_zero hQ (pow_ne_zero m X_ne_zero)
    have hs0 : SignType.sign (0 : ℝ) = 0 := sign_zero
    rw [pow_succ, ← mul_assoc, signVariations, coeffList_mul_X hQm, List.signVariations_append,
      List.firstSign_singleton, hs0, mul_zero, List.signVariations_singleton]
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    exact ih

private lemma even_roots_countP_pos_of_coeff_zero_ne_zero {P : ℝ[X]} (hP : P ≠ 0)
    (h0 : P.coeff 0 ≠ 0) :
    Even (P.roots.countP (0 < ·) +
      if (0 < P.leadingCoeff) ↔ (0 < P.coeff 0) then 0 else 1) := by
  induction hn : P.roots.countP (0 < ·) generalizing P with
  | zero =>
    suffices hsame : (0 < P.leadingCoeff) ↔ (0 < P.coeff 0) by
      simp only [hsame, ↓reduceIte, zero_add]
      exact Even.zero
    have hno_pos : ∀ x > 0, P.eval x ≠ 0 := by
      intro x hx hrx
      have hmem : x ∈ P.roots := (mem_roots hP).mpr (IsRoot.def.mpr hrx)
      have hpos_ct : 0 < P.roots.countP (0 < ·) :=
        Multiset.countP_pos.mpr ⟨x, hmem, hx⟩
      omega
    have hsame_sign : ∀ x > 0, (0 < P.eval x) ↔ (0 < P.coeff 0) := by
      intro x hx
      by_contra hdiff
      have hivt : ∃ c ∈ Set.Ioo 0 x, P.eval c = 0 := by
        rcases lt_trichotomy (P.coeff 0) 0 with h0neg | h0eq | h0pos
        · have hxpos : 0 < P.eval x := by
            by_contra hle
            push Not at hle
            have hxlt : P.eval x < 0 := lt_of_le_of_ne hle (hno_pos x hx)
            exact hdiff ⟨fun h ↦ absurd h (not_lt_of_gt hxlt),
              fun h ↦ absurd h (not_lt_of_gt h0neg)⟩
          have h0eval : P.eval 0 < 0 := by rw [← coeff_zero_eq_eval_zero]; exact h0neg
          exact intermediate_value_Ioo hx.le P.continuousOn (Set.mem_Ioo.mpr ⟨h0eval, hxpos⟩)
        · exact absurd h0eq h0
        · have hxneg : P.eval x < 0 := by
            by_contra hge
            push Not at hge
            have hxgt : 0 < P.eval x := lt_of_le_of_ne hge (Ne.symm (hno_pos x hx))
            exact hdiff ⟨fun _ ↦ h0pos, fun _ ↦ hxgt⟩
          have h0eval : 0 < P.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact h0pos
          exact intermediate_value_Ioo' hx.le P.continuousOn (Set.mem_Ioo.mpr ⟨hxneg, h0eval⟩)
      obtain ⟨c, hc, hceval⟩ := hivt
      exact hno_pos c hc.1 hceval
    obtain ⟨B, hB⟩ := exists_forall_eval_pos_sign_eq_leadingCoeff hP
    have hB' := hB (max B 1) (le_max_left B 1)
    have hmax_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    exact hB'.symm.trans (hsame_sign (max B 1) hmax_pos)
  | succ m ih =>
    have hpos_ct : 0 < P.roots.countP (0 < ·) := by omega
    obtain ⟨η, hη_mem, hη_pos⟩ := Multiset.countP_pos.mp hpos_ct
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hη_mem)
    subst hPQ
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hQ0 : Q.coeff 0 ≠ 0 := by
      intro hq0
      apply h0
      rw [mul_coeff_zero, hq0, mul_zero]
    have hQm : Q.roots.countP (0 < ·) = m := by
      have hroots := roots_mul hP
      have hsing : (({η} : Multiset ℝ).countP (0 < ·)) = 1 := by
        rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]
        simp [hη_pos]
      rw [hroots, Multiset.countP_add, roots_X_sub_C, hsing] at hn
      omega
    have hih := ih hQ hQ0 hQm
    have hlc : ((X - C η) * Q).leadingCoeff = Q.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
    have hc0 : ((X - C η) * Q).coeff 0 = -η * Q.coeff 0 := by
      simp [coeff_zero_eq_eval_zero]
    rw [hlc, hc0]
    have hneg_lt : (0 < -η * Q.coeff 0) ↔ ¬ (0 < Q.coeff 0) := by
      rcases lt_trichotomy (Q.coeff 0) 0 with hc | hc | hc
      · exact ⟨fun _ ↦ hc.not_gt, fun _ ↦ mul_pos_of_neg_of_neg (neg_lt_zero.mpr hη_pos) hc⟩
      · exact absurd hc hQ0
      · exact ⟨fun h ↦ absurd h (not_lt_of_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη_pos) hc)),
          fun h ↦ absurd hc h⟩
    have hflip : ((0 < Q.leadingCoeff) ↔ (0 < -η * Q.coeff 0)) ↔
        ¬ ((0 < Q.leadingCoeff) ↔ (0 < Q.coeff 0)) := by
      rw [hneg_lt]
      tauto
    by_cases hcond : (0 < Q.leadingCoeff) ↔ (0 < Q.coeff 0)
    · have hcond' : ¬ ((0 < Q.leadingCoeff) ↔ (0 < -η * Q.coeff 0)) :=
        fun h ↦ (hflip.mp h) hcond
      simp only [hcond, ↓reduceIte, add_zero] at hih
      simp only [hcond', ↓reduceIte]
      obtain ⟨k, hk⟩ := hih
      exact ⟨k + 1, by omega⟩
    · have hcond' : (0 < Q.leadingCoeff) ↔ (0 < -η * Q.coeff 0) := hflip.mpr hcond
      simp only [hcond, ↓reduceIte] at hih
      simp only [hcond', ↓reduceIte, add_zero]
      obtain ⟨k, hk⟩ := hih
      exact ⟨k, by omega⟩

private lemma signVariations_eq_zero_of_forall_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) :
    l.signVariations = 0 := by
  induction l with
  | nil => exact List.signVariations_nil
  | cons a tl ih =>
    have ha : 0 ≤ a := h a List.mem_cons_self
    have htl : ∀ x ∈ tl, 0 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have htl_first : 0 ≤ tl.firstSign := by
      clear ih a ha h
      induction tl with
      | nil => simp [List.firstSign_nil]
      | cons b rest ih' =>
        by_cases hb : b = 0
        · subst hb
          rw [List.firstSign_zero_cons]
          exact ih' fun x hx ↦ htl x (List.mem_cons_of_mem 0 hx)
        · rw [List.firstSign_cons_of_ne_zero _ hb]
          exact sign_nonneg_iff.mpr (htl b List.mem_cons_self)
    have hsa : 0 ≤ SignType.sign a := sign_nonneg_iff.mpr ha
    have hne : SignType.sign a * tl.firstSign ≠ -1 := by
      rcases h1 : SignType.sign a with _ | _ | _ <;>
        rcases h2 : tl.firstSign with _ | _ | _
      · decide
      · rw [h2] at htl_first; exact absurd htl_first (by decide)
      · decide
      · rw [h1] at hsa; exact absurd hsa (by decide)
      · rw [h1] at hsa; exact absurd hsa (by decide)
      · rw [h1] at hsa; exact absurd hsa (by decide)
      · decide
      · rw [h2] at htl_first; exact absurd htl_first (by decide)
      · decide
    rw [List.signVariations_cons, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne), zero_add, ih htl]

private lemma signVariations_eq_zero_of_forall_nonpos {l : List ℝ} (h : ∀ x ∈ l, x ≤ 0) :
    l.signVariations = 0 := by
  have hmap : (l.map (-·)).signVariations = 0 := by
    apply signVariations_eq_zero_of_forall_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact neg_nonneg.mpr (h y hy)
  have hsign : (l.map (-·)).signVariations = l.signVariations := by
    apply List.signVariations_map_of_sign_eq_neg
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [sign_neg hx, sign_pos (neg_pos.mpr hx)]
    · simp
    · simp [sign_pos hx, sign_neg (neg_lt_zero.mpr hx)]
  omega

private lemma range_add_eq_append (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
      ih, List.append_assoc]

private lemma coeffList_getLast_eq_coeff_zero {Q : ℝ[X]} (hQ : Q ≠ 0) (hne : Q.coeffList ≠ []) :
    Q.coeffList.getLast hne = Q.coeff 0 := by
  have hlast? : Q.coeffList.getLast? = some (Q.coeff 0) := by
    rw [coeffList_of_ne_zero hQ, range_succ_eq_cons_map, List.reverse_cons, List.map_append,
      List.map_singleton, List.getLast?_concat]
  exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast?)

/-- **Descartes' Rule of Signs (exact gap parity)**: for every polynomial `P ∈ ℝ[X]`, the number
of positive real roots `P.roots.countP (0 < ·)` (counted with multiplicity) is at most
`P.signVariations` and differs from `P.signVariations` by an even natural number. -/
theorem even_signVariations_sub_roots_countP_pos (P : ℝ[X]) :
    ∃ k : ℕ, P.roots.countP (0 < ·) + 2 * k = P.signVariations := by
  have hle : P.roots.countP (0 < ·) ≤ P.signVariations := P.roots_countP_pos_le_signVariations
  refine ⟨(P.signVariations - P.roots.countP (0 < ·)) / 2, ?_⟩
  suffices heven : Even (P.signVariations - P.roots.countP (0 < ·)) by
    obtain ⟨r, hr⟩ := heven
    omega
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨m, Q, hQ0, hPeq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hP
  have hQ : Q ≠ 0 := by
    intro hq
    apply hP
    rw [hPeq, hq, mul_zero]
  have hroots : P.roots.countP (0 < ·) = Q.roots.countP (0 < ·) := by
    have hPmul : X ^ m * Q ≠ 0 := hPeq ▸ hP
    rw [hPeq, roots_mul hPmul, roots_X_pow, Multiset.countP_add]
    have hzero : (m • ({0} : Multiset ℝ)).countP (0 < ·) = 0 := by
      clear hPeq hPmul hP hQ hQ0
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [succ_nsmul, Multiset.countP_add, ihm, zero_add, ← Multiset.cons_zero,
          Multiset.countP_cons, Multiset.countP_zero]
        simp
    omega
  have hvar : P.signVariations = Q.signVariations := by
    rw [hPeq, mul_comm, signVariations_mul_X_pow]
  rw [hroots, hvar]
  have hL_ne : Q.coeffList ≠ [] := mt coeffList_eq_nil.mp hQ
  have hL_head : Q.coeffList.head hL_ne = Q.leadingCoeff := head_coeffList Q hL_ne
  have hL_last : Q.coeffList.getLast hL_ne = Q.coeff 0 :=
    coeffList_getLast_eq_coeff_zero hQ hL_ne
  have h1 := even_signVariations_coeffList Q.coeffList hL_ne
    (hL_head ▸ leadingCoeff_ne_zero.mpr hQ) (hL_last ▸ hQ0)
  rw [hL_head, hL_last] at h1
  have hvarQ : Q.signVariations = Q.coeffList.signVariations := by rw [signVariations]
  rw [← hvarQ] at h1
  have h2 := even_roots_countP_pos_of_coeff_zero_ne_zero hQ hQ0
  have hleQ : Q.roots.countP (0 < ·) ≤ Q.signVariations := Q.roots_countP_pos_le_signVariations
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a - b, ?_⟩
  omega

/-- If a real polynomial `P` has `P.signVariations = 1`, then `P` has a unique positive root
(counted with multiplicity). -/
theorem roots_countP_pos_eq_one_of_signVariations_eq_one {P : ℝ[X]} (hv : P.signVariations = 1) :
    P.roots.countP (0 < ·) = 1 := by
  obtain ⟨k, hk⟩ := even_signVariations_sub_roots_countP_pos P
  omega

/-- A real polynomial whose coefficients are nonpositive below degree `k` (with at least one
negative) and nonnegative from degree `k` upward (with at least one positive) has
`signVariations = 1`, and hence a unique positive real root. -/
theorem signVariations_eq_one_of_single_sign_change {P : ℝ[X]} {k : ℕ}
    (hneg : ∀ j < k, P.coeff j ≤ 0) (hex_neg : ∃ j < k, P.coeff j < 0)
    (hpos : ∀ j, k ≤ j → 0 ≤ P.coeff j) (hex_pos : ∃ j, k ≤ j ∧ 0 < P.coeff j) :
    P.signVariations = 1 := by
  have hP : P ≠ 0 := by
    intro h0
    obtain ⟨j, _, hj⟩ := hex_pos
    simp [h0] at hj
  have hk_le : k ≤ P.natDegree + 1 := by
    obtain ⟨j, hkj, hj_pos⟩ := hex_pos
    have hj_le : j ≤ P.natDegree := le_natDegree_of_ne_zero hj_pos.ne'
    omega
  have h1 : 1 ≤ P.roots.countP (0 < ·) := by
    obtain ⟨B, hB⟩ := exists_forall_eval_pos_sign_eq_leadingCoeff hP
    have hlc_pos : 0 < P.leadingCoeff := by
      obtain ⟨j, hj_ge, hj_pos⟩ := hex_pos
      have hj_le : j ≤ P.natDegree := le_natDegree_of_ne_zero hj_pos.ne'
      rcases lt_trichotomy P.leadingCoeff 0 with hlt | heq | hgt
      · exact absurd (hpos P.natDegree (le_trans hj_ge hj_le)) (not_le_of_gt hlt)
      · exact absurd (leadingCoeff_eq_zero.mp heq) hP
      · exact hgt
    have hB_pos : 0 < P.eval (max B 1) := by
      have hsame := hB (max B 1) (le_max_left B 1)
      exact hsame.mpr hlc_pos
    obtain ⟨m, Q, hQ0, hPeq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hP
    have hQ : Q ≠ 0 := fun hq ↦ hP (by rw [hPeq, hq, mul_zero])
    have hm_le : m < k := by
      by_contra hge
      push Not at hge
      obtain ⟨j, hjk, hjneg⟩ := hex_neg
      have hcj : P.coeff j = 0 := by
        rw [hPeq, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
      linarith
    have hQ0_neg : Q.coeff 0 < 0 := by
      have hcm : P.coeff m = Q.coeff 0 := by
        rw [hPeq, coeff_X_pow_mul' Q m m]
        simp
      have hle0 : Q.coeff 0 ≤ 0 := hcm ▸ hneg m hm_le
      exact lt_of_le_of_ne hle0 hQ0
    have hmax_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hQB_pos : 0 < Q.eval (max B 1) := by
      rw [hPeq, eval_mul, eval_pow, eval_X] at hB_pos
      exact (mul_pos_iff_of_pos_left (pow_pos hmax_pos m)).mp hB_pos
    have hQ0_eval : Q.eval 0 < 0 := by rw [← coeff_zero_eq_eval_zero]; exact hQ0_neg
    obtain ⟨r, hr, hreval⟩ := intermediate_value_Ioo hmax_pos.le Q.continuousOn
      (Set.mem_Ioo.mpr ⟨hQ0_eval, hQB_pos⟩)
    dsimp only at hreval
    have hmem : r ∈ P.roots := by
      rw [mem_roots hP, IsRoot.def, hPeq, eval_mul, hreval, mul_zero]
    exact Multiset.countP_pos.mpr ⟨r, hmem, hr.1⟩
  have h2 : P.signVariations ≤ 1 := by
    rw [signVariations, coeffList_of_ne_zero hP]
    have hlen : P.natDegree + 1 = k + (P.natDegree + 1 - k) := by omega
    rw [hlen, range_add_eq_append, List.reverse_append, List.map_append,
      List.signVariations_append]
    have hl1 : (((List.range (P.natDegree + 1 - k)).map (k + ·)).reverse.map
        P.coeff).signVariations = 0 := by
      apply signVariations_eq_zero_of_forall_nonneg
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      rw [List.mem_reverse, List.mem_map] at hj
      obtain ⟨t, _, rfl⟩ := hj
      exact hpos (k + t) (by omega)
    have hl2 : ((List.range k).reverse.map P.coeff).signVariations = 0 := by
      apply signVariations_eq_zero_of_forall_nonpos
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      rw [List.mem_reverse, List.mem_range] at hj
      exact hneg j hj
    rw [hl1, hl2, zero_add, add_zero]
    split_ifs <;> omega
  have hle_root : P.roots.countP (0 < ·) ≤ P.signVariations := P.roots_countP_pos_le_signVariations
  omega

end DescartesParity

end Polynomial
