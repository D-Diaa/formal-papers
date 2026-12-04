module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Power Inequality, Normal Operators, Modulus Powers, and Crawford Number

This module develops operator-theoretic numerical-radius inequalities and the Crawford number on
inner product spaces under standard Lean axioms, extending
`PaperLib.Analysis.InnerProductSpace.NumericalRange` and
`TauCeti.Analysis.InnerProductSpace.Modulus`:

1. **Berger–Pearcy power inequality, operator-product bounds, normal operators, and fractional
   modulus powers**: Pearcy's elementary roots-of-unity proof of Halmos's power inequality
   `w(T ^ n) ≤ w(T) ^ n` on complex seminormed inner product spaces, the general product bound
   `w(T₁ ∘L T₂) ≤ 4 w(T₁) w(T₂)`, normal-operator identities `w(T) = ‖T‖` and
   `w(T ^ n) = w(T) ^ n`, Fuglede normality of commuting products, submultiplicativity
   `w(T₁ ∘L T₂) ≤ w(T₁) w(T₂)` for normal operators, and `‖|A| ^ r‖ = w(|A| ^ r) = ‖A‖ ^ r`.
2. **Crawford number (`ContinuousLinearMap.crawfordNumber`)**: `c(T) = inf {|z| : z ∈ W(T)}`, its
   positivity, scaling, isometric conjugation, adjoint invariance, quadratic and linear coercivity
   bounds, Lax–Milgram invertibility when `0 < c(T)`, vanishing `c(T) = 0` for compact operators
   on infinite-dimensional Hilbert spaces, and `Fin 2` Euclidean sharpness witnesses.

## Main declarations

- `ContinuousLinearMap.numericalRadius_pow_le_of_seminormed`,
  `ContinuousLinearMap.numericalRadius_comp_le_four_mul`
- `IsStarNormal.numericalRadius_eq_norm`, `IsStarNormal.numericalRadius_pow_of_one_le`,
  `IsStarNormal.numericalRadius_pow`, `IsStarNormal.isStarNormal_comp_of_commute`,
  `IsStarNormal.numericalRadius_comp_le`
- `ContinuousLinearMap.norm_rpow_of_nonneg`, `ContinuousLinearMap.norm_rpow_modulus`,
  `ContinuousLinearMap.numericalRadius_rpow_modulus`,
  `ContinuousLinearMap.norm_rpow_modulus_of_nonneg`,
  `ContinuousLinearMap.numericalRadius_rpow_modulus_of_nonneg`,
  `ContinuousLinearMap.numericalRadius_rpow_le_numericalRadius_rpow_modulus`
- `ContinuousLinearMap.crawfordNumber`, `ContinuousLinearMap.crawfordNumber_nonneg`,
  `ContinuousLinearMap.le_crawfordNumber_iff`, `ContinuousLinearMap.crawfordNumber_smul`,
  `ContinuousLinearMap.crawfordNumber_adjoint`,
  `ContinuousLinearMap.crawfordNumber_linearIsometryEquiv_conj`,
  `ContinuousLinearMap.crawfordNumber_mul_norm_sq_le_norm_inner`,
  `ContinuousLinearMap.crawfordNumber_mul_norm_le_norm_apply`,
  `ContinuousLinearMap.isUnit_of_crawfordNumber_pos`, `IsCompactOperator.crawfordNumber_eq_zero`
- `ContinuousLinearMap.exists_opNorm_comp_eq_four_mul_numericalRadius`,
  `ContinuousLinearMap.exists_commute_isStarNormal_numericalRadius_comp_lt`,
  `ContinuousLinearMap.exists_crawfordNumber_pos`
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Berger–Pearcy Power Inequality and Operator-Product Bounds -/

section BergerPearcy

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma numericalRadius_nonneg_seminormed (T : E →L[ℂ] E) : 0 ≤ T.numericalRadius := by
  rw [numericalRadius_def]
  exact Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

private lemma numericalRadius_le_iff_seminormed {T : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c) :
    T.numericalRadius ≤ c ↔ ∀ x : E, ‖x‖ = 1 → ‖⟪x, T x⟫_ℂ‖ ≤ c := by
  rw [numericalRadius_def]
  refine ⟨fun h x hx ↦ le_trans ?_ h, fun h ↦ Real.sSup_le ?_ hc⟩
  · exact le_csSup T.bddAbove_norm_image_numericalRange
      ⟨_, T.inner_apply_self_mem_numericalRange hx, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    exact h x hx

private lemma norm_inner_apply_self_le_numericalRadius_seminormed (T : E →L[ℂ] E) (y : E) :
    ‖⟪y, T y⟫_ℂ‖ ≤ T.numericalRadius * ‖y‖ ^ 2 := by
  by_cases hy : ‖y‖ = 0
  · exact (norm_inner_le_norm y (T y)).trans (by simp [hy])
  · set u : E := ((‖y‖ : ℂ)⁻¹) • y
    have hyC : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hy
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hy]
    have hy_eq : (‖y‖ : ℂ) • u = y := by rw [smul_smul, mul_inv_cancel₀ hyC, one_smul]
    have hle : ‖⟪u, T u⟫_ℂ‖ ≤ T.numericalRadius :=
      (numericalRadius_le_iff_seminormed (numericalRadius_nonneg_seminormed T)).mp le_rfl u hu
    have hquad : ⟪y, T y⟫_ℂ = ((‖y‖ : ℂ) ^ 2) * ⟪u, T u⟫_ℂ := by
      conv_lhs => rw [← hy_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
    rw [hquad, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      mul_comm (‖y‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)

private lemma re_inner_one_sub_pow_nonneg_of_numericalRadius_le_one {B : E →L[ℂ] E}
    (hB : B.numericalRadius ≤ 1) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    0 ≤ Complex.re ⟪x, ((1 : E →L[ℂ] E) - B ^ n) x⟫_ℂ := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set ζ₀ : ℂ := Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ₀ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn0]
    rw [hexp, Complex.exp_two_pi_mul_I]
  have hgeom : ∀ m ∈ Finset.range n,
      (∑ k ∈ Finset.range n, (ζ₀ ^ k) ^ m) = if m = 0 then (n : ℂ) else 0 := by
    intro m hm
    have hlt : m < n := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      simp_rw [show ∀ k : ℕ, (ζ₀ ^ k) ^ m = (ζ₀ ^ m) ^ k from fun k ↦ by
        rw [← pow_mul, mul_comm, pow_mul]]
      have hne1 : ζ₀ ^ m ≠ 1 := by
        intro h1
        rw [← Complex.exp_nat_mul] at h1
        obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hj' : ((m : ℝ) / (n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            (j : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast at hj ⊢; linear_combination hj
        have hdiv : ((m : ℝ) / (n : ℝ) : ℝ) = (j : ℝ) :=
          by exact_mod_cast mul_right_cancel₀ h2pi hj'
        have hmul : (m : ℝ) = (j : ℝ) * (n : ℝ) :=
          (div_eq_iff (Nat.cast_ne_zero.mpr hn0)).mp hdiv
        have hint : (m : ℤ) = j * (n : ℤ) := by exact_mod_cast hmul
        have hm_pos : (0 : ℤ) < m := by omega
        have hm_lt : (m : ℤ) < 1 * (n : ℤ) := by simpa using Int.ofNat_lt.mpr hlt
        have hj_pos : 0 < j := by nlinarith
        have hj_lt : j < 1 := by nlinarith
        omega
      rw [geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow, sub_self, zero_div]
  set y : ℕ → E := fun k ↦ ∑ m ∈ Finset.range n, ((ζ₀ ^ k) ^ m) • ((B ^ m) x)
  have hsum_y : ∑ k ∈ Finset.range n, y k = (n : ℂ) • x := by
    simp only [y]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hgeom m hm]]
    simp [ite_smul, hn0]
  have htele : ∀ k : ℕ, y k - (ζ₀ ^ k) • B (y k) = ((1 : E →L[ℂ] E) - B ^ n) x := by
    intro k
    let f : ℕ → E := fun m ↦ ((ζ₀ ^ k) ^ m) • ((B ^ m) x)
    have h1 : (ζ₀ ^ k) • B (y k) = ∑ m ∈ Finset.range n, f (m + 1) := by
      simp only [y, f, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul, ← pow_succ', show B ((B ^ m) x) = (B ^ (m + 1)) x by rw [pow_succ']; rfl]
    have hkn : (ζ₀ ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    change (∑ m ∈ Finset.range n, f m) - (ζ₀ ^ k) • B (y k) = _
    rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub' f n]
    simp [f, hkn]
  have hre_sum : (n : ℝ) * Complex.re ⟪x, ((1 : E →L[ℂ] E) - B ^ n) x⟫_ℂ =
      ∑ k ∈ Finset.range n, Complex.re ⟪y k, y k - (ζ₀ ^ k) • B (y k)⟫_ℂ := by
    have hin : ⟪(n : ℂ) • x, ((1 : E →L[ℂ] E) - B ^ n) x⟫_ℂ =
        ∑ k ∈ Finset.range n, ⟪y k, y k - (ζ₀ ^ k) • B (y k)⟫_ℂ := by
      rw [← hsum_y, sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [htele k]
    have hlhs : Complex.re ⟪(n : ℂ) • x, ((1 : E →L[ℂ] E) - B ^ n) x⟫_ℂ =
        (n : ℝ) * Complex.re ⟪x, ((1 : E →L[ℂ] E) - B ^ n) x⟫_ℂ := by
      rw [inner_smul_left]; simp [Complex.mul_re]
    rw [← hlhs, hin]
    exact Complex.re_sum _ _
  have hterm_nn : ∀ k ∈ Finset.range n,
      0 ≤ Complex.re ⟪y k, y k - (ζ₀ ^ k) • B (y k)⟫_ℂ := by
    intro k _
    rw [inner_sub_right, inner_smul_right, Complex.sub_re,
      show Complex.re ⟪y k, y k⟫_ℂ = ‖y k‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (y k)]
    have hle : Complex.re ((ζ₀ ^ k) * ⟪y k, B (y k)⟫_ℂ) ≤ ‖y k‖ ^ 2 :=
      calc Complex.re ((ζ₀ ^ k) * ⟪y k, B (y k)⟫_ℂ)
          ≤ ‖(ζ₀ ^ k) * ⟪y k, B (y k)⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖⟪y k, B (y k)⟫_ℂ‖ := by rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
        _ ≤ B.numericalRadius * ‖y k‖ ^ 2 :=
            norm_inner_apply_self_le_numericalRadius_seminormed B (y k)
        _ ≤ 1 * ‖y k‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        _ = ‖y k‖ ^ 2 := one_mul _
    linarith
  exact nonneg_of_mul_nonneg_right (hre_sum ▸ Finset.sum_nonneg hterm_nn) hnR

private lemma norm_inner_pow_le_one_of_numericalRadius_le_one {S : E →L[ℂ] E}
    (hS : S.numericalRadius ≤ 1) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : ‖x‖ = 1) :
    ‖⟪x, (S ^ n) x⟫_ℂ‖ ≤ 1 := by
  set z : ℂ := ⟪x, (S ^ n) x⟫_ℂ
  by_cases hz : z = 0
  · simp [hz]
  · have hn0 : n ≠ 0 := by omega
    set u : ℂ := (‖z‖ : ℂ) / z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hz)]
    set ζ : ℂ := Complex.exp (((Complex.arg u / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hζ_pow : ζ ^ n = u := by
      rw [← Complex.exp_nat_mul]
      have hexp : (n : ℂ) * (((Complex.arg u / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          (Complex.arg u : ℂ) * Complex.I := by
        push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn0]
      rw [hexp]
      have harg := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu_norm, Complex.ofReal_one, one_mul] at harg
    have hB : (ζ • S).numericalRadius ≤ 1 := by
      rw [numericalRadius_le_iff_seminormed zero_le_one]
      intro v hv
      rw [smul_apply, inner_smul_right, norm_mul, hζ_norm, one_mul]
      exact (numericalRadius_le_iff_seminormed zero_le_one).mp hS v hv
    have hre := re_inner_one_sub_pow_nonneg_of_numericalRadius_le_one hB hn x
    rw [smul_pow, hζ_pow, sub_apply, one_apply_eq_self, smul_apply, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
      div_mul_cancel₀ _ hz, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith

/-- **Berger–Pearcy power inequality**: for every bounded linear operator `T : E →L[ℂ] E` on a
complex seminormed inner product space and every `n : ℕ`,
`(T ^ n).numericalRadius ≤ T.numericalRadius ^ n`. -/
theorem numericalRadius_pow_le_of_seminormed (T : E →L[ℂ] E) (n : ℕ) :
    (T ^ n).numericalRadius ≤ T.numericalRadius ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pow_zero, pow_zero, numericalRadius_le_iff_seminormed zero_le_one]
    intro x hx
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, norm_one]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [numericalRadius_le_iff_seminormed (pow_nonneg (numericalRadius_nonneg_seminormed T) n)]
    intro x hx
    refine ge_of_tendsto
      (by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := T.numericalRadius)).add
            tendsto_one_div_add_atTop_nhds_zero_nat).pow n)
      (Eventually.of_forall fun m ↦ ?_)
    set r : ℝ := T.numericalRadius + 1 / ((m : ℝ) + 1)
    have hr_pos : 0 < r :=
      add_pos_of_nonneg_of_pos (numericalRadius_nonneg_seminormed T) (by positivity)
    set S : E →L[ℂ] E := ((r : ℂ)⁻¹) • T
    have hS : S.numericalRadius ≤ 1 := by
      rw [numericalRadius_le_iff_seminormed zero_le_one]
      intro v hv
      rw [smul_apply, inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      have hv_le : ‖⟪v, T v⟫_ℂ‖ ≤ r :=
        ((numericalRadius_le_iff_seminormed (numericalRadius_nonneg_seminormed T)).mp le_rfl v
          hv).trans (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
    have hpow := norm_inner_pow_le_one_of_numericalRadius_le_one hS hn hx
    rw [smul_pow, smul_apply, inner_smul_right, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr_pos, inv_pow] at hpow
    exact ((inv_mul_le_iff₀ (pow_pos hr_pos n)).mp hpow).trans_eq (mul_one _)

end BergerPearcy

/-- On a complex normed inner product space, the numerical radius of a composition satisfies the
sharp bound `(T₁ ∘L T₂).numericalRadius ≤ 4 * T₁.numericalRadius * T₂.numericalRadius`. -/
theorem numericalRadius_comp_le_four_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T₁ T₂ : E →L[ℂ] E) :
    (T₁ ∘L T₂).numericalRadius ≤ 4 * T₁.numericalRadius * T₂.numericalRadius :=
  calc (T₁ ∘L T₂).numericalRadius
      ≤ ‖T₁ ∘L T₂‖ := (T₁ ∘L T₂).numericalRadius_le_opNorm
    _ ≤ ‖T₁‖ * ‖T₂‖ := opNorm_comp_le T₁ T₂
    _ ≤ (2 * T₁.numericalRadius) * (2 * T₂.numericalRadius) :=
        mul_le_mul T₁.opNorm_le_two_mul_numericalRadius T₂.opNorm_le_two_mul_numericalRadius
          (opNorm_nonneg T₂) (mul_nonneg zero_le_two T₁.numericalRadius_nonneg)
    _ = 4 * T₁.numericalRadius * T₂.numericalRadius := by ring

end ContinuousLinearMap

/-! ### Normal Operator Numerical Radius Identities -/

namespace IsStarNormal

section NormalNumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every normal bounded operator `T` on a complete complex Hilbert space satisfies
`T.numericalRadius = ‖T‖`. -/
theorem numericalRadius_eq_norm (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  have hsr : (spectralRadius ℂ T).toReal = ‖T‖ := by
    rw [IsStarNormal.spectralRadius_eq_nnNorm T, ENNReal.coe_toReal, coe_nnNorm]
  exact hsr ▸ T.toReal_spectralRadius_le_numericalRadius

/-- For a normal operator `T` and `1 ≤ n`, `(T ^ n).numericalRadius = T.numericalRadius ^ n`. -/
theorem numericalRadius_pow_of_one_le (T : H →L[ℂ] H) [IsStarNormal T] {n : ℕ} (hn : 1 ≤ n) :
    (T ^ n).numericalRadius = T.numericalRadius ^ n := by
  refine le_antisymm (T.numericalRadius_pow_le_of_seminormed n) ?_
  rw [numericalRadius_eq_norm (T ^ n), numericalRadius_eq_norm T]
  have hle : (‖T‖₊ : ℝ≥0∞) ^ n ≤ (‖T ^ n‖₊ : ℝ≥0∞) := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm T, ← IsStarNormal.spectralRadius_eq_nnNorm (T ^ n)]
    exact spectrum.spectralRadius_pow_le T n (by omega)
  rw [← ENNReal.coe_pow, ENNReal.coe_le_coe] at hle
  exact_mod_cast hle

/-- On a nontrivial complete complex Hilbert space, every normal operator `T` satisfies
`(T ^ n).numericalRadius = T.numericalRadius ^ n` for all `n : ℕ`. -/
theorem numericalRadius_pow [Nontrivial H] (T : H →L[ℂ] H) [IsStarNormal T] (n : ℕ) :
    (T ^ n).numericalRadius = T.numericalRadius ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact numericalRadius_pow_of_one_le T (Nat.one_le_iff_ne_zero.mpr hn0)

/-- By Fuglede's theorem, the composition of two commuting normal operators on a complete complex
Hilbert space is normal. -/
theorem isStarNormal_comp_of_commute {T₁ T₂ : H →L[ℂ] H}
    [h₁ : IsStarNormal T₁] [h₂ : IsStarNormal T₂] (hcomm : Commute T₁ T₂) :
    IsStarNormal (T₁ ∘L T₂) := by
  change IsStarNormal (T₁ * T₂)
  have h12s : Commute T₁ (star T₂) := h₂.commute_star_right hcomm
  have h1s2 : Commute (star T₁) T₂ := h₁.commute_star_left hcomm
  refine ⟨?_⟩
  rw [Commute, SemiconjBy]
  calc star (T₁ * T₂) * (T₁ * T₂)
      = star T₂ * (star T₁ * T₁) * T₂ := by simp only [star_mul, mul_assoc]
    _ = star T₂ * (T₁ * star T₁) * T₂ := by rw [star_comm_self' T₁]
    _ = (star T₂ * T₁) * (star T₁ * T₂) := by simp only [mul_assoc]
    _ = (T₁ * star T₂) * (T₂ * star T₁) := by rw [h12s.symm.eq, h1s2.eq]
    _ = T₁ * (star T₂ * T₂) * star T₁ := by simp only [mul_assoc]
    _ = T₁ * (T₂ * star T₂) * star T₁ := by rw [star_comm_self' T₂]
    _ = (T₁ * T₂) * (star T₂ * star T₁) := by simp only [mul_assoc]
    _ = (T₁ * T₂) * star (T₁ * T₂) := by rw [star_mul]

/-- The numerical radius is submultiplicative on normal operators:
`(T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius`. -/
theorem numericalRadius_comp_le (T₁ T₂ : H →L[ℂ] H) [IsStarNormal T₁] [IsStarNormal T₂] :
    (T₁ ∘L T₂).numericalRadius ≤ T₁.numericalRadius * T₂.numericalRadius := by
  rw [numericalRadius_eq_norm T₁, numericalRadius_eq_norm T₂]
  exact (T₁ ∘L T₂).numericalRadius_le_opNorm.trans (T₁.opNorm_comp_le T₂)

end NormalNumericalRadius

end IsStarNormal

namespace ContinuousLinearMap

/-! ### Fractional Powers of Positive Operators and Modulus over `RCLike` -/

section RpowModulus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- For any positive operator `B : H →L[𝕜] H` (`0 ≤ B`) on a complete Hilbert space over `RCLike 𝕜`
and `0 < r`, `‖CFC.rpow B r‖ = ‖B‖ ^ r`. -/
theorem norm_rpow_of_nonneg {B : H →L[𝕜] H} (hB : 0 ≤ B) {r : ℝ} (hr : 0 < r) :
    ‖CFC.rpow B r‖ = ‖B‖ ^ r := by
  have hrcfc := restrictScalars_cfc (fun x : ℝ ↦ x ^ r) B
  let := InnerProductSpace.rclikeToReal 𝕜 H
  let Φ := restrictScalarsStarAlgHom 𝕜 H
  have hiso := isometry_restrictScalarsStarAlgHom 𝕜 H
  have hnormΦ : ∀ S : H →L[𝕜] H, ‖Φ S‖ = ‖S‖ :=
    fun S ↦ hiso.norm_map_of_map_zero (map_zero Φ) S
  have hΦB : 0 ≤ Φ B := map_nonneg Φ hB
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hB, ← hnormΦ (cfc (fun x : ℝ ↦ x ^ r) B),
    restrictScalarsStarAlgHom_apply, hrcfc, ← restrictScalarsStarAlgHom_apply,
    ← CFC.rpow_eq_cfc_real hΦB, CFC.norm_rpow (Φ B) hr hΦB, hnormΦ B]

/-- For every bounded operator `A : H →L[𝕜] H` on a complete Hilbert space over `RCLike 𝕜` and
`0 < r`, `‖CFC.rpow A.modulus r‖ = ‖A‖ ^ r`. -/
theorem norm_rpow_modulus (A : H →L[𝕜] H) {r : ℝ} (hr : 0 < r) :
    ‖CFC.rpow A.modulus r‖ = ‖A‖ ^ r := by
  rw [norm_rpow_of_nonneg A.modulus_nonneg hr, norm_modulus]

/-- For every bounded operator `A : H →L[𝕜] H` on a complete Hilbert space over `RCLike 𝕜` and
`0 < r`, `(CFC.rpow A.modulus r).numericalRadius = ‖A‖ ^ r`. -/
theorem numericalRadius_rpow_modulus (A : H →L[𝕜] H) {r : ℝ} (hr : 0 < r) :
    (CFC.rpow A.modulus r).numericalRadius = ‖A‖ ^ r := by
  have hsa : IsSelfAdjoint (CFC.rpow A.modulus r) :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := A.modulus) (y := r))).isSelfAdjoint
  rw [hsa.numericalRadius_eq_opNorm, norm_rpow_modulus A hr]

/-- On a nontrivial complete Hilbert space over `RCLike 𝕜`, `‖CFC.rpow A.modulus r‖ = ‖A‖ ^ r` for
all `0 ≤ r`. -/
theorem norm_rpow_modulus_of_nonneg [Nontrivial H] (A : H →L[𝕜] H) {r : ℝ} (hr : 0 ≤ r) :
    ‖CFC.rpow A.modulus r‖ = ‖A‖ ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [CFC.rpow_eq_pow, CFC.rpow_zero A.modulus A.modulus_nonneg, Real.rpow_zero, norm_one]
  · exact norm_rpow_modulus A hpos

/-- On a nontrivial complete Hilbert space over `RCLike 𝕜`,
`(CFC.rpow A.modulus r).numericalRadius = ‖A‖ ^ r` for all `0 ≤ r`. -/
theorem numericalRadius_rpow_modulus_of_nonneg [Nontrivial H] (A : H →L[𝕜] H) {r : ℝ}
    (hr : 0 ≤ r) :
    (CFC.rpow A.modulus r).numericalRadius = ‖A‖ ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [CFC.rpow_eq_pow, CFC.rpow_zero A.modulus A.modulus_nonneg, Real.rpow_zero,
      numericalRadius_one]
  · exact numericalRadius_rpow_modulus A hpos

/-- Power comparison with the modulus: for `0 < r`,
`A.numericalRadius ^ r ≤ (CFC.rpow A.modulus r).numericalRadius`. -/
theorem numericalRadius_rpow_le_numericalRadius_rpow_modulus (A : H →L[𝕜] H) {r : ℝ} (hr : 0 < r) :
    A.numericalRadius ^ r ≤ (CFC.rpow A.modulus r).numericalRadius := by
  rw [numericalRadius_rpow_modulus A hr]
  exact Real.rpow_le_rpow A.numericalRadius_nonneg A.numericalRadius_le_opNorm hr.le

end RpowModulus

/-! ### Crawford Number -/

section CrawfordSeminormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The *Crawford number* of `T : E →L[𝕜] E` on a seminormed inner product space, defined as
`sInf (norm '' T.numericalRange)` (which equals `0` when the unit sphere of `E` is empty). -/
noncomputable def crawfordNumber (T : E →L[𝕜] E) : ℝ :=
  sInf (norm '' T.numericalRange)

/-- Explicit `sInf` formula for `ContinuousLinearMap.crawfordNumber`. -/
lemma crawfordNumber_def (T : E →L[𝕜] E) :
    T.crawfordNumber = sInf (norm '' T.numericalRange) := by rfl

/-- The set of norms of elements in `T.numericalRange` is bounded below by `0`. -/
lemma bddBelow_norm_image_numericalRange (T : E →L[𝕜] E) :
    BddBelow (norm '' T.numericalRange) :=
  ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z⟩

/-- The Crawford number of any continuous linear operator is nonnegative. -/
theorem crawfordNumber_nonneg (T : E →L[𝕜] E) : 0 ≤ T.crawfordNumber :=
  Real.sInf_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- On a subsingleton seminormed inner product space, `T.crawfordNumber = 0`. -/
lemma crawfordNumber_eq_zero_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) :
    T.crawfordNumber = 0 := by
  rw [crawfordNumber_def, T.numericalRange_eq_empty_of_subsingleton, Set.image_empty,
    Real.sInf_empty]

/-- Every element `z ∈ T.numericalRange` satisfies `T.crawfordNumber ≤ ‖z‖`. -/
lemma crawfordNumber_le_norm_of_mem_numericalRange {T : E →L[𝕜] E} {z : 𝕜}
    (hz : z ∈ T.numericalRange) : T.crawfordNumber ≤ ‖z‖ :=
  csInf_le T.bddBelow_norm_image_numericalRange ⟨z, hz, rfl⟩

/-- If `0 ∈ T.numericalRange`, then `T.crawfordNumber = 0`. -/
lemma crawfordNumber_eq_zero_of_zero_mem_numericalRange {T : E →L[𝕜] E}
    (h0 : (0 : 𝕜) ∈ T.numericalRange) : T.crawfordNumber = 0 :=
  le_antisymm ((crawfordNumber_le_norm_of_mem_numericalRange h0).trans_eq norm_zero)
    T.crawfordNumber_nonneg

/-- For every unit vector `x : E`, `T.crawfordNumber ≤ ‖⟪x, T x⟫_𝕜‖`. -/
lemma crawfordNumber_le_norm_inner_apply_self (T : E →L[𝕜] E) {x : E} (hx : ‖x‖ = 1) :
    T.crawfordNumber ≤ ‖⟪x, T x⟫_𝕜‖ :=
  crawfordNumber_le_norm_of_mem_numericalRange (T.inner_apply_self_mem_numericalRange hx)

/-- Quadratic lower bound: `T.crawfordNumber * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫_𝕜‖` for all `x : E`. -/
theorem crawfordNumber_mul_norm_sq_le_norm_inner (T : E →L[𝕜] E) (x : E) :
    T.crawfordNumber * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫_𝕜‖ := by
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · set u : E := ((‖x‖ : 𝕜)⁻¹) • x
    have hxK : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx]
    have hx_eq : (‖x‖ : 𝕜) • u = x := by rw [smul_smul, mul_inv_cancel₀ hxK, one_smul]
    have hquad : ⟪x, T x⟫_𝕜 = ((‖x‖ : 𝕜) ^ 2) * ⟪u, T u⟫_𝕜 := by
      conv_lhs => rw [← hx_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]; ring
    rw [hquad, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm, mul_comm (‖x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (T.crawfordNumber_le_norm_inner_apply_self hu) (sq_nonneg ‖x‖)

/-- Pointwise coercivity: `T.crawfordNumber * ‖x‖ ≤ ‖T x‖` for all `x : E`. -/
theorem crawfordNumber_mul_norm_le_norm_apply (T : E →L[𝕜] E) (x : E) :
    T.crawfordNumber * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have h1 := (T.crawfordNumber_mul_norm_sq_le_norm_inner x).trans (norm_inner_le_norm x (T x))
    exact le_of_mul_le_mul_right (a := ‖x‖) (by linarith [sq ‖x‖]) hx_pos

/-- The Crawford number never exceeds the numerical radius:
`T.crawfordNumber ≤ T.numericalRadius`. -/
theorem crawfordNumber_le_numericalRadius (T : E →L[𝕜] E) :
    T.crawfordNumber ≤ T.numericalRadius := by
  rw [crawfordNumber_def, numericalRadius_def]
  rcases (norm '' T.numericalRange).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨r, hr⟩ := hne
    exact (csInf_le T.bddBelow_norm_image_numericalRange hr).trans
      (le_csSup T.bddAbove_norm_image_numericalRange hr)

/-- The Crawford number never exceeds the operator norm: `T.crawfordNumber ≤ ‖T‖`. -/
theorem crawfordNumber_le_opNorm (T : E →L[𝕜] E) : T.crawfordNumber ≤ ‖T‖ := by
  refine T.crawfordNumber_le_numericalRadius.trans ?_
  rw [numericalRadius_def]
  exact Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_numericalRange hz)
    (opNorm_nonneg T)

/-- The zero operator has Crawford number `0`. -/
@[simp] theorem crawfordNumber_zero : (0 : E →L[𝕜] E).crawfordNumber = 0 :=
  le_antisymm ((crawfordNumber_le_opNorm 0).trans (by simp)) (crawfordNumber_nonneg 0)

/-- Absolute homogeneity of the Crawford number:
`(c • T).crawfordNumber = ‖c‖ * T.crawfordNumber`. -/
theorem crawfordNumber_smul (c : 𝕜) (T : E →L[𝕜] E) :
    (c • T).crawfordNumber = ‖c‖ * T.crawfordNumber := by
  rcases T.numericalRange.eq_empty_or_nonempty with hemp | hne
  · rw [crawfordNumber_def, crawfordNumber_def, numericalRange_smul, hemp, Set.image_empty,
      Set.image_empty, Real.sInf_empty, mul_zero]
  · by_cases hc : c = 0
    · simp [hc]
    · have hmul_le : ∀ (a : 𝕜) (S : E →L[𝕜] E), S.numericalRange.Nonempty →
          ‖a‖ * S.crawfordNumber ≤ (a • S).crawfordNumber := by
        intro a S hSne
        rw [crawfordNumber_def (a • S), numericalRange_smul]
        refine le_csInf ((hSne.image (a * ·)).image norm) ?_
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (crawfordNumber_le_norm_of_mem_numericalRange hz)
          (norm_nonneg a)
      refine le_antisymm ?_ (hmul_le c T hne)
      have hinv := hmul_le c⁻¹ (c • T) (by rw [numericalRange_smul]; exact hne.image _)
      rw [inv_smul_smul₀ hc, norm_inv] at hinv
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation preserves the Crawford number. -/
@[simp] theorem crawfordNumber_neg (T : E →L[𝕜] E) :
    (-T).crawfordNumber = T.crawfordNumber := by
  rw [← neg_one_smul 𝕜 T, crawfordNumber_smul, norm_neg, norm_one, one_mul]

/-- Conjugating `T : E →L[𝕜] E` by `U : F ≃ₗᵢ[𝕜] E` preserves `crawfordNumber`. -/
@[simp] theorem crawfordNumber_toContinuousLinearEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    (((U.toContinuousLinearEquiv.symm : E →L[𝕜] F) ∘L T ∘L
      (U : F →L[𝕜] E))).crawfordNumber = T.crawfordNumber := by
  rw [crawfordNumber_def, numericalRange_toContinuousLinearEquiv_conj, ← crawfordNumber_def]

/-- Conjugating `T : E →L[𝕜] E` by `U : F ≃ₗᵢ[𝕜] E` preserves `crawfordNumber`. -/
theorem crawfordNumber_linearIsometryEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    ((U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)).crawfordNumber = T.crawfordNumber := by
  simp

end CrawfordSeminormed

section CrawfordNormed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a nontrivial normed inner product space, `c ≤ T.crawfordNumber` iff `c ≤ ‖⟪x, T x⟫_𝕜‖` for
every unit vector `x`. -/
theorem le_crawfordNumber_iff [Nontrivial E] {T : E →L[𝕜] E} {c : ℝ} :
    c ≤ T.crawfordNumber ↔ ∀ x : E, ‖x‖ = 1 → c ≤ ‖⟪x, T x⟫_𝕜‖ := by
  refine ⟨fun h x hx ↦ h.trans (T.crawfordNumber_le_norm_inner_apply_self hx), fun h ↦ ?_⟩
  rw [crawfordNumber_def]
  refine le_csInf (T.numericalRange_nonempty.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact h x hx

/-- On a nontrivial normed inner product space, `(1 : E →L[𝕜] E).crawfordNumber = 1`. -/
@[simp] theorem crawfordNumber_one [Nontrivial E] : (1 : E →L[𝕜] E).crawfordNumber = 1 := by
  rw [crawfordNumber_def, numericalRange_one, Set.image_singleton, norm_one, csInf_singleton]

/-- On a nontrivial normed inner product space,
`(ContinuousLinearMap.id 𝕜 E).crawfordNumber = 1`. -/
@[simp] theorem crawfordNumber_id [Nontrivial E] :
    (ContinuousLinearMap.id 𝕜 E).crawfordNumber = 1 := crawfordNumber_one

/-- Taking the Hilbert-space adjoint preserves the Crawford number. -/
@[simp] theorem crawfordNumber_adjoint [CompleteSpace E] (T : E →L[𝕜] E) :
    T.adjoint.crawfordNumber = T.crawfordNumber := by
  rw [crawfordNumber_def, numericalRange_adjoint, Set.image_image]
  simp only [norm_star, ← crawfordNumber_def]

/-- **Lax–Milgram invertibility via the Crawford number**: on a complete Hilbert space, any bounded
operator `T` with `0 < T.crawfordNumber` is an invertible unit in `E →L[𝕜] E`. -/
theorem isUnit_of_crawfordNumber_pos [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : 0 < T.crawfordNumber) : IsUnit T :=
  isUnit_of_forall_le_norm_inner_map T (c := ⟨T.crawfordNumber, hT.le⟩) hT fun x ↦ by
    rw [norm_inner_symm]
    exact (mul_comm (‖x‖ ^ 2) T.crawfordNumber).trans_le
      (T.crawfordNumber_mul_norm_sq_le_norm_inner x)

end CrawfordNormed

end ContinuousLinearMap

namespace IsCompactOperator

/-- Every compact operator on an infinite-dimensional complete Hilbert space has Crawford number
`0`. -/
theorem crawfordNumber_eq_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) (hinf : ¬ FiniteDimensional 𝕜 E) : T.crawfordNumber = 0 := by
  by_contra hne
  have hpos : 0 < T.crawfordNumber := lt_of_le_of_ne T.crawfordNumber_nonneg (Ne.symm hne)
  obtain ⟨u, rfl⟩ := T.isUnit_of_crawfordNumber_pos hpos
  have hid_comp : ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ∘L (u : E →L[𝕜] E) =
      ContinuousLinearMap.id 𝕜 E := by
    rw [← ContinuousLinearMap.mul_def, u.inv_mul, ContinuousLinearMap.one_def]
  have hc_id : IsCompactOperator (ContinuousLinearMap.id 𝕜 E) :=
    hid_comp ▸ hT.clm_comp ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E)
  exact hinf ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).mp hc_id)

end IsCompactOperator

namespace ContinuousLinearMap

/-! ### Sharpness and Strict-Inequality Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Sharpness witness for `numericalRadius_comp_le_four_mul` on `EuclideanSpace ℂ (Fin 2)`:
`jordanShiftFinTwo` and its adjoint satisfy
`0 < (jordanShiftFinTwo ∘L jordanShiftFinTwo†).numericalRadius` and attain exact equality
`(jordanShiftFinTwo ∘L jordanShiftFinTwo†).numericalRadius =
  4 * jordanShiftFinTwo.numericalRadius * (jordanShiftFinTwo†).numericalRadius`. -/
theorem exists_opNorm_comp_eq_four_mul_numericalRadius :
    ∃ T₁ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 < (T₁ ∘L T₂).numericalRadius ∧
        (T₁ ∘L T₂).numericalRadius = 4 * T₁.numericalRadius * T₂.numericalRadius := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have hcomp : jordanShiftFinTwo ∘L jordanShiftFinTwo† = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.rankOne_comp_rankOne]
    have he₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; simp
    rw [he₁, one_smul]
  refine ⟨jordanShiftFinTwo, jordanShiftFinTwo†, ?_, ?_⟩
  · rw [hcomp, numericalRadius_rankOne, horth.1 0, inner_self_eq_norm_sq_to_K, horth.1 0]
    norm_num
  · rw [hcomp, numericalRadius_rankOne, numericalRadius_adjoint, numericalRadius_jordanShiftFinTwo,
      horth.1 0, inner_self_eq_norm_sq_to_K, horth.1 0]
    norm_num

/-- Strict-inequality witness for `IsStarNormal.numericalRadius_comp_le` on
`EuclideanSpace ℂ (Fin 2)`: two orthogonal rank-one projections commute, are normal, and satisfy
`(T₁ ∘L T₂).numericalRadius = 0 < 1 = T₁.numericalRadius * T₂.numericalRadius`. -/
theorem exists_commute_isStarNormal_numericalRadius_comp_lt :
    ∃ (T₁ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsStarNormal T₁ ∧ IsStarNormal T₂ ∧ Commute T₁ T₂ ∧
        (T₁ ∘L T₂).numericalRadius < T₁.numericalRadius * T₂.numericalRadius := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ := InnerProductSpace.rankOne ℂ e₁ e₁
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h01 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have hP01 : P₀ ∘L P₁ = 0 := by simp [P₀, P₁, InnerProductSpace.rankOne_comp_rankOne, h10]
  have hP10 : P₁ ∘L P₀ = 0 := by simp [P₀, P₁, InnerProductSpace.rankOne_comp_rankOne, h01]
  have hcomm : Commute P₀ P₁ := by rw [Commute, SemiconjBy, mul_def, mul_def, hP01, hP10]
  have hsa0 : IsSelfAdjoint P₀ := by
    rw [isSelfAdjoint_iff']; exact InnerProductSpace.adjoint_rankOne e₀ e₀
  have hsa1 : IsSelfAdjoint P₁ := by
    rw [isSelfAdjoint_iff']; exact InnerProductSpace.adjoint_rankOne e₁ e₁
  refine ⟨P₀, P₁, hsa0.isStarNormal, hsa1.isStarNormal, hcomm, ?_⟩
  rw [hP01, numericalRadius_zero, numericalRadius_rankOne, numericalRadius_rankOne,
    horth.1 0, horth.1 1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    horth.1 0, horth.1 1]
  norm_num

/-- Positive Crawford number witness on `EuclideanSpace ℂ (Fin 2)`: `(2 : ℂ) • 1` has
`crawfordNumber = 2 > 0` and is a unit. -/
theorem exists_crawfordNumber_pos :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 < T.crawfordNumber ∧ IsUnit T := by
  refine ⟨(2 : ℂ) • 1, ?_, ?_⟩
  · rw [crawfordNumber_smul, crawfordNumber_one]; norm_num
  · refine isUnit_of_crawfordNumber_pos ?_
    rw [crawfordNumber_smul, crawfordNumber_one]; norm_num

end Witnesses

end ContinuousLinearMap
