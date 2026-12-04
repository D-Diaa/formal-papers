module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative JOW and Coordinate Stability of Scalar Rademacher Moments

This module establishes the exact sixth scalar Rademacher moment identity, the
Jendrej--Oleszkiewicz--Wojtaszczyk `L^1` variance stability theorem with the sharp constant
`C_0 = (7 + √17) / 2`, and quantitative coordinate stability for scalar Rademacher `p`-th moments
`R_p(a) = (𝔼_ε |∑ i, ε_i a_i|^p)^(1/p)` across all exponents `1 ≤ p < 2` and `p > 2`.
Uniform diagonal stability for `p ≥ 3` is proved in the companion module
`PaperLib.Analysis.BanachLocalTheory.RademacherDiagonalStability`.

## Main declarations

- `TauCeti.expect_sum_units_smul_pow_six`: exact sixth scalar Rademacher moment identity
  `𝔼_ε (∑ i, ε_i a_i)^6 = 15 s_2^3 - 30 s_2 s_4 + 16 s_6`.
- `TauCeti.jowConstant`: the Jendrej--Oleszkiewicz--Wojtaszczyk constant `(7 + √17) / 2`.
- `TauCeti.one_sub_sum_pow_four_le_jowConstant_mul_var_abs_rademacher`,
  `TauCeti.jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance`, and
  `TauCeti.exists_jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance`: quantitative `L^1`
  variance stability `1 - ∑ i, a_i^4 ≤ ((7 + √17) / 2) * (1 - R_1(a)^2)` and
  `∑_{i ≠ k} a_i^2 ≤ ((7 + √17) / 2) * (1 - R_1(a)^2)` for `|a_k| = max_i |a_i|`.
- `TauCeti.rademacherCoordStabilityConst`, `TauCeti.rademacherMoment_le_one_sub_coord_of_lt_two`,
  `TauCeti.rademacherMoment_rpow_le_one_sub_coord_of_lt_two`,
  `TauCeti.one_add_coord_le_rademacherMoment_of_two_lt`,
  `TauCeti.one_add_mul_coord_le_rademacherMoment_rpow_of_two_lt`: quantitative coordinate stability
  for `1 ≤ p < 2` and `p > 2` with explicit constant `|p - 2| / (2 p (7 + √17))`.
- `TauCeti.rademacherMoment_one_fin_two_basis` and
  `TauCeti.rademacherMoment_four_fin_two_basis_lt_diag`: concrete non-vacuity and sharpness
  witnesses on `Fin 2 → ℝ`.
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators

namespace TauCeti

/-! ### Section 1: Sixth Rademacher moment and JOW variance stability -/

/-- **Exact scalar sixth Rademacher moment identity.** For every finite real family `a : ι → ℝ`,
`𝔼_ε (∑ i, ε_i a_i)^6 = 15 (∑ i, a_i^2)^3 - 30 (∑ i, a_i^2)(∑ i, a_i^4) + 16 ∑ i, a_i^6`. -/
theorem expect_sum_units_smul_pow_six {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 6) =
      15 * (∑ i, a i ^ 2) ^ 3 - 30 * (∑ i, a i ^ 2) * (∑ i, a i ^ 4) + 16 * ∑ i, a i ^ 6 := by
  have hfin : ∀ (n : ℕ) (b : Fin n → ℝ),
      (𝔼 ε : Fin n → ℤˣ, (∑ i, (ε i : ℝ) * b i) ^ 6) =
        15 * (∑ i, b i ^ 2) ^ 3 - 30 * (∑ i, b i ^ 2) * (∑ i, b i ^ 4) + 16 * ∑ i, b i ^ 6 := by
    intro n
    induction n with
    | zero => intro b; norm_num [Fin.sum_univ_zero]
    | succ n ih =>
      intro b
      have hsmul (ω : Fin (n + 1) → ℤˣ) : ∑ i, (ω i : ℝ) * b i = ∑ i, ω i • b i :=
        sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      simp_rw [hsmul]
      rw [expect_fin_succ_units b fun s : ℝ ↦ s ^ 6]
      set b' : Fin n → ℝ := fun i ↦ b i.succ
      have hstep (ε : Fin n → ℤˣ) :
          ((∑ i, ε i • b i.succ + b 0) ^ 6 + (∑ i, ε i • b i.succ - b 0) ^ 6) / 2 =
            (∑ i, (ε i : ℝ) * b' i) ^ 6 + 15 * b 0 ^ 2 * (∑ i, (ε i : ℝ) * b' i) ^ 4 +
              15 * b 0 ^ 4 * (∑ i, (ε i : ℝ) * b' i) ^ 2 + b 0 ^ 6 := by
        have hs : ∑ i, ε i • b i.succ = ∑ i, (ε i : ℝ) * b' i :=
          sum_congr rfl fun i _ ↦ by simp [b', Units.smul_def, zsmul_eq_mul]
        rw [hs]; ring
      have hsq : (𝔼 ε : Fin n → ℤˣ, (∑ i, (ε i : ℝ) * b' i) ^ 2) = ∑ i, b' i ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using
          expect_norm_sum_units_smul_sq ℝ b'
      rw [expect_congr rfl fun ε _ ↦ hstep ε, expect_add_distrib, expect_add_distrib,
        expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← mul_expect, ih b',
        expect_sum_units_smul_pow_four b', hsq, Fin.sum_univ_succ (fun i ↦ b i ^ 2),
        Fin.sum_univ_succ (fun i ↦ b i ^ 4), Fin.sum_univ_succ (fun i ↦ b i ^ 6)]
      dsimp [b']; ring
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) (a ∘ e.symm)
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, (∑ i, (ε i : ℝ) * (a ∘ e.symm) i) ^ 6) =
      𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 6 := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    rw [← e.symm.sum_comp]; simp [Function.comp]
  rw [hlhs] at h
  simp only [Function.comp_apply] at h
  rw [e.symm.sum_comp (fun x ↦ a x ^ 2), e.symm.sum_comp (fun x ↦ a x ^ 4),
    e.symm.sum_comp (fun x ↦ a x ^ 6)] at h
  exact h

/-- The Jendrej--Oleszkiewicz--Wojtaszczyk constant `C_0 = (7 + √17) / 2`. -/
def jowConstant : ℝ :=
  (7 + √17) / 2

/-- Defining formula for `jowConstant`. -/
theorem jowConstant_def : jowConstant = (7 + √17) / 2 := by
  rfl

/-- `jowConstant` is strictly positive. -/
theorem jowConstant_pos : 0 < jowConstant := by
  rw [jowConstant_def]; positivity

private lemma rademacherMoment_rpow_eq_expect_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (a : ι → ℝ) :
    rademacherMomentKhintchine p a ^ p = 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| ^ p := by
  rw [rademacherMoment_rpow_khintchine hp.ne']
  refine expect_congr rfl fun ε _ ↦ ?_
  simp only [Real.norm_eq_abs]; congr 2
  exact sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

private lemma rademacherMoment_one_eq_expect_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    rademacherMomentKhintchine 1 a = 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| := by
  simpa [rpow_one] using rademacherMoment_rpow_eq_expect_abs zero_lt_one a

private lemma rademacherMoment_two_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    rademacherMomentKhintchine 2 a = 1 := by
  rw [rademacherMoment_two_eq_rademacherSecondMoment, rademacherSecondMoment_def,
    expect_norm_sum_units_smul_sq ℝ a]
  have : ∑ i, ‖a i‖ ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using ha
  rw [this, sqrt_one]

/-- **Quantitative fourth-power JOW variance bound.** For any unit vector `a : ι → ℝ`
(`∑ i, a i ^ 2 = 1`), `1 - ∑ i, a i ^ 4 ≤ ((7 + √17) / 2) * (1 - R_1(a)^2)`. -/
theorem one_sub_sum_pow_four_le_jowConstant_mul_var_abs_rademacher
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    1 - ∑ i, a i ^ 4 ≤ jowConstant * (1 - rademacherMomentKhintchine 1 a ^ 2) := by
  set S : (ι → ℤˣ) → ℝ := fun ε ↦ ∑ i, (ε i : ℝ) * a i
  set Q : (ι → ℤˣ) → ℝ := fun ε ↦ S ε ^ 2 - 1
  set s4 : ℝ := ∑ i, a i ^ 4
  set s6 : ℝ := ∑ i, a i ^ 6
  set A : ℝ := 99 / 1400
  set B : ℝ := 81 / 14000
  have hS2 : (𝔼 ε, S ε ^ 2) = 1 := by
    simpa [S, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, ha] using
      expect_norm_sum_units_smul_sq ℝ a
  have hS4 : (𝔼 ε, S ε ^ 4) = 3 - 2 * s4 := by
    simpa [S, s4, ha] using expect_sum_units_smul_pow_four a
  have hS6 : (𝔼 ε, S ε ^ 6) = 15 - 30 * s4 + 16 * s6 := by
    simpa [S, s4, s6, ha] using expect_sum_units_smul_pow_six a
  have hQ1 : (𝔼 ε, Q ε) = 0 := by
    simp only [Q]; rw [expect_sub_distrib, hS2, expect_const univ_nonempty, sub_self]
  have hQ2 : (𝔼 ε, Q ε ^ 2) = 2 * (1 - s4) := by
    have hpt (ε : ι → ℤˣ) : Q ε ^ 2 = S ε ^ 4 - 2 * S ε ^ 2 + 1 := by dsimp [Q]; ring
    rw [expect_congr rfl fun ε _ ↦ hpt ε, expect_add_distrib, expect_sub_distrib,
      ← mul_expect, hS4, hS2, expect_const univ_nonempty]; ring
  have hQ3 : (𝔼 ε, Q ε ^ 3) = 8 * (1 - 3 * s4 + 2 * s6) := by
    have hpt (ε : ι → ℤˣ) : Q ε ^ 3 = S ε ^ 6 - 3 * S ε ^ 4 + 3 * S ε ^ 2 - 1 := by
      dsimp [Q]; ring
    rw [expect_congr rfl fun ε _ ↦ hpt ε, expect_sub_distrib, expect_add_distrib,
      expect_sub_distrib, ← mul_expect, ← mul_expect, hS6, hS4, hS2,
      expect_const univ_nonempty]; ring
  have hai2 (i : ι) : a i ^ 2 ≤ 1 := by
    have := single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg (a j)) (mem_univ i)
    linarith
  have hs6_le_s4 : s6 ≤ s4 := sum_le_sum fun i _ ↦ by
    calc a i ^ 6 = a i ^ 4 * a i ^ 2 := by ring
      _ ≤ a i ^ 4 * 1 := mul_le_mul_of_nonneg_left (hai2 i) (by positivity)
      _ = a i ^ 4 := mul_one _
  have hQ3_le : (𝔼 ε, Q ε ^ 3) ≤ 4 * 𝔼 ε, Q ε ^ 2 := by rw [hQ3, hQ2]; linarith
  have hpt (ε : ι → ℤˣ) : |S ε| ≤ 1 + Q ε / 2 - A * Q ε ^ 2 + B * Q ε ^ 3 := by
    set x := |S ε|; set u := x + 1
    have hx : 0 ≤ x := abs_nonneg _
    have hq : Q ε = x ^ 2 - 1 := by simp [Q, x, sq_abs]
    have hid : 1 + (x ^ 2 - 1) / 2 - A * (x ^ 2 - 1) ^ 2 + B * (x ^ 2 - 1) ^ 3 - x =
        (x - 1) ^ 2 * (u - 10 / 3) ^ 2 * (B * u ^ 2 + 27 / 1000 * u + 9 / 200) := by
      dsimp [A, B, u]; ring
    have hnn : 0 ≤ (x - 1) ^ 2 * (u - 10 / 3) ^ 2 * (B * u ^ 2 + 27 / 1000 * u + 9 / 200) := by
      have : 0 ≤ B * u ^ 2 + 27 / 1000 * u + 9 / 200 := by dsimp [B, u]; positivity
      positivity
    rw [hq]; linarith
  have hexp := expect_le_expect fun ε (_ : ε ∈ univ) ↦ hpt ε
  rw [expect_add_distrib, expect_sub_distrib, expect_add_distrib, expect_const univ_nonempty,
    ← expect_div, hQ1, zero_div, add_zero, ← mul_expect, ← mul_expect] at hexp
  set m := rademacherMomentKhintchine 1 a
  have hm_eq : m = 𝔼 ε, |S ε| := rademacherMoment_one_eq_expect_abs a
  have hm_nn : 0 ≤ m := rademacherMoment_nonneg_khintchine 1 a
  have hm_le1 : m ≤ 1 :=
    (rademacherMoment_mono zero_lt_one one_le_two a).trans_eq (rademacherMoment_two_eq_one ha)
  set d := 1 - s4
  have hd_nn : 0 ≤ d := by
    have hs4_le : s4 ≤ 1 := by
      calc s4 ≤ ∑ i, a i ^ 2 := sum_le_sum fun i _ ↦ by nlinarith [hai2 i, sq_nonneg (a i)]
        _ = 1 := ha
    linarith
  have hd_le1 : d ≤ 1 := by
    have : 0 ≤ s4 := sum_nonneg fun _ _ ↦ by positivity
    linarith
  set t := 1 - m; set c : ℝ := 333 / 3500
  have hcd_le_t : c * d ≤ t := by
    have hB : 0 ≤ B := by dsimp [B]; norm_num
    have h1 : (A - 4 * B) * (𝔼 ε, Q ε ^ 2) ≤ A * (𝔼 ε, Q ε ^ 2) - B * (𝔼 ε, Q ε ^ 3) := by
      nlinarith
    rw [hQ2] at h1
    have hcoeff : (A - 4 * B) * (2 * d) = c * d := by dsimp [A, B, c]; ring
    rw [← hm_eq, hQ2] at hexp
    linarith
  have hvar_ge : c * (2 - c) * d ≤ 1 - m ^ 2 := by
    have h1 : 1 - m ^ 2 = t * (2 - t) := by dsimp [t]; ring
    have h2 : c * d * (2 - c * d) ≤ t * (2 - t) := by
      have : t * (2 - t) - c * d * (2 - c * d) = (t - c * d) * (2 - t - c * d) := by ring
      have hc1 : c * d ≤ 1 := by dsimp [c]; nlinarith
      nlinarith
    have h3 : c * (2 - c) * d ≤ c * d * (2 - c * d) := by
      have : c * d * (2 - c * d) - c * (2 - c) * d = c ^ 2 * d * (1 - d) := by ring
      have : 0 ≤ d * (1 - d) := mul_nonneg hd_nn (sub_nonneg.2 hd_le1)
      nlinarith [sq_nonneg c]
    linarith
  have hconst : 1 ≤ jowConstant * (c * (2 - c)) := by
    rw [jowConstant_def]; dsimp [c]
    have hsqrt : (4.12 : ℝ) < √17 := by rw [lt_sqrt (by norm_num)]; norm_num
    nlinarith
  calc d = 1 * d := (one_mul d).symm
    _ ≤ (jowConstant * (c * (2 - c))) * d := mul_le_mul_of_nonneg_right hconst hd_nn
    _ = jowConstant * (c * (2 - c) * d) := by ring
    _ ≤ jowConstant * (1 - m ^ 2) := mul_le_mul_of_nonneg_left hvar_ge jowConstant_pos.le

/-- **Jendrej--Oleszkiewicz--Wojtaszczyk variance stability.** For any unit vector `a : ι → ℝ`
and any index `k` maximizing `|a i|`,
`∑ i ∈ univ.erase k, a i ^ 2 ≤ ((7 + √17) / 2) * (1 - R_1(a)^2)`. -/
theorem jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (k : ι)
    (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    ∑ i ∈ univ.erase k, a i ^ 2 ≤ jowConstant * (1 - rademacherMomentKhintchine 1 a ^ 2) := by
  have herase : ∑ i ∈ univ.erase k, a i ^ 2 = 1 - a k ^ 2 := by
    have := add_sum_erase univ (fun i ↦ a i ^ 2) (mem_univ k); linarith
  have hs4_le : ∑ i, a i ^ 4 ≤ a k ^ 2 := by
    calc ∑ i, a i ^ 4 = ∑ i, a i ^ 2 * a i ^ 2 := sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, a k ^ 2 * a i ^ 2 :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (sq_le_sq.2 (hk i)) (sq_nonneg _)
      _ = a k ^ 2 * ∑ i, a i ^ 2 := (mul_sum _ _ _).symm
      _ = a k ^ 2 := by rw [ha, mul_one]
  rw [herase]; linarith [one_sub_sum_pow_four_le_jowConstant_mul_var_abs_rademacher a ha]

/-- Existential form of the Jendrej--Oleszkiewicz--Wojtaszczyk variance stability theorem. -/
theorem exists_jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    ∃ k : ι,
      ∑ i ∈ univ.erase k, a i ^ 2 ≤ jowConstant * (1 - rademacherMomentKhintchine 1 a ^ 2) := by
  have hne : (univ : Finset ι).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, sum_empty] at ha
    norm_num at ha
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i ↦ |a i|) hne
  exact ⟨k, jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance a k ha fun i ↦ hk i (mem_univ i)⟩

/-! ### Section 2: Coordinate Rademacher stability -/

/-- Explicit constant `c_{p, 1} = |p - 2| / (4 p C_0) = |p - 2| / (2 p (7 + √17))` appearing in
coordinate Rademacher stability. -/
def rademacherCoordStabilityConst (p : ℝ) : ℝ :=
  |p - 2| / (4 * p * jowConstant)

/-- Defining formula for `rademacherCoordStabilityConst`. -/
theorem rademacherCoordStabilityConst_def (p : ℝ) :
    rademacherCoordStabilityConst p = |p - 2| / (4 * p * jowConstant) := by
  rfl

/-- Explicit closed form `|p - 2| / (2 p (7 + √17))` for `rademacherCoordStabilityConst`. -/
theorem rademacherCoordStabilityConst_eq (p : ℝ) :
    rademacherCoordStabilityConst p = |p - 2| / (2 * p * (7 + √17)) := by
  rw [rademacherCoordStabilityConst_def, jowConstant_def]; ring

/-- `rademacherCoordStabilityConst p` is strictly positive for all `p > 0` with `p ≠ 2`. -/
theorem rademacherCoordStabilityConst_pos {p : ℝ} (hp : 0 < p) (hp2 : p ≠ 2) :
    0 < rademacherCoordStabilityConst p := by
  rw [rademacherCoordStabilityConst_def]
  exact div_pos (abs_pos.2 (sub_ne_zero.2 hp2)) (mul_pos (mul_pos (by norm_num) hp) jowConstant_pos)

private lemma rademacherMoment_one_pos_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) : 0 < rademacherMomentKhintchine 1 a := by
  rw [rademacherMoment_one_eq_expect_abs]
  have hsq : (𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 2) = 1 := by
    simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, ha] using
      expect_norm_sum_units_smul_sq ℝ a
  by_contra hle; push Not at hle
  have hzero : (𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i|) = 0 :=
    le_antisymm hle (expect_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hzero
  have hsum0 := hzero.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hall0 : ∀ ε : ι → ℤˣ, ∑ i, (ε i : ℝ) * a i = 0 := fun ε ↦
    abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 hsum0 ε (mem_univ ε))
  have hsq0 : (𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 2) = 0 := by simp [hall0]
  linarith

private lemma rpow_le_one_sub_mul_of_mem_Ioc {m r : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : m ^ r ≤ 1 - r * (1 - m) := by
  let g : ℝ → ℝ := fun x ↦ 1 - r * (1 - x) - x ^ r
  have hg_deriv : ∀ x ∈ Set.Icc m 1, HasDerivAt g (r - r * x ^ (r - 1)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - r * (1 - t)) r x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).sub (ha.const_mul r)).congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_rpow_const (Or.inl (hm0.trans_le hx.1).ne'))).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc m 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc m 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hx1 : (1 : ℝ) ≤ x ^ (r - 1) := by
          calc (1 : ℝ) = 1 ^ (r - 1) := (one_rpow _).symm
            _ ≤ x ^ (r - 1) :=
                rpow_le_rpow_of_nonpos (hm0.trans_le hx'.1) hx'.2 (sub_nonpos.2 hr1)
        nlinarith
  have hle := hanti ⟨le_rfl, hm1⟩ ⟨hm1, le_rfl⟩ hm1
  simp only [g, sub_self, mul_zero, sub_zero, one_rpow] at hle; linarith

private lemma one_add_mul_le_rpow_neg {m r : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hr0 : 0 < r) :
    1 + r * (1 - m) ≤ m ^ (-r) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-r) - (1 + r * (1 - x))
  have hg_deriv : ∀ x ∈ Set.Icc m 1, HasDerivAt g ((-r) * x ^ (-r - 1) + r) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + r * (1 - t)) (-r) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).add (ha.const_mul r)).congr_deriv (by ring)
    exact ((hasDerivAt_rpow_const (Or.inl (hm0.trans_le hx.1).ne')).sub h1).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc m 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc m 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hx1 : (1 : ℝ) ≤ x ^ (-r - 1) := by
          calc (1 : ℝ) = 1 ^ (-r - 1) := (one_rpow _).symm
            _ ≤ x ^ (-r - 1) :=
                rpow_le_rpow_of_nonpos (hm0.trans_le hx'.1) hx'.2 (by linarith)
        nlinarith
  have hle := hanti ⟨le_rfl, hm1⟩ ⟨hm1, le_rfl⟩ hm1
  simp only [g, one_rpow, sub_self, mul_zero, add_zero] at hle; linarith

private lemma one_add_mul_le_rpow_of_ge_one {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    1 + p * x ≤ (1 + x) ^ p := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ p - (1 + p * t)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (p * (1 + t) ^ (p - 1) - p) t :=
      fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (p * (1 + t) ^ (p - 1)) t :=
      ((hasDerivAt_rpow_const (p := p) (Or.inl (by linarith [ht.1]))).comp t hlin).congr_deriv
        (by ring)
    have hrhs : HasDerivAt (fun u : ℝ ↦ 1 + p * u) p t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul p)).congr_deriv (by ring)
    exact (hpow.sub hrhs).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hge1 : 1 ≤ (1 + t) ^ (p - 1) := one_le_rpow (by linarith [ht'.1]) (by linarith)
        nlinarith
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [g, add_zero, one_rpow, mul_zero, sub_self] at hle; linarith

private lemma holder_expect {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (𝔼 a, f a * g a) ≤ (𝔼 a, f a ^ p) ^ p⁻¹ * (𝔼 a, g a ^ q) ^ q⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hsum := inner_le_Lp_mul_Lq univ f g hpq
  simp only [abs_of_nonneg (hf _), abs_of_nonneg (hg _)] at hsum
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [div_rpow (sum_nonneg fun a _ ↦ rpow_nonneg (hf a) _) hcard.le,
    div_rpow (sum_nonneg fun a _ ↦ rpow_nonneg (hg a) _) hcard.le,
    div_mul_div_comm, ← rpow_add hcard, hpq.inv_add_inv_eq_one, rpow_one]
  exact div_le_div_of_nonneg_right (by simpa [one_div] using hsum) hcard.le

private lemma one_sub_rademacherMoment_one_ge_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (k : ι) (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    (1 - |a k|) / (2 * jowConstant) ≤ 1 - rademacherMomentKhintchine 1 a := by
  set m := rademacherMomentKhintchine 1 a
  have hm_nn : 0 ≤ m := rademacherMoment_nonneg_khintchine 1 a
  have hm1 : m ≤ 1 :=
    (rademacherMoment_mono zero_lt_one one_le_two a).trans_eq (rademacherMoment_two_eq_one ha)
  have hvar : (1 - m ^ 2) / 2 ≤ 1 - m := by
    have : 1 - m ^ 2 = (1 - m) * (1 + m) := by ring
    nlinarith
  have hjow := jendrej_oleszkiewicz_wojtaszczyk_rademacher_variance a k ha hk
  have herase : ∑ i ∈ univ.erase k, a i ^ 2 = 1 - a k ^ 2 := by
    have := add_sum_erase univ (fun i ↦ a i ^ 2) (mem_univ k); linarith
  rw [herase] at hjow
  have hak1 : |a k| ≤ 1 := by
    have hsq : a k ^ 2 ≤ 1 := by
      have := single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg (a j)) (mem_univ k)
      linarith
    nlinarith [sq_abs (a k), abs_nonneg (a k)]
  have hdist : 1 - |a k| ≤ 1 - a k ^ 2 := by
    have : a k ^ 2 ≤ |a k| := by nlinarith [sq_abs (a k), abs_nonneg (a k)]
    linarith
  have h1 : (1 - |a k|) / jowConstant ≤ 1 - m ^ 2 := by
    rw [div_le_iff₀ jowConstant_pos]; linarith
  calc (1 - |a k|) / (2 * jowConstant) = ((1 - |a k|) / jowConstant) / 2 := by ring
    _ ≤ (1 - m ^ 2) / 2 := by linarith
    _ ≤ 1 - m := hvar

/-- **Coordinate stability for `1 ≤ p < 2` (norm form).** For any unit vector `a : ι → ℝ` and
index `k` maximizing `|a i|`, `R_p(a) ≤ 1 - c_{p, 1} * 2 (1 - |a k|)`, where
`2 (1 - |a k|) = ‖a - sgn(a k) e_k‖_2^2` is the squared Euclidean distance from `a` to the
nearest signed coordinate basis vector. -/
theorem rademacherMoment_le_one_sub_coord_of_lt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (a : ι → ℝ) (k : ι)
    (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    rademacherMomentKhintchine p a ≤ 1 - rademacherCoordStabilityConst p * (2 * (1 - |a k|)) := by
  have hp0 : 0 < p := by linarith
  set m := rademacherMomentKhintchine 1 a
  have hm0 : 0 < m := rademacherMoment_one_pos_of_unit ha
  have hm1 : m ≤ 1 :=
    (rademacherMoment_mono zero_lt_one one_le_two a).trans_eq (rademacherMoment_two_eq_one ha)
  have hinterp : rademacherMomentKhintchine p a ≤ m ^ ((2 - p) / p) := by
    rcases eq_or_lt_of_le hp1 with rfl | hp1lt
    · norm_num [m]
    · have hpq : (1 / (2 - p)).HolderConjugate (1 / (p - 1)) :=
        { inv_add_inv_eq_inv := by simp only [one_div, inv_inv, inv_one]; ring
          left_pos := by positivity
          right_pos := by positivity }
      set S : (ι → ℤˣ) → ℝ := fun ε ↦ |∑ i, (ε i : ℝ) * a i|
      have hS_nn : ∀ ε, 0 ≤ S ε := fun _ ↦ abs_nonneg _
      have hmul (ε : ι → ℤˣ) : S ε ^ p = S ε ^ (2 - p) * (S ε ^ (2 : ℝ)) ^ (p - 1) := by
        rw [← rpow_mul (hS_nn ε), ← rpow_add' (hS_nn ε) (by linarith)]; congr 1; ring
      have hhold := holder_expect (fun ε ↦ S ε ^ (2 - p)) (fun ε ↦ (S ε ^ (2 : ℝ)) ^ (p - 1))
        (fun ε ↦ rpow_nonneg (hS_nn ε) _) (fun ε ↦ rpow_nonneg (rpow_nonneg (hS_nn ε) _) _) hpq
      have hf : ∀ ε, (S ε ^ (2 - p)) ^ (1 / (2 - p)) = S ε := fun ε ↦ by
        rw [← rpow_mul (hS_nn ε), mul_one_div_cancel (sub_ne_zero.2 hp2.ne'), rpow_one]
      have hg : ∀ ε, ((S ε ^ (2 : ℝ)) ^ (p - 1)) ^ (1 / (p - 1)) = S ε ^ 2 := fun ε ↦ by
        rw [← rpow_mul (rpow_nonneg (hS_nn ε) _), mul_one_div_cancel (sub_ne_zero.2 hp1lt.ne'),
          rpow_one, rpow_two]
      simp_rw [← hmul, hf, hg] at hhold
      have hS2 : (𝔼 ε, S ε ^ 2) = 1 := by
        simpa [S, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, ha] using
          expect_norm_sum_units_smul_sq ℝ a
      rw [hS2, one_rpow, mul_one, one_div, inv_inv, ← rademacherMoment_rpow_eq_expect_abs hp0,
        ← rademacherMoment_one_eq_expect_abs] at hhold
      refine (rpow_le_rpow_iff (rademacherMoment_nonneg_khintchine p a)
        (rpow_nonneg hm0.le _) hp0).1 ?_
      rw [← rpow_mul hm0.le, div_mul_cancel₀ _ hp0.ne']; exact hhold
  have hconc := rpow_le_one_sub_mul_of_mem_Ioc hm0 hm1 (div_pos (sub_pos.2 hp2) hp0)
    ((div_le_one hp0).2 (by linarith))
  have hc_eq : rademacherCoordStabilityConst p = (2 - p) / (4 * p * jowConstant) := by
    rw [rademacherCoordStabilityConst_def, abs_of_neg (sub_neg.2 hp2)]; ring
  have hstep : rademacherCoordStabilityConst p * (2 * (1 - |a k|)) ≤ ((2 - p) / p) * (1 - m) := by
    rw [hc_eq]
    calc (2 - p) / (4 * p * jowConstant) * (2 * (1 - |a k|))
        = ((2 - p) / p) * ((1 - |a k|) / (2 * jowConstant)) := by
            field_simp [hp0.ne', jowConstant_pos.ne']; ring
      _ ≤ ((2 - p) / p) * (1 - m) :=
            mul_le_mul_of_nonneg_left (one_sub_rademacherMoment_one_ge_coord a k ha hk)
              (div_pos (sub_pos.2 hp2) hp0).le
  linarith

/-- **Coordinate stability for `1 ≤ p < 2` (`p`-th moment form).** For any unit vector `a : ι → ℝ`
and index `k` maximizing `|a i|`, `R_p(a)^p ≤ 1 - c_{p, 1} * 2 (1 - |a k|)`, where
`2 (1 - |a k|) = ‖a - sgn(a k) e_k‖_2^2` is the squared Euclidean distance from `a` to the
nearest signed coordinate basis vector. -/
theorem rademacherMoment_rpow_le_one_sub_coord_of_lt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (a : ι → ℝ) (k : ι)
    (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    rademacherMomentKhintchine p a ^ p ≤
      1 - rademacherCoordStabilityConst p * (2 * (1 - |a k|)) := by
  have hle1 : rademacherMomentKhintchine p a ≤ 1 :=
    (rademacherMoment_mono (by linarith) hp2.le a).trans_eq (rademacherMoment_two_eq_one ha)
  calc rademacherMomentKhintchine p a ^ p ≤ rademacherMomentKhintchine p a ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_ge' (rademacherMoment_nonneg_khintchine p a) hle1 zero_le_one hp1
    _ = rademacherMomentKhintchine p a := rpow_one _
    _ ≤ 1 - rademacherCoordStabilityConst p * (2 * (1 - |a k|)) :=
        rademacherMoment_le_one_sub_coord_of_lt_two hp1 hp2 a k ha hk

/-- **Coordinate stability for `p > 2` (norm form).** For any unit vector `a : ι → ℝ` and
index `k` maximizing `|a i|`, `1 + c_{p, 1} * 2 (1 - |a k|) ≤ R_p(a)`, where
`2 (1 - |a k|) = ‖a - sgn(a k) e_k‖_2^2` is the squared Euclidean distance from `a` to the
nearest signed coordinate basis vector. -/
theorem one_add_coord_le_rademacherMoment_of_two_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp2 : 2 < p) (a : ι → ℝ) (k : ι)
    (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    1 + rademacherCoordStabilityConst p * (2 * (1 - |a k|)) ≤ rademacherMomentKhintchine p a := by
  have hp0 : 0 < p := by linarith
  set m := rademacherMomentKhintchine 1 a
  have hm0 : 0 < m := rademacherMoment_one_pos_of_unit ha
  have hm1 : m ≤ 1 :=
    (rademacherMoment_mono zero_lt_one one_le_two a).trans_eq (rademacherMoment_two_eq_one ha)
  have hinterp : m ^ (-((p - 2) / p)) ≤ rademacherMomentKhintchine p a := by
    have hpq : ((p - 1) / (p - 2)).HolderConjugate (p - 1) :=
      { inv_add_inv_eq_inv := by
          field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]; ring
        left_pos := div_pos (by linarith) (by linarith)
        right_pos := by linarith }
    set S : (ι → ℤˣ) → ℝ := fun ε ↦ |∑ i, (ε i : ℝ) * a i|
    have hS_nn : ∀ ε, 0 ≤ S ε := fun _ ↦ abs_nonneg _
    have hmul (ε : ι → ℤˣ) : S ε ^ 2 = S ε ^ ((p - 2) / (p - 1)) * S ε ^ (p / (p - 1)) := by
      have hexp : (p - 2) / (p - 1) + p / (p - 1) = 2 := by
        field_simp [show p - 1 ≠ 0 by linarith]; ring
      rw [← rpow_add' (hS_nn ε) (by rw [hexp]; norm_num), hexp, rpow_two]
    have hhold := holder_expect (fun ε ↦ S ε ^ ((p - 2) / (p - 1))) (fun ε ↦ S ε ^ (p / (p - 1)))
      (fun ε ↦ rpow_nonneg (hS_nn ε) _) (fun ε ↦ rpow_nonneg (hS_nn ε) _) hpq
    have hf : ∀ ε, (S ε ^ ((p - 2) / (p - 1))) ^ ((p - 1) / (p - 2)) = S ε := fun ε ↦ by
      rw [← rpow_mul (hS_nn ε),
        show ((p - 2) / (p - 1)) * ((p - 1) / (p - 2)) = 1 by
          field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith], rpow_one]
    have hg : ∀ ε, (S ε ^ (p / (p - 1))) ^ (p - 1) = S ε ^ p := fun ε ↦ by
      rw [← rpow_mul (hS_nn ε), div_mul_cancel₀ _ (show p - 1 ≠ 0 by linarith)]
    simp_rw [← hmul, hf, hg] at hhold
    have hS2 : (𝔼 ε, S ε ^ 2) = 1 := by
      simpa [S, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, ha] using
        expect_norm_sum_units_smul_sq ℝ a
    rw [hS2, ← rademacherMoment_rpow_eq_expect_abs hp0, ← rademacherMoment_one_eq_expect_abs]
      at hhold
    have hpow : (1 : ℝ) ≤ m ^ (p - 2) * rademacherMomentKhintchine p a ^ p := by
      have h1 := rpow_le_rpow zero_le_one hhold (show (0 : ℝ) ≤ p - 1 by linarith)
      have hRp_nn : 0 ≤ rademacherMomentKhintchine p a ^ p :=
        rpow_nonneg (rademacherMoment_nonneg_khintchine p a) _
      rw [one_rpow, mul_rpow (rpow_nonneg hm0.le _) (rpow_nonneg hRp_nn _), ← rpow_mul hm0.le,
        ← rpow_mul hRp_nn, inv_mul_cancel₀ (show p - 1 ≠ 0 by linarith), rpow_one] at h1
      rwa [show ((p - 1) / (p - 2))⁻¹ * (p - 1) = p - 2 by
        field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]] at h1
    have hle_pow : m ^ (-(p - 2)) ≤ rademacherMomentKhintchine p a ^ p := by
      calc m ^ (-(p - 2)) = m ^ (-(p - 2)) * 1 := (mul_one _).symm
        _ ≤ m ^ (-(p - 2)) * (m ^ (p - 2) * rademacherMomentKhintchine p a ^ p) :=
            mul_le_mul_of_nonneg_left hpow (rpow_nonneg hm0.le _)
        _ = (m ^ (-(p - 2)) * m ^ (p - 2)) * rademacherMomentKhintchine p a ^ p := by ring
        _ = rademacherMomentKhintchine p a ^ p := by
            rw [← rpow_add hm0, neg_add_cancel, rpow_zero, one_mul]
    refine (rpow_le_rpow_iff (rpow_nonneg hm0.le _)
      (rademacherMoment_nonneg_khintchine p a) hp0).1 ?_
    rw [← rpow_mul hm0.le, show -((p - 2) / p) * p = -(p - 2) by field_simp [hp0.ne']]
    exact hle_pow
  have hconv := one_add_mul_le_rpow_neg hm0 hm1 (div_pos (sub_pos.2 hp2) hp0)
  have hc_eq : rademacherCoordStabilityConst p = (p - 2) / (4 * p * jowConstant) := by
    rw [rademacherCoordStabilityConst_def, abs_of_pos (sub_pos.2 hp2)]
  have hstep : rademacherCoordStabilityConst p * (2 * (1 - |a k|)) ≤ ((p - 2) / p) * (1 - m) := by
    rw [hc_eq]
    calc (p - 2) / (4 * p * jowConstant) * (2 * (1 - |a k|))
        = ((p - 2) / p) * ((1 - |a k|) / (2 * jowConstant)) := by
            field_simp [hp0.ne', jowConstant_pos.ne']; ring
      _ ≤ ((p - 2) / p) * (1 - m) :=
            mul_le_mul_of_nonneg_left (one_sub_rademacherMoment_one_ge_coord a k ha hk)
              (div_pos (sub_pos.2 hp2) hp0).le
  linarith

/-- **Coordinate stability for `p > 2` (`p`-th moment form).** For any unit vector `a : ι → ℝ`
and index `k` maximizing `|a i|`, `1 + p * c_{p, 1} * 2 (1 - |a k|) ≤ R_p(a)^p`, where
`2 (1 - |a k|) = ‖a - sgn(a k) e_k‖_2^2` is the squared Euclidean distance from `a` to the
nearest signed coordinate basis vector. -/
theorem one_add_mul_coord_le_rademacherMoment_rpow_of_two_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ℝ} (hp2 : 2 < p) (a : ι → ℝ) (k : ι)
    (ha : ∑ i, a i ^ 2 = 1) (hk : ∀ i, |a i| ≤ |a k|) :
    1 + p * rademacherCoordStabilityConst p * (2 * (1 - |a k|)) ≤
      rademacherMomentKhintchine p a ^ p := by
  have hnorm := one_add_coord_le_rademacherMoment_of_two_lt hp2 a k ha hk
  set x := rademacherCoordStabilityConst p * (2 * (1 - |a k|))
  have hak1 : |a k| ≤ 1 := by
    have hsq : a k ^ 2 ≤ 1 := by
      have := single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg (a j)) (mem_univ k)
      linarith
    nlinarith [sq_abs (a k), abs_nonneg (a k)]
  have hx0 : 0 ≤ x :=
    mul_nonneg (rademacherCoordStabilityConst_pos (by linarith) hp2.ne').le (by linarith)
  calc 1 + p * rademacherCoordStabilityConst p * (2 * (1 - |a k|)) = 1 + p * x := by
        dsimp [x]; ring
    _ ≤ (1 + x) ^ p := one_add_mul_le_rpow_of_ge_one hx0 (by linarith)
    _ ≤ rademacherMomentKhintchine p a ^ p := rpow_le_rpow (by linarith) hnorm (by linarith)

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

/-- Coordinate-basis sharpness witness on `Fin 2 → ℝ`: `R_1(![1, 0]) = 1`, attaining equality in
JOW variance stability and coordinate stability. -/
theorem rademacherMoment_one_fin_two_basis :
    rademacherMomentKhintchine 1 (![1, 0] : Fin 2 → ℝ) = 1 := by
  rw [rademacherMoment_one_eq_expect_abs]
  have hpt (ε : Fin 2 → ℤˣ) : |∑ i : Fin 2, (ε i : ℝ) * ![1, 0] i| = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h]
  simp_rw [hpt, expect_const univ_nonempty]

/-- Concrete fourth-moment diagonal-stability witness on `Fin 2 → ℝ`:
`R_4(![1, 0])^4 = 1` and `R_4(![√(1 / 2), √(1 / 2)])^4 = 2`, witnessing a strict stability gap
matching the exact `2 * ∑ i, (a_i^2 - 1 / 2)^2 = 1` bound. -/
theorem rademacherMoment_four_fin_two_basis_lt_diag :
    rademacherMomentKhintchine 4 (![1, 0] : Fin 2 → ℝ) ^ (4 : ℝ) = 1 ∧
      rademacherMomentKhintchine 4 (![√(1 / 2), √(1 / 2)] : Fin 2 → ℝ) ^ (4 : ℝ) = 2 := by
  have h4 (b : Fin 2 → ℝ) :
      rademacherMomentKhintchine 4 b ^ (4 : ℝ) =
        3 * (b 0 ^ 2 + b 1 ^ 2) ^ 2 - 2 * (b 0 ^ 4 + b 1 ^ 4) := by
    rw [rademacherMoment_rpow_eq_expect_abs (by norm_num)]
    have heq : (𝔼 ε : Fin 2 → ℤˣ, |∑ i, (ε i : ℝ) * b i| ^ (4 : ℝ)) =
        𝔼 ε : Fin 2 → ℤˣ, (∑ i, (ε i : ℝ) * b i) ^ 4 := expect_congr rfl fun ε _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
        show |∑ i, (ε i : ℝ) * b i| ^ 4 = (|∑ i, (ε i : ℝ) * b i| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [heq, expect_sum_units_smul_pow_four, Fin.sum_univ_two, Fin.sum_univ_two]
  refine ⟨by rw [h4]; norm_num, ?_⟩
  rw [h4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show (√(1 / 2 : ℝ)) ^ 4 = 1 / 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
  norm_num

end TauCeti

end
