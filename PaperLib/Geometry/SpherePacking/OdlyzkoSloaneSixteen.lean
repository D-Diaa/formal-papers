module

public import PaperLib.Geometry.SpherePacking.KissingLattice

/-!
# Odlyzko--Sloane Dimension-16 Delsarte Kissing Bound

Establishes the Odlyzko--Sloane (1979) linear programming upper bound `kissingNumber 16 ≤ 8313` in
`EuclideanSpace ℝ (Fin 16)` via an explicit rational sum-of-squares factored degree-`13` Delsarte
certificate polynomial `odlyzkoSloanePoly16` and its exact nonnegative expansion in the normalized
`16`-dimensional trace-free Gegenbauer basis `normalizedTraceFreePoly 16 k` (`0 ≤ k ≤ 13`).

## Main declarations

- **Factored degree-13 certificate polynomial and sign locus**:
  `odlyzkoSloanePoly16`, `odlyzkoSloanePoly16_def`, `odlyzkoSloanePoly16_eval_half`,
  `odlyzkoSloanePoly16_eval_neg_487_div_500`, `odlyzkoSloanePoly16_eval_neg_14_div_25`,
  `odlyzkoSloanePoly16_eval_neg_109_div_250`, `odlyzkoSloanePoly16_eval_neg_3_div_20`,
  `odlyzkoSloanePoly16_eval_177_div_1000`, `odlyzkoSloanePoly16_eval_one`,
  `odlyzkoSloanePoly16_eval_one_pos`, `odlyzkoSloanePoly16_nonpos_of_le_half`,
  `odlyzkoSloanePoly16_nonpos_on_Icc`, `odlyzkoSloanePoly16_nonneg_of_half_le`,
  `odlyzkoSloanePoly16_pos_of_half_lt`, `odlyzkoSloanePoly16_eq_zero_iff`.
- **Dimension-16 Gegenbauer expansion, PSD energy bound, and LP ratio**:
  `odlyzkoSloaneCoeff16`, `odlyzkoSloaneCoeff16_zero`, `odlyzkoSloaneCoeff16_zero_pos`,
  `odlyzkoSloaneCoeff16_ten_eq_zero`, `odlyzkoSloaneCoeff16_eleven_eq_zero`,
  `odlyzkoSloaneCoeff16_thirteen_eq`, `odlyzkoSloaneCoeff16_thirteen_pos`,
  `odlyzkoSloaneCoeff16_nonneg`, `odlyzkoSloaneCoeff16_pos_iff`,
  `sum_odlyzkoSloaneCoeff16_mul_normalizedTraceFreePoly`,
  `sum_odlyzkoSloaneCoeff16_eq_eval_one`, `sum_odlyzkoSloanePoly16_inner_ge`,
  `odlyzkoSloanePoly16_one_div_eq`, `odlyzkoSloanePoly16_one_div_lt_8314`,
  `lt_odlyzkoSloanePoly16_one_div_8313`, `natFloor_odlyzkoSloanePoly16_one_div`.
- **Dimension-16 kissing bound, spherical codes, sandwich, and contact numbers**:
  `card_unitSphere_real_le_dim16`, `card_unitSphere_le_8313_dim16`,
  `fintypeCard_unitSphere_le_8313_dim16`, `odlyzkoSloane_kissingNumber_sixteen_le`,
  `ncard_le_8313_of_isKissingConfiguration_dim16`,
  `sphericalCodeMaxCard_sixteen_half_le_8313`,
  `sphericalCodeMaxCard_sixteen_le_8313_of_le_half`,
  `ncard_le_8313_of_isSphericalCode_dim16`,
  `barnesWall_odlyzkoSloane_kissingNumber_sixteen_bounds`,
  `kissingNumber_le_8313_of_le_sixteen`,
  `natCard_stabilizer_kissingConfiguration_dim16_le`,
  `contactDegree_le_8313_dim16`, `two_mul_contactNumber_le_8313_mul_ncard_dim16`,
  `two_mul_euclideanMaxContactNumber_sixteen_le`.
- **Solymosi--Wong closed-ball kissing corollaries and sharpness in `ℝ¹⁶`**:
  `card_closedBalls_le_8314_dim16`, `card_closedBalls_le_8314_dim16_of_pairwise_ne`,
  `card_closedBalls_le_8313_dim16_of_ne`,
  `exists_closedBalls_eq_kissingNumber_add_one_dim16`,
  `exists_closedBalls_card_4321_dim16`,
  `exists_closedBalls_gt_8314_dim16_of_not_injective`,
  `exists_closedBalls_gt_8314_dim16_of_ball_mem`.

## Formalization notes

All proofs use exact rational sum-of-squares certificates and Gegenbauer expansions over `ℝ` under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

public section

namespace EuclideanGeometry.OdlyzkoSloaneSixteen

open EuclideanGeometry
open scoped InnerProductSpace

/-! ### 1. Factored Degree-13 Odlyzko--Sloane Certificate Polynomial -/

section CertificatePolynomial

/-- Rational sum-of-squares factored degree-`13` Odlyzko--Sloane Delsarte LP polynomial for the
kissing problem in dimension `16`, with a simple root at `1 / 2`, five double roots in
`(-1, 1 / 2)`, and a strictly positive quadratic factor. -/
noncomputable def odlyzkoSloanePoly16 (t : ℝ) : ℝ :=
  (t - 1 / 2) *
    ((t + 487 / 500) ^ 2 * (t + 14 / 25) ^ 2 * (t + 109 / 250) ^ 2 *
      (t + 3 / 20) ^ 2 * (t - 177 / 1000) ^ 2) *
    (t ^ 2 - (368718103439 / 157615421500) * t + 557050902785537 / 315230843000000)

/-- Definitional unfolding of `odlyzkoSloanePoly16`. -/
theorem odlyzkoSloanePoly16_def (t : ℝ) :
    odlyzkoSloanePoly16 t =
      (t - 1 / 2) *
        ((t + 487 / 500) ^ 2 * (t + 14 / 25) ^ 2 * (t + 109 / 250) ^ 2 *
          (t + 3 / 20) ^ 2 * (t - 177 / 1000) ^ 2) *
        (t ^ 2 - (368718103439 / 157615421500) * t + 557050902785537 / 315230843000000) := by
  rw [odlyzkoSloanePoly16]

private theorem quadFactor16_pos (t : ℝ) :
    0 < t ^ 2 - (368718103439 / 157615421500) * t + 557050902785537 / 315230843000000 := by
  have hsq : 0 ≤ (t - 368718103439 / 315230843000) ^ 2 := sq_nonneg _
  nlinarith

private theorem sqProduct16_nonneg (t : ℝ) :
    0 ≤ (t + 487 / 500) ^ 2 * (t + 14 / 25) ^ 2 * (t + 109 / 250) ^ 2 *
      (t + 3 / 20) ^ 2 * (t - 177 / 1000) ^ 2 := by
  positivity

/-- `odlyzkoSloanePoly16` vanishes at the kissing inner-product threshold `t = 1 / 2`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_half : odlyzkoSloanePoly16 (1 / 2) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- First interior double root `-487 / 500` of `odlyzkoSloanePoly16`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_neg_487_div_500 : odlyzkoSloanePoly16 (-487 / 500) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- Second interior double root `-14 / 25` of `odlyzkoSloanePoly16`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_neg_14_div_25 : odlyzkoSloanePoly16 (-14 / 25) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- Third interior double root `-109 / 250` of `odlyzkoSloanePoly16`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_neg_109_div_250 : odlyzkoSloanePoly16 (-109 / 250) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- Fourth interior double root `-3 / 20` of `odlyzkoSloanePoly16`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_neg_3_div_20 : odlyzkoSloanePoly16 (-3 / 20) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- Fifth interior double root `177 / 1000` of `odlyzkoSloanePoly16`. -/
@[scoped simp]
theorem odlyzkoSloanePoly16_eval_177_div_1000 : odlyzkoSloanePoly16 (177 / 1000) = 0 := by
  norm_num [odlyzkoSloanePoly16]

/-- Exact rational value of `odlyzkoSloanePoly16 1` at the diagonal inner product `t = 1`. -/
theorem odlyzkoSloanePoly16_eval_one :
    odlyzkoSloanePoly16 1 =
      9226656282320390586356232623243496873 / (24627409609375 * 10 ^ 23) := by
  norm_num [odlyzkoSloanePoly16]

/-- Strict positivity of `odlyzkoSloanePoly16 1`. -/
theorem odlyzkoSloanePoly16_eval_one_pos : 0 < odlyzkoSloanePoly16 1 := by
  rw [odlyzkoSloanePoly16_eval_one]
  norm_num

/-- Global nonpositivity of `odlyzkoSloanePoly16 t` for all `t ≤ 1 / 2`. -/
theorem odlyzkoSloanePoly16_nonpos_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    odlyzkoSloanePoly16 t ≤ 0 := by
  rw [odlyzkoSloanePoly16_def]
  have hlin : t - 1 / 2 ≤ 0 := by linarith
  have hsq : 0 ≤ (t + 487 / 500) ^ 2 * (t + 14 / 25) ^ 2 * (t + 109 / 250) ^ 2 *
      (t + 3 / 20) ^ 2 * (t - 177 / 1000) ^ 2 := sqProduct16_nonneg t
  have hquad : 0 ≤ t ^ 2 - (368718103439 / 157615421500) * t +
      557050902785537 / 315230843000000 := (quadFactor16_pos t).le
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlin hsq) hquad

/-- Delsarte sign condition: `odlyzkoSloanePoly16 t ≤ 0` on `[-1, 1 / 2]`. -/
theorem odlyzkoSloanePoly16_nonpos_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 2)) :
    odlyzkoSloanePoly16 t ≤ 0 :=
  odlyzkoSloanePoly16_nonpos_of_le_half ht.2

/-- Nonnegativity of `odlyzkoSloanePoly16 t` on `[1 / 2, ∞)`. -/
theorem odlyzkoSloanePoly16_nonneg_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    0 ≤ odlyzkoSloanePoly16 t := by
  rw [odlyzkoSloanePoly16_def]
  have hlin : 0 ≤ t - 1 / 2 := by linarith
  have hsq : 0 ≤ (t + 487 / 500) ^ 2 * (t + 14 / 25) ^ 2 * (t + 109 / 250) ^ 2 *
      (t + 3 / 20) ^ 2 * (t - 177 / 1000) ^ 2 := sqProduct16_nonneg t
  have hquad : 0 ≤ t ^ 2 - (368718103439 / 157615421500) * t +
      557050902785537 / 315230843000000 := (quadFactor16_pos t).le
  exact mul_nonneg (mul_nonneg hlin hsq) hquad

/-- Strict positivity of `odlyzkoSloanePoly16 t` for all `t > 1 / 2` (since every real root of
`odlyzkoSloanePoly16` lies in `[-487 / 500, 1 / 2]`). -/
theorem odlyzkoSloanePoly16_pos_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    0 < odlyzkoSloanePoly16 t := by
  rw [odlyzkoSloanePoly16_def]
  have hlin : 0 < t - 1 / 2 := by linarith
  have hr1 : 0 < t + 487 / 500 := by linarith
  have hr2 : 0 < t + 14 / 25 := by linarith
  have hr3 : 0 < t + 109 / 250 := by linarith
  have hr4 : 0 < t + 3 / 20 := by linarith
  have hr5 : 0 < t - 177 / 1000 := by linarith
  have hquad : 0 < t ^ 2 - (368718103439 / 157615421500) * t +
      557050902785537 / 315230843000000 := quadFactor16_pos t
  positivity

/-- Complete real zero locus of `odlyzkoSloanePoly16`: its only real roots are `1 / 2` and the
five interior double roots `-487 / 500`, `-14 / 25`, `-109 / 250`, `-3 / 20`, `177 / 1000`. -/
theorem odlyzkoSloanePoly16_eq_zero_iff {t : ℝ} :
    odlyzkoSloanePoly16 t = 0 ↔
      t = 1 / 2 ∨ t = -487 / 500 ∨ t = -14 / 25 ∨
        t = -109 / 250 ∨ t = -3 / 20 ∨ t = 177 / 1000 := by
  constructor
  · intro hz
    rw [odlyzkoSloanePoly16_def, mul_eq_zero] at hz
    rcases hz with hprod | hquad
    · rw [mul_eq_zero] at hprod
      rcases hprod with hlin | hsq
      · exact Or.inl (by linarith)
      · rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero] at hsq
        rcases hsq with (((h1 | h2) | h3) | h4) | h5
        · exact Or.inr (Or.inl (by linarith [sq_eq_zero_iff.mp h1]))
        · exact Or.inr (Or.inr (Or.inl (by linarith [sq_eq_zero_iff.mp h2])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith [sq_eq_zero_iff.mp h3]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [sq_eq_zero_iff.mp h4])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith [sq_eq_zero_iff.mp h5])))))
    · exact absurd hquad (quadFactor16_pos t).ne'
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact odlyzkoSloanePoly16_eval_half
    · exact odlyzkoSloanePoly16_eval_neg_487_div_500
    · exact odlyzkoSloanePoly16_eval_neg_14_div_25
    · exact odlyzkoSloanePoly16_eval_neg_109_div_250
    · exact odlyzkoSloanePoly16_eval_neg_3_div_20
    · exact odlyzkoSloanePoly16_eval_177_div_1000

end CertificatePolynomial

/-! ### 2. Exact Gegenbauer Expansion, PSD Energy Inequality, and Optimal LP Ratio -/

section GegenbauerExpansion

/-- Exact rational coefficients of `odlyzkoSloanePoly16` in the `16`-dimensional normalized
trace-free Gegenbauer polynomial basis `normalizedTraceFreePoly 16 k` (`0 ≤ k ≤ 13`). Notably,
the degree-`10` and degree-`11` coefficients vanish identically while degrees `12` and `13` are
strictly positive. -/
noncomputable def odlyzkoSloaneCoeff16 (k : Fin 14) : ℝ :=
  match k.val with
  | 0 => 7617649767539420851728584141057084233 / (16904253955875 * 10 ^ 27)
  | 1 => 115444622689189332985815781395660227 / (20317612927734375 * 10 ^ 21)
  | 2 => 576956433230801187876739818872999073 / (17337696365 * 10 ^ 27)
  | 3 => 1035048610427378831408775468717188741 / (84521269779375 * 10 ^ 23)
  | 4 => 96838508825294981010812569313212733 / (307350071925 * 10 ^ 24)
  | 5 => 13490904586938181323389595918914319 / (225390052745 * 10 ^ 23)
  | 6 => 30824208431226261003057665073 / (365004134 * 10 ^ 20)
  | 7 => 331513370588532236643347933 / (37960429936 * 10 ^ 16)
  | 8 => 1847050849853607569440257 / (303683439488 * 10 ^ 13)
  | 9 => 18767815012226124303139 / (82822756224 * 10 ^ 12)
  | 10 => 0
  | 11 => 0
  | 12 => 7904702951 / 110430341632
  | 13 => 575 / 12288
  | _ => 0

/-- Explicit formula for the constant-term Gegenbauer coefficient `odlyzkoSloaneCoeff16 0`. -/
theorem odlyzkoSloaneCoeff16_zero :
    odlyzkoSloaneCoeff16 0 =
      7617649767539420851728584141057084233 / (16904253955875 * 10 ^ 27) := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Strict positivity of the constant-term Gegenbauer coefficient `odlyzkoSloaneCoeff16 0`. -/
theorem odlyzkoSloaneCoeff16_zero_pos : 0 < odlyzkoSloaneCoeff16 0 := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Complementary slackness at degree `10`: `odlyzkoSloaneCoeff16 10 = 0`. -/
@[scoped simp]
theorem odlyzkoSloaneCoeff16_ten_eq_zero : odlyzkoSloaneCoeff16 10 = 0 := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Complementary slackness at degree `11`: `odlyzkoSloaneCoeff16 11 = 0`. -/
@[scoped simp]
theorem odlyzkoSloaneCoeff16_eleven_eq_zero : odlyzkoSloaneCoeff16 11 = 0 := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Top-degree Gegenbauer coefficient `odlyzkoSloaneCoeff16 13 = 575 / 12288`. -/
theorem odlyzkoSloaneCoeff16_thirteen_eq : odlyzkoSloaneCoeff16 13 = 575 / 12288 := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Strict positivity of the top-degree Gegenbauer coefficient `odlyzkoSloaneCoeff16 13`. -/
theorem odlyzkoSloaneCoeff16_thirteen_pos : 0 < odlyzkoSloaneCoeff16 13 := by
  norm_num [odlyzkoSloaneCoeff16]

/-- Every Gegenbauer coefficient `odlyzkoSloaneCoeff16 k` (`k : Fin 14`) is nonnegative. -/
theorem odlyzkoSloaneCoeff16_nonneg (k : Fin 14) : 0 ≤ odlyzkoSloaneCoeff16 k := by
  match k with
  | ⟨0, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨1, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨2, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨3, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨4, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨5, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨6, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨7, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨8, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨9, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨10, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨11, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨12, _⟩ => norm_num [odlyzkoSloaneCoeff16]
  | ⟨13, _⟩ => norm_num [odlyzkoSloaneCoeff16]

/-- Exact active Gegenbauer support of `odlyzkoSloaneCoeff16`: `0 < odlyzkoSloaneCoeff16 k` holds
if and only if `k ≠ 10` and `k ≠ 11`. -/
theorem odlyzkoSloaneCoeff16_pos_iff (k : Fin 14) :
    0 < odlyzkoSloaneCoeff16 k ↔ k ≠ 10 ∧ k ≠ 11 := by
  match k with
  | ⟨0, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨1, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨2, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨3, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨4, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨5, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨6, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨7, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨8, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨9, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨10, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨11, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨12, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]
  | ⟨13, _⟩ => norm_num [odlyzkoSloaneCoeff16, Fin.ext_iff]

private theorem traceFreePoly_eval_eq_sum (d k : ℕ) (t : ℝ) :
    (traceFreePoly d k).eval t = ∑ r ∈ Finset.range (k / 2 + 1),
      traceFreeCoeff d k r * ((Nat.factorial k : ℝ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ)) * t ^ (k - 2 * r) := by
  rw [traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_mem : r < k / 2 + 1 := Finset.mem_range.mp hr
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hmul := mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
  rw [Finset.card_univ, Fintype.card_fin] at hmul
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast hmul
  have hcard : ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcard]

/-- **Exact Dimension-16 Gegenbauer Expansion**: `odlyzkoSloanePoly16 t` decomposes identically as
`∑ k : Fin 14, odlyzkoSloaneCoeff16 k * (normalizedTraceFreePoly 16 k.val).eval t`. -/
theorem sum_odlyzkoSloaneCoeff16_mul_normalizedTraceFreePoly (t : ℝ) :
    ∑ k : Fin 14, odlyzkoSloaneCoeff16 k *
      (normalizedTraceFreePoly 16 k.val).eval t = odlyzkoSloanePoly16 t := by
  have hp : ∀ k : Fin 14,
      odlyzkoSloaneCoeff16 k * (normalizedTraceFreePoly 16 k.val).eval t =
        odlyzkoSloaneCoeff16 k * ((traceFreePoly 16 k.val).eval 1)⁻¹ *
          (traceFreePoly 16 k.val).eval t := fun k ↦ by
    rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [hp, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, odlyzkoSloaneCoeff16, traceFreePoly_eval_eq_sum,
    traceFreeCoeff_def, odlyzkoSloanePoly16_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

/-- Because `(normalizedTraceFreePoly 16 k).eval 1 = 1` for every `k`, the sum of the Gegenbauer
coefficients `odlyzkoSloaneCoeff16 k` equals `odlyzkoSloanePoly16 1`. -/
theorem sum_odlyzkoSloaneCoeff16_eq_eval_one :
    ∑ k : Fin 14, odlyzkoSloaneCoeff16 k = odlyzkoSloanePoly16 1 := by
  rw [← sum_odlyzkoSloaneCoeff16_mul_normalizedTraceFreePoly 1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : 2 ≤ 16 := by norm_num
  have hp1 : (normalizedTraceFreePoly 16 k.val).eval 1 = 1 := by
    rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ (traceFreePoly_eval_one_pos hd k.val).ne']
  rw [hp1, mul_one]

/-- Delsarte--Schoenberg positive-semidefinite energy lower bound for `odlyzkoSloanePoly16` on any
finite family of unit vectors in `EuclideanSpace ℝ (Fin 16)`. -/
theorem sum_odlyzkoSloanePoly16_inner_ge {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin 16)) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    odlyzkoSloaneCoeff16 0 * (s.card : ℝ) ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, odlyzkoSloanePoly16 ⟪u i, u j⟫_ℝ := by
  have hd : 2 ≤ 16 := by norm_num
  have hlow := Finset.sum_le_sum (s := Finset.univ)
    (f := fun k : Fin 14 ↦ if k = 0 then odlyzkoSloaneCoeff16 0 *
      ∑ i ∈ s, ∑ j ∈ s, (normalizedTraceFreePoly 16 0).eval ⟪u i, u j⟫_ℝ else 0)
    (g := fun k : Fin 14 ↦ odlyzkoSloaneCoeff16 k *
      ∑ i ∈ s, ∑ j ∈ s, (normalizedTraceFreePoly 16 k.val).eval ⟪u i, u j⟫_ℝ)
    (fun k _ ↦ by
      by_cases hk : k = 0
      · subst hk
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        have hpsd := sum_normalizedTraceFreePoly_nonneg hd k.val s (fun _ ↦ 1) u hu
        simpa using mul_nonneg (odlyzkoSloaneCoeff16_nonneg k) hpsd)
  have h0 : ∀ x : ℝ, (normalizedTraceFreePoly 16 0).eval x = 1 := fun x ↦ by
    simp [normalizedTraceFreePoly_def, traceFreePoly_def]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← sq] at hlow
  refine hlow.trans_eq ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    sum_odlyzkoSloaneCoeff16_mul_normalizedTraceFreePoly ⟪u i, u j⟫_ℝ

/-- Exact rational formula for the Delsarte objective value
`odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0` (`≈ 8313.81996475`). -/
theorem odlyzkoSloanePoly16_one_div_eq :
    odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0 =
      63331768721847160984749180725943362536272 /
        7617649767539420851728584141057084233 := by
  rw [odlyzkoSloanePoly16_eval_one, odlyzkoSloaneCoeff16_zero]
  norm_num

/-- Strict Delsarte ratio upper bound `odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0 < 8314`. -/
theorem odlyzkoSloanePoly16_one_div_lt_8314 :
    odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0 < 8314 := by
  rw [odlyzkoSloanePoly16_one_div_eq]
  norm_num

/-- Strict Delsarte ratio lower bound `8313 < odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0`,
showing that `8313` is the exact integer floor of this certificate's LP bound. -/
theorem lt_odlyzkoSloanePoly16_one_div_8313 :
    8313 < odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0 := by
  rw [odlyzkoSloanePoly16_one_div_eq]
  norm_num

/-- Exact integer floor `⌊odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0⌋₊ = 8313`. -/
theorem natFloor_odlyzkoSloanePoly16_one_div :
    ⌊odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0⌋₊ = 8313 := by
  refine (Nat.floor_eq_iff ?_).mpr ⟨?_, ?_⟩
  · exact le_trans (by norm_num) lt_odlyzkoSloanePoly16_one_div_8313.le
  · exact_mod_cast lt_odlyzkoSloanePoly16_one_div_8313.le
  · exact_mod_cast odlyzkoSloanePoly16_one_div_lt_8314

end GegenbauerExpansion

/-! ### 3. Dimension-16 Kissing Bound, Spherical Codes, Sandwich, and Contact Numbers -/

section KissingNumberSixteen

/-- Real-valued Delsarte upper bound on any finite unit spherical code in `ℝ¹⁶` with inner
products at most `1 / 2`: `(F.card : ℝ) ≤ odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0`. -/
theorem card_unitSphere_real_le_dim16 (F : Finset (EuclideanSpace ℝ (Fin 16)))
    (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2) :
    (F.card : ℝ) ≤ odlyzkoSloanePoly16 1 / odlyzkoSloaneCoeff16 0 :=
  card_le_of_delsarte_poly (d := 16) (m := 13) (by norm_num)
    odlyzkoSloaneCoeff16 odlyzkoSloaneCoeff16_zero_pos odlyzkoSloaneCoeff16_nonneg
    odlyzkoSloanePoly16 sum_odlyzkoSloaneCoeff16_mul_normalizedTraceFreePoly
    (fun _ ht ↦ odlyzkoSloanePoly16_nonpos_on_Icc ht) F hnorm hinner

/-- Every `Finset` of unit vectors in `EuclideanSpace ℝ (Fin 16)` with pairwise inner products at
most `1 / 2` has cardinality at most `8313`. -/
theorem card_unitSphere_le_8313_dim16 (F : Finset (EuclideanSpace ℝ (Fin 16)))
    (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2) :
    F.card ≤ 8313 := by
  have hlt : (F.card : ℝ) < (8314 : ℕ) :=
    (card_unitSphere_real_le_dim16 F hnorm hinner).trans_lt
      (by simpa using odlyzkoSloanePoly16_one_div_lt_8314)
  have hnat : F.card < 8314 := Nat.cast_lt.mp hlt
  omega

/-- Every finite indexed family of unit vectors in `EuclideanSpace ℝ (Fin 16)` with pairwise inner
products at most `1 / 2` has cardinality at most `8313`. -/
theorem fintypeCard_unitSphere_le_8313_dim16 {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin 16)) (hnorm : ∀ i, ‖f i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ ≤ 1 / 2) :
    Fintype.card ι ≤ 8313 :=
  (le_kissingNumber_of_unitSphere f hnorm hinner).trans
    (kissingNumber_le_of_unitSphere card_unitSphere_le_8313_dim16)

/-- **Odlyzko--Sloane (1979) Dimension-16 Kissing Number Upper Bound**: `kissingNumber 16 ≤ 8313`,
proved unconditionally via Delsarte's linear programming method. -/
theorem odlyzkoSloane_kissingNumber_sixteen_le : kissingNumber 16 ≤ 8313 :=
  kissingNumber_le_of_unitSphere card_unitSphere_le_8313_dim16

/-- Every radius-`r` kissing configuration around `x` in `EuclideanSpace ℝ (Fin 16)` has
cardinality at most `8313`. -/
theorem ncard_le_8313_of_isKissingConfiguration_dim16 {r : ℝ}
    {x : EuclideanSpace ℝ (Fin 16)} {S : Set (EuclideanSpace ℝ (Fin 16))}
    (hS : IsKissingConfiguration r x S) : S.ncard ≤ 8313 :=
  hS.ncard_le_kissingNumber.trans odlyzkoSloane_kissingNumber_sixteen_le

/-- Maximum cardinality bound `A(16, 1 / 2) ≤ 8313` for `16`-dimensional unit spherical codes at
cosine threshold `1 / 2`. -/
theorem sphericalCodeMaxCard_sixteen_half_le_8313 : sphericalCodeMaxCard 16 (1 / 2) ≤ 8313 := by
  rw [← kissingNumber_eq_sphericalCodeMaxCard_half]
  exact odlyzkoSloane_kissingNumber_sixteen_le

/-- Monotone spherical-code bound `A(16, c) ≤ 8313` for all cosine thresholds `c ≤ 1 / 2`. -/
theorem sphericalCodeMaxCard_sixteen_le_8313_of_le_half {c : ℝ} (hc : c ≤ 1 / 2) :
    sphericalCodeMaxCard 16 c ≤ 8313 :=
  (sphericalCodeMaxCard_mono_right 16 hc (by norm_num)).trans
    sphericalCodeMaxCard_sixteen_half_le_8313

/-- Every unit spherical code `C ⊆ S¹⁵` with pairwise inner products at most `c ≤ 1 / 2` has
cardinality `C.ncard ≤ 8313`. -/
theorem ncard_le_8313_of_isSphericalCode_dim16 {c : ℝ} {C : Set (EuclideanSpace ℝ (Fin 16))}
    (hc : c ≤ 1 / 2) (hC : IsSphericalCode 16 c C) : C.ncard ≤ 8313 :=
  (hC.ncard_le_sphericalCodeMaxCard (by linarith)).trans
    (sphericalCodeMaxCard_sixteen_le_8313_of_le_half hc)

/-- **Barnes--Wall / Odlyzko--Sloane Sandwich in Dimension 16**:
`4320 ≤ kissingNumber 16 ≤ 8313`. -/
theorem barnesWall_odlyzkoSloane_kissingNumber_sixteen_bounds :
    4320 ≤ kissingNumber 16 ∧ kissingNumber 16 ≤ 8313 :=
  ⟨le_kissingNumber_sixteen, odlyzkoSloane_kissingNumber_sixteen_le⟩

/-- Dimension monotonicity corollary: `kissingNumber d ≤ 8313` for all dimensions `d ≤ 16`. -/
theorem kissingNumber_le_8313_of_le_sixteen {d : ℕ} (hd : d ≤ 16) :
    kissingNumber d ≤ 8313 :=
  (kissingNumber_mono hd).trans odlyzkoSloane_kissingNumber_sixteen_le

/-- Any isometry stabilizer subgroup fixing `x` and preserving a full-dimensional kissing
configuration around `x` in `ℝ¹⁶` has cardinality at most `8313 ^ 16`. -/
theorem natCard_stabilizer_kissingConfiguration_dim16_le {r : ℝ}
    {x : EuclideanSpace ℝ (Fin 16)} {S : Set (EuclideanSpace ℝ (Fin 16))}
    (hS : IsKissingConfiguration r x S) (hspan : affineSpan ℝ (insert x S) = ⊤)
    (G : Subgroup (EuclideanSpace ℝ (Fin 16) ≃ᵢ EuclideanSpace ℝ (Fin 16)))
    (hG : ∀ g ∈ G, g x = x ∧ g '' S = S) :
    Nat.card G ≤ 8313 ^ 16 :=
  (natCard_stabilizer_kissingConfiguration_le_pow hS hspan G hG).trans
    (Nat.pow_le_pow_left odlyzkoSloane_kissingNumber_sixteen_le 16)

/-- Every sphere in a `16`-dimensional equal-radius sphere packing touches at most `8313` other
spheres (`contactDegree r S x ≤ 8313`). -/
theorem contactDegree_le_8313_dim16 {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin 16))}
    (hS : IsSpherePacking r S) (x : EuclideanSpace ℝ (Fin 16)) :
    contactDegree r S x ≤ 8313 := by
  rw [contactDegree_def]
  have hkiss : IsKissingConfiguration r x (contactNeighbors r S x) :=
    ⟨hS.mono (contactNeighbors_subset r S x),
      fun y hy ↦ (mem_contactNeighbors_iff.mp hy).2.2⟩
  exact ncard_le_8313_of_isKissingConfiguration_dim16 hkiss

/-- Handshaking contact-number bound in `ℝ¹⁶`: any finite radius-`r` sphere packing `S` satisfies
`2 * contactNumber r S ≤ 8313 * S.ncard`. -/
theorem two_mul_contactNumber_le_8313_mul_ncard_dim16 {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 16))} (hfin : S.Finite) (hS : IsSpherePacking r S) :
    2 * contactNumber r S ≤ 8313 * S.ncard :=
  contactNumber_le_of_forall_contactDegree_le hfin fun x _ ↦ contactDegree_le_8313_dim16 hS x

/-- Upper bound `2 * c(n, 16) ≤ 8313 * n` on the `16`-dimensional Euclidean maximal contact number
of `n` equal spheres. -/
theorem two_mul_euclideanMaxContactNumber_sixteen_le (n : ℕ) :
    2 * euclideanMaxContactNumber n 16 ≤ 8313 * n := by
  have hdiv : euclideanMaxContactNumber n 16 ≤ 8313 * n / 2 := by
    rw [euclideanMaxContactNumber_def]
    refine subsetMaxContactNumber_le_of_forall fun S _ hfin hcard hpack ↦ ?_
    have h2 := two_mul_contactNumber_le_8313_mul_ncard_dim16 hfin hpack
    rw [hcard] at h2
    omega
  omega

end KissingNumberSixteen

/-! ### 4. Solymosi--Wong Closed-Ball Kissing Corollaries and Sharpness in `ℝ¹⁶` -/

section ClosedBallKissingSixteen

/-- **Unconditional Dimension-16 Closed-Ball Kissing Bound**: at most `8314` closed balls in `ℝ¹⁶`
with pairwise distinct centers can contain a common point `P` without any center lying in the open
interior of another ball. -/
theorem card_closedBalls_le_8314_dim16 {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hQ : Function.Injective Q) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 8314 :=
  (card_closedBalls_le_kissingNumber_add_one P Q r hQ hP hball).trans
    (Nat.succ_le_succ odlyzkoSloane_kissingNumber_sixteen_le)

/-- **Unconditional Dimension-16 Closed-Ball Kissing Bound (Pairwise-Distinct Balls Form)**:
replaces `Function.Injective Q` by pairwise distinct closed balls and nonnegative radii
`0 ≤ r i`. -/
theorem card_closedBalls_le_8314_dim16_of_pairwise_ne {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hdist : Pairwise fun i j ↦ Metric.closedBall (Q i) (r i) ≠ Metric.closedBall (Q j) (r j))
    (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 8314 :=
  (card_closedBalls_le_kissingNumber_add_one_of_pairwise_ne P Q r hr hdist hP hball).trans
    (Nat.succ_le_succ odlyzkoSloane_kissingNumber_sixteen_le)

/-- **Unconditional Dimension-16 Off-Center Closed-Ball Kissing Bound**: if every ball center
`Q i` is distinct from `P`, then at most `8313` closed balls in `ℝ¹⁶` satisfy the interior
exclusion condition. -/
theorem card_closedBalls_le_8313_dim16_of_ne {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hne : ∀ i, Q i ≠ P) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 8313 :=
  (card_closedBalls_le_kissingNumber_of_ne P Q r hne hP hball).trans
    odlyzkoSloane_kissingNumber_sixteen_le

private theorem exists_closedBalls_of_le_kissingNumber_dim16 {m : ℕ}
    (hm : m ≤ kissingNumber 16) :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin (m + 1) → EuclideanSpace ℝ (Fin 16))
      (r : Fin (m + 1) → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) := by
  classical
  obtain ⟨S, hfin, hcard, hS⟩ := exists_isKissingConfiguration_ncard_eq_kissingNumber 16
  have hFcard : m ≤ hfin.toFinset.card := by
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
  obtain ⟨F, hFS, hFm⟩ := Finset.exists_subset_card_eq hFcard
  have hsubS : ∀ y : F, y.1 ∈ S := fun y ↦ hfin.mem_toFinset.mp (hFS y.2)
  have hy_ne_zero : ∀ y : F, y.1 ≠ 0 := fun y hy0 ↦ by
    have hd := hS.dist_eq (hsubS y)
    rw [hy0, dist_self] at hd
    norm_num at hd
  let e : Fin (m + 1) ≃ Option F :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_option, hFm])).symm
  let Q : Fin (m + 1) → EuclideanSpace ℝ (Fin 16) := fun i ↦
    match e i with
    | none => 0
    | some y => y.1
  refine ⟨0, Q, fun _ ↦ 2, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    cases hi : e i with
    | none =>
      cases hj : e j with
      | none => rfl
      | some y =>
        simp only [Q, hi, hj] at hij
        exact absurd hij.symm (hy_ne_zero y)
    | some x =>
      cases hj : e j with
      | none =>
        simp only [Q, hi, hj] at hij
        exact absurd hij (hy_ne_zero x)
      | some y =>
        simp only [Q, hi, hj] at hij
        exact congrArg some (Subtype.ext hij)
  · intro i
    rw [Metric.mem_closedBall]
    cases hi : e i with
    | none => simp [Q, hi]
    | some y =>
      simp only [Q, hi]
      exact (hS.dist_eq (hsubS y)).le.trans (by norm_num)
  · intro i j hij
    rw [Metric.mem_ball, not_lt]
    cases hi : e i with
    | none =>
      cases hj : e j with
      | none => exact absurd (e.injective (hi.trans hj.symm)) hij
      | some y =>
        simp only [Q, hi, hj]
        linarith [hS.dist_eq (hsubS y)]
    | some x =>
      cases hj : e j with
      | none =>
        simp only [Q, hi, hj]
        rw [dist_comm]
        linarith [hS.dist_eq (hsubS x)]
      | some y =>
        simp only [Q, hi, hj]
        have hxy : x.1 ≠ y.1 := fun h ↦
          hij (e.injective (hi.trans ((congrArg some (Subtype.ext h)).trans hj.symm)))
        have hd := hS.isSpherePacking.dist_le (hsubS x) (hsubS y) hxy
        linarith

/-- Exact attainment of `kissingNumber 16 + 1` closed balls in `ℝ¹⁶` with injective centers
containing the origin and mutually excluding open interiors. -/
theorem exists_closedBalls_eq_kissingNumber_add_one_dim16 :
    ∃ (P : EuclideanSpace ℝ (Fin 16))
      (Q : Fin (kissingNumber 16 + 1) → EuclideanSpace ℝ (Fin 16))
      (r : Fin (kissingNumber 16 + 1) → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :=
  exists_closedBalls_of_le_kissingNumber_dim16 le_rfl

/-- Concrete Barnes--Wall lower-bound witness in `ℝ¹⁶`: there exist `4321` closed balls with
injective centers containing `0` and mutually excluding open interiors. -/
theorem exists_closedBalls_card_4321_dim16 :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin 4321 → EuclideanSpace ℝ (Fin 16))
      (r : Fin 4321 → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :=
  exists_closedBalls_of_le_kissingNumber_dim16 le_kissingNumber_sixteen

/-- Sharpness counterexample in `ℝ¹⁶`: dropping distinct centers (`Function.Injective Q`) violates
the `≤ 8314` bound via `8315` radius-`0` closed balls centered at the origin. -/
theorem exists_closedBalls_gt_8314_dim16_of_not_injective :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin 8315 → EuclideanSpace ℝ (Fin 16))
      (r : Fin 8315 → ℝ),
      (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) ∧
      8314 < Fintype.card (Fin 8315) :=
  ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by simp, fun _ _ _ ↦ by simp, by norm_num⟩

/-- Sharpness counterexample in `ℝ¹⁶`: dropping the open-ball exclusion `Q i ∉ ball (Q j) (r j)`
violates the `≤ 8314` bound even for injective centers. -/
theorem exists_closedBalls_gt_8314_dim16_of_ball_mem :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin 8315 → EuclideanSpace ℝ (Fin 16))
      (r : Fin 8315 → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      8314 < Fintype.card (Fin 8315) := by
  let Q : Fin 8315 → EuclideanSpace ℝ (Fin 16) :=
    fun i ↦ EuclideanSpace.single 0 ((i.val : ℝ) + 1)
  refine ⟨0, Q, fun _ ↦ 9000, fun i j hij ↦ Fin.ext ?_, fun i ↦ ?_, by norm_num⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 16) ↦ v 0) hij
    simp only [Q, PiLp.single_apply, Fin.isValue, ↓reduceIte] at h0
    exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
  · simp only [Q, Metric.mem_closedBall, dist_zero_left, PiLp.norm_single, Real.norm_eq_abs]
    have hi : (i.val : ℝ) < 8315 := by exact_mod_cast i.isLt
    have hpos : 0 ≤ (i.val : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hpos]
    linarith

end ClosedBallKissingSixteen

end EuclideanGeometry.OdlyzkoSloaneSixteen
