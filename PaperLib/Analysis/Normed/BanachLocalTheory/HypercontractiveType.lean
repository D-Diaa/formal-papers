/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import PaperLib.Analysis.BanachLocalTheory.BanachMazur
import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Hypercontractive Scalar Khintchine Bounds, Rademacher Type of `ℓ_∞^N`, and Maurey's Method

This module develops three quantitative pillars connecting Boolean hypercontractivity, explicit
Rademacher type `2` constants of finite `ℓ_r` and `ℓ_∞` spaces, and discrete Maurey empirical
approximation, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Explicit-constant scalar Khintchine inequality for `q ≥ 2`**: bridging the Boolean sign cube
   `ι → Bool` to `ι → ℤˣ` via `Bool ≃ ℤˣ` and applying
   `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_le_two` to linear Walsh forms gives
   `rademacherMoment q a ≤ √(q - 1) * ‖WithLp.toLp 2 a‖` for both real and `[RCLike 𝕜]` scalar
   families.
2. **Explicit Rademacher type `2` of `PiLp r` (`2 ≤ r < ∞`) and `PiLp ∞`**: combining
   `rademacherMoment_mono_exponent`, coordinatewise hypercontractive Khintchine bounds, and reverse
   Minkowski (`ℓ_{r/2}` triangle inequality) establishes `HasType (PiLp r (fun _ : ι ↦ 𝕜)) 2` with
   constant `√(r.toReal - 1)`. Transporting along `PiLp.idCLE` yields type `2` constants `√N`,
   `√(r - 1) * N^(1 / r)` (`r ≥ 2`), `e * √(log N - 1)` for `N ≥ 8` (at `r = log N`), and
   `< √(2 e² log n)` on `Fin (n.choose 2)`, together with a `[Fin k → Bool]` lower-bound
   obstruction showing the `√(log N)` growth cannot be improved to a dimension-independent
   constant.
3. **Discrete Maurey's empirical method**: for any space `E` with `HasType E 2 T`, every finite
   convex combination `z = ∑ k, w k • t k` admits a `d`-term empirical average whose distance to
   `z` is at most `2 * T / √d * √(∑ k, w k * ‖t k - z‖ ^ 2)`, hence at most `4 * R * T / √d`
   whenever `∀ k, ‖t k‖ ≤ R`.

## Main results

* `PaperLib.NormedSpace.scalar_rademacherMoment_le_sqrt_sub_one_mul`,
  `PaperLib.NormedSpace.scalar_rademacherMoment_rclike_le_sqrt_sub_one_mul`: explicit-constant
  scalar Khintchine bounds `R_q(a) ≤ √(q - 1) * ‖a‖_2` for `q ≥ 2`.
* `PaperLib.NormedSpace.hasType_two_piLp_rclike_of_le`,
  `PaperLib.NormedSpace.hasType_two_piLp_of_le`: explicit Rademacher type `2` constant
  `√(r.toReal - 1)` for finite `PiLp r` (`2 ≤ r < ∞`).
* `PaperLib.NormedSpace.hasType_two_piLp_top`,
  `PaperLib.NormedSpace.hasType_two_piLp_top_of_rpow`,
  `PaperLib.NormedSpace.hasType_two_piLp_top_of_eight_le`,
  `PaperLib.NormedSpace.hasType_two_piLp_top_choose_two`: quantitative Rademacher type `2`
  bounds for `PiLp ∞`.
* `PaperLib.NormedSpace.sqrt_le_of_hasType_two_piLp_top_boolCube`,
  `PaperLib.NormedSpace.not_exists_uniform_hasType_two_piLp_top`: `√(log N)` lower bound and
  uniform type `2` obstruction for `PiLp ∞`.
* `PaperLib.NormedSpace.exists_empiricalAvg_dist_le`,
  `PaperLib.NormedSpace.exists_empiricalAvg_dist_le_of_norm_le`: discrete Maurey empirical
  approximation theorems.

## References

* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016),
  2nd ed., Springer, Ch. 6, ISBN 3-319-31557-9.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach
  spaces*][Hytonen_VanNeerven_Veraar_Wies_2016] (2016), Springer Cham, Ch. 6,
  doi:10.1007/978-3-319-48520-1, ISBN 978-3-319-48520-1.

## Tags

Khintchine inequality, hypercontractivity, Rademacher type, Maurey empirical method, Banach space
-/

public section

noncomputable section

open Finset TauCeti
open scoped BigOperators ENNReal NNReal

namespace PaperLib.NormedSpace

/-! ### Section 1: Explicit-Constant Scalar Khintchine Inequalities for `q ≥ 2` -/

section HypercontractiveKhintchine

private def boolEquivUnitsInt : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma boolEquivUnitsInt_cast (b : Bool) :
    ((boolEquivUnitsInt b : ℤ) : ℝ) = CommunicationComplexity.boolSign b := by
  cases b <;> simp [boolEquivUnitsInt, CommunicationComplexity.boolSign_false,
    CommunicationComplexity.boolSign_true]

private lemma cubeExpect_eq_expect_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℤˣ) → ℝ) :
    BooleanFunction.cubeExpect (fun x : ι → Bool ↦ g (fun i ↦ boolEquivUnitsInt (x i))) =
      𝔼 ε : ι → ℤˣ, g ε := by
  let _inst := BooleanFunction.instFintypeBoolCube (ι := ι)
  rw [BooleanFunction.cubeExpect_eq_expect]
  exact Fintype.expect_equiv (Equiv.piCongrRight fun _ : ι ↦ boolEquivUnitsInt) _ g fun _ ↦ rfl

/-- **Explicit-constant hypercontractive scalar Khintchine inequality over `ℝ`.** For any finite
real family `a : ι → ℝ` and any exponent `q ≥ 2`,
`R_q(a) ≤ √(q - 1) * ‖WithLp.toLp 2 a‖`. -/
theorem scalar_rademacherMoment_le_sqrt_sub_one_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 2 ≤ q) (a : ι → ℝ) :
    rademacherMoment q a ≤ √(q - 1) * ‖WithLp.toLp 2 a‖ := by
  let f : (ι → Bool) → ℝ := fun x ↦ ∑ i : ι, a i * CommunicationComplexity.boolSign (x i)
  have hf_eq : f = fun x ↦ 0 + ∑ i : ι, a i * CommunicationComplexity.boolSign (x i) :=
    funext fun _ ↦ (zero_add _).symm
  have hf_deg : BooleanFunction.HasFourierDegreeLE 1 f := by
    rw [BooleanFunction.hasFourierDegreeLE_iff]
    intro S hS
    have hfun : f = fun x ↦ ∑ i : ι, a i * BooleanFunction.walshChar {i} x := funext fun x ↦
      sum_congr rfl fun i _ ↦ by rw [BooleanFunction.walshChar_singleton]
    rw [hfun, BooleanFunction.fourierCoeff_sum]
    exact sum_eq_zero fun i _ ↦ by
      rw [BooleanFunction.fourierCoeff_smul,
        BooleanFunction.hasFourierDegreeLE_walshChar (d := 1) (S := {i}) (by simp) S hS, mul_zero]
  have hbb := hf_deg.cubeLpNorm_le_two hq
  have hnorm2 : BooleanFunction.cubeLpNorm 2 f = ‖WithLp.toLp 2 a‖ := by
    have hsq : BooleanFunction.cubeLpNorm 2 f ^ 2 = ‖WithLp.toLp 2 a‖ ^ 2 := by
      rw [BooleanFunction.cubeLpNorm_two_sq, hf_eq, BooleanFunction.cubeExpect_affine_sq,
        PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (BooleanFunction.cubeLpNorm_nonneg 2 f), hsq,
      Real.sqrt_sq (PiLp.norm_nonneg' _)]
  have hnormq : BooleanFunction.cubeLpNorm q f = rademacherMoment q a := by
    rw [BooleanFunction.cubeLpNorm_def, rademacherMoment_def]
    congr 1
    have hpt : (fun x : ι → Bool ↦ |f x| ^ q) =
        fun x ↦ ‖∑ i : ι, (boolEquivUnitsInt (x i)) • a i‖ ^ q := funext fun x ↦ by
      congr 1
      rw [Real.norm_eq_abs]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, boolEquivUnitsInt_cast, mul_comm]
    rw [hpt]
    exact cubeExpect_eq_expect_units (fun ε ↦ ‖∑ i : ι, ε i • a i‖ ^ q)
  have hrpow : (q - 1) ^ ((1 : ℝ) / 2) = √(q - 1) := by
    rw [Real.sqrt_eq_rpow, one_div]
  simpa only [hnormq, hnorm2, Nat.cast_one, hrpow] using hbb

private lemma expect_add_rpow_div_le {α : Type*} [Fintype α] [Nonempty α]
    {s : ℝ} (hs : 1 ≤ s) (u v : α → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    (𝔼 a : α, (u a + v a) ^ s) ^ (1 / s) ≤
      (𝔼 a : α, u a ^ s) ^ (1 / s) + (𝔼 a : α, v a ^ s) ^ (1 / s) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hscale (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
      (𝔼 a : α, g a ^ s) ^ (1 / s) =
        ((∑ a : α, g a ^ s) ^ (1 / s)) / ((Fintype.card α : ℝ) ^ (1 / s)) := by
    rw [Fintype.expect_eq_sum_div_card,
      Real.div_rpow (sum_nonneg fun a _ ↦ Real.rpow_nonneg (hg a) s) hcard_pos.le]
  rw [hscale (fun a ↦ u a + v a) (fun a ↦ add_nonneg (hu a) (hv a)),
    hscale u hu, hscale v hv, ← add_div]
  exact div_le_div_of_nonneg_right
    (Real.Lp_add_le_of_nonneg (s := univ) hs (fun a _ ↦ hu a) (fun a _ ↦ hv a))
    (Real.rpow_nonneg hcard_pos.le _)

private lemma expect_sq_sum_units_rpow_half_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 2 ≤ q) (b : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, ((∑ i : ι, ε i • b i) ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) ≤
      (q - 1) * ∑ i : ι, b i ^ 2 := by
  have hq_sub : 0 ≤ q - 1 := by linarith
  have hsum : (fun ε : ι → ℤˣ ↦ ((∑ i : ι, ε i • b i) ^ 2) ^ (q / 2)) =
      fun ε ↦ ‖∑ i : ι, ε i • b i‖ ^ q := funext fun ε ↦ by
    rw [← sq_abs, ← Real.rpow_two (|∑ i, ε i • b i|), ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hrpow : (𝔼 ε : ι → ℤˣ, ((∑ i : ι, ε i • b i) ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) =
      rademacherMoment q b ^ 2 := by
    rw [rademacherMoment_def, ← Real.rpow_two, ← Real.rpow_mul
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hsum]
    congr 1; ring
  have hpow := pow_le_pow_left₀ (rademacherMoment_nonneg _ _)
    (scalar_rademacherMoment_le_sqrt_sub_one_mul hq b) 2
  rw [mul_pow, Real.sq_sqrt hq_sub, PiLp.norm_sq_eq_of_L2] at hpow
  simpa only [hrpow, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hpow

/-- **Explicit-constant hypercontractive scalar Khintchine inequality over `ℝ` or `ℂ`.** For any
finite scalar family `a : ι → 𝕜` (`[RCLike 𝕜]`) and any exponent `q ≥ 2`,
`R_q(a) ≤ √(q - 1) * ‖WithLp.toLp 2 a‖`. -/
theorem scalar_rademacherMoment_rclike_le_sqrt_sub_one_mul {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] {q : ℝ} (hq : 2 ≤ q) (a : ι → 𝕜) :
    rademacherMoment q a ≤ √(q - 1) * ‖WithLp.toLp 2 a‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [rademacherMoment_of_isEmpty (by linarith : q ≠ 0)]
    positivity
  have hs : 1 ≤ q / 2 := by linarith
  have hq_sub : 0 ≤ q - 1 := by linarith
  let u : (ι → ℤˣ) → ℝ := fun ε ↦ (∑ i : ι, ε i • RCLike.re (a i)) ^ 2
  let v : (ι → ℤˣ) → ℝ := fun ε ↦ (∑ i : ι, ε i • RCLike.im (a i)) ^ 2
  have hpt_rpow : ∀ ε : ι → ℤˣ, ‖∑ i : ι, ε i • a i‖ ^ q = (u ε + v ε) ^ (q / 2) := fun ε ↦ by
    have hnorm_sq : ‖∑ i : ι, ε i • a i‖ ^ 2 = u ε + v ε := by
      rw [RCLike.norm_sq_eq_def]
      have hre : RCLike.re (∑ i : ι, ε i • a i) = ∑ i : ι, ε i • RCLike.re (a i) := by
        simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, map_sum, RCLike.smul_re,
          smul_eq_mul]
      have him : RCLike.im (∑ i : ι, ε i • a i) = ∑ i : ι, ε i • RCLike.im (a i) := by
        simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, map_sum, RCLike.smul_im,
          smul_eq_mul]
      dsimp only [u, v]
      rw [hre, him, sq, sq]
    rw [← hnorm_sq, ← Real.rpow_two (‖∑ i : ι, ε i • a i‖), ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  have hsq_a : rademacherMoment q a ^ 2 ≤ (√(q - 1) * ‖WithLp.toLp 2 a‖) ^ 2 := by
    have hlhs : rademacherMoment q a ^ 2 =
        (𝔼 ε : ι → ℤˣ, (u ε + v ε) ^ (q / 2)) ^ (1 / (q / 2)) := by
      rw [rademacherMoment_def, ← Real.rpow_two, ← Real.rpow_mul
        (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      simp_rw [hpt_rpow]
      congr 1; ring
    rw [hlhs]
    calc (𝔼 ε : ι → ℤˣ, (u ε + v ε) ^ (q / 2)) ^ (1 / (q / 2))
        ≤ (𝔼 ε : ι → ℤˣ, u ε ^ (q / 2)) ^ (1 / (q / 2)) +
            (𝔼 ε : ι → ℤˣ, v ε ^ (q / 2)) ^ (1 / (q / 2)) :=
          expect_add_rpow_div_le hs u v (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      _ ≤ (q - 1) * ∑ i : ι, RCLike.re (a i) ^ 2 +
            (q - 1) * ∑ i : ι, RCLike.im (a i) ^ 2 :=
          add_le_add (expect_sq_sum_units_rpow_half_le hq _)
            (expect_sq_sum_units_rpow_half_le hq _)
      _ = (q - 1) * ∑ i : ι, (RCLike.re (a i) ^ 2 + RCLike.im (a i) ^ 2) := by
          rw [← mul_add, ← sum_add_distrib]
      _ = (√(q - 1) * ‖WithLp.toLp 2 a‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hq_sub, PiLp.norm_sq_eq_of_L2]
          congr 1
          refine sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.norm_sq_eq_def, sq, sq, PiLp.toLp_apply]
  exact (sq_le_sq₀ (rademacherMoment_nonneg _ _) (by positivity)).1 hsq_a

end HypercontractiveKhintchine

/-! ### Section 2: Rademacher Type `2` of Finite `PiLp r` and `PiLp ∞` -/

section TypeTwoPiLp

private lemma sum_lp_le_sum {ι κ : Type*} [Fintype ι] (t : Finset κ) (f : κ → ι → ℝ)
    (hf : ∀ k i, 0 ≤ f k i) {s : ℝ} (hs : 1 ≤ s) :
    (∑ i : ι, (∑ k ∈ t, f k i) ^ s) ^ (1 / s) ≤ ∑ k ∈ t, (∑ i : ι, f k i ^ s) ^ (1 / s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    simp [one_div, Real.zero_rpow hs0.ne', Real.zero_rpow (inv_ne_zero hs0.ne')]
  | insert a t ha ih =>
    simp_rw [sum_insert ha]
    have hadd := Real.Lp_add_le_of_nonneg (s := (univ : Finset ι))
      (f := f a) (g := fun i ↦ ∑ k ∈ t, f k i) hs
      (fun i _ ↦ hf a i) (fun i _ ↦ sum_nonneg fun k _ ↦ hf k i)
    exact hadd.trans (add_le_add le_rfl ih)

/-- **Explicit Rademacher type `2` of finite `PiLp r` (`2 ≤ r < ∞`) over `ℝ` or `ℂ`.**
For any finite index type `ι` and `2 ≤ r < ∞`, `PiLp r (fun _ : ι ↦ 𝕜)` has Rademacher type `2`
with constant `√(r.toReal - 1)`. -/
theorem hasType_two_piLp_rclike_of_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr_top : r ≠ ∞) :
    HasType (PiLp r (fun _ : ι ↦ 𝕜)) 2 (NNReal.mk √(r.toReal - 1) (Real.sqrt_nonneg _)) := by
  rw [hasType_iff]
  intro n x
  rw [NNReal.coe_mk]
  let p : ℝ := r.toReal
  have hp2 : 2 ≤ p := by simpa [p] using ENNReal.toReal_mono hr_top hr2
  have hp_pos : 0 < p := by linarith
  have hs : 1 ≤ p / 2 := by linarith
  have hs_pos : 0 < p / 2 := by linarith
  have hmono : rademacherSecondMoment x ≤ rademacherMoment p x := by
    rw [← rademacherMoment_two]
    exact rademacherMoment_mono_exponent two_pos hp2 x
  have hrhs_nn : 0 ≤ √(p - 1) * ‖WithLp.toLp 2 x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (PiLp.norm_nonneg' _)
  suffices hpow : rademacherMoment p x ^ p ≤ (√(p - 1) * ‖WithLp.toLp 2 x‖) ^ p by
    have hle : rademacherMoment p x ≤ √(p - 1) * ‖WithLp.toLp 2 x‖ :=
      (Real.rpow_le_rpow_iff (rademacherMoment_nonneg _ _) hrhs_nn hp_pos).1 hpow
    exact hmono.trans hle
  -- Step 1: Exchange the Rademacher expectation with the coordinate sum over `ι`.
  rw [rademacherMoment_rpow]
  have hnorm_sum : (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • x k‖ ^ p) =
      ∑ i : ι, rademacherMoment p (fun k ↦ (x k).ofLp i) ^ p := by
    have hterm : ∀ ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • x k‖ ^ p =
        ∑ i : ι, ‖∑ k : Fin n, ε k • (x k).ofLp i‖ ^ p := fun ε ↦ by
      rw [PiLp.norm_rpow_eq_sum hp_pos]
      refine sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply, WithLp.ofLp_smul]
    simp_rw [hterm, expect_sum_comm, rademacherMoment_rpow]
  -- Step 2: Apply the hypercontractive scalar Khintchine bound coordinatewise.
  have hcoord : ∀ i : ι, rademacherMoment p (fun k ↦ (x k).ofLp i) ^ p ≤
      √(p - 1) ^ p * (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2) := fun i ↦ by
    have hsc := scalar_rademacherMoment_rclike_le_sqrt_sub_one_mul hp2 (fun k ↦ (x k).ofLp i)
    have hnorm2 : ‖WithLp.toLp 2 (fun k ↦ (x k).ofLp i)‖ =
        (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    rw [hnorm2] at hsc
    have hpow_sc := Real.rpow_le_rpow (rademacherMoment_nonneg _ _) hsc hp_pos.le
    rw [Real.mul_rpow (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hpow_sc
    simpa only [one_div, inv_mul_eq_div] using hpow_sc
  -- Step 3: Reverse the sums via Minkowski's inequality in `ℓ_{p / 2}(ι)`.
  have hmink : (∑ i : ι, (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) ≤
      ∑ k : Fin n, ‖x k‖ ^ 2 := by
    calc (∑ i : ι, (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2)) ^ (1 / (p / 2))
        ≤ ∑ k : Fin n, (∑ i : ι, (‖(x k).ofLp i‖ ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) :=
          sum_lp_le_sum univ (fun k i ↦ ‖(x k).ofLp i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hs
      _ = ∑ k : Fin n, ‖x k‖ ^ 2 := by
          refine sum_congr rfl fun k _ ↦ ?_
          have hsum_eq : ∑ i : ι, (‖(x k).ofLp i‖ ^ 2) ^ (p / 2) = ‖x k‖ ^ p := by
            rw [PiLp.norm_rpow_eq_sum hp_pos]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
          rw [hsum_eq, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_two]
          congr 1; field_simp [hp_pos.ne']
  have hmink_rpow : ∑ i : ι, (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2) ≤
      ‖WithLp.toLp 2 x‖ ^ p := by
    have hr := Real.rpow_le_rpow
      (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦
        sq_nonneg _) _) _) hmink hs_pos.le
    rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦
      sq_nonneg _) _), one_div_mul_cancel hs_pos.ne', Real.rpow_one] at hr
    have hx2 : ‖WithLp.toLp 2 x‖ = (∑ k : Fin n, ‖x k‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    rw [hx2, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa only [one_div, inv_mul_eq_div] using hr
  calc (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • x k‖ ^ p)
      = ∑ i : ι, rademacherMoment p (fun k ↦ (x k).ofLp i) ^ p := hnorm_sum
    _ ≤ ∑ i : ι, √(p - 1) ^ p * (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2) :=
        sum_le_sum fun i _ ↦ hcoord i
    _ = √(p - 1) ^ p * ∑ i : ι, (∑ k : Fin n, ‖(x k).ofLp i‖ ^ 2) ^ (p / 2) :=
        (mul_sum _ _ _).symm
    _ ≤ √(p - 1) ^ p * ‖WithLp.toLp 2 x‖ ^ p :=
        mul_le_mul_of_nonneg_left hmink_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    _ = (√(p - 1) * ‖WithLp.toLp 2 x‖) ^ p :=
        (Real.mul_rpow (Real.sqrt_nonneg _) (PiLp.norm_nonneg' _)).symm

/-- **Explicit Rademacher type `2` of finite `PiLp r` (`2 ≤ r < ∞`) over `ℝ`.**
For any finite index type `ι` and `2 ≤ r < ∞`, `PiLp r (fun _ : ι ↦ ℝ)` has Rademacher type `2`
with constant `√(r.toReal - 1)`. -/
theorem hasType_two_piLp_of_le {ι : Type*} [Fintype ι] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr2 : 2 ≤ r) (hr_top : r ≠ ∞) :
    HasType (PiLp r (fun _ : ι ↦ ℝ)) 2 (NNReal.mk √(r.toReal - 1) (Real.sqrt_nonneg _)) :=
  hasType_two_piLp_rclike_of_le hr2 hr_top

/-- **Rademacher type `2` of `PiLp ∞` with constant `√|ι|`.** For every finite index type `ι`,
`PiLp ∞ (fun _ : ι ↦ ℝ)` has Rademacher type `2` with constant `√(Fintype.card ι)`. -/
theorem hasType_two_piLp_top {ι : Type*} [Fintype ι] :
    HasType (PiLp ∞ (fun _ : ι ↦ ℝ)) 2
      (NNReal.mk √(Fintype.card ι : ℝ) (Real.sqrt_nonneg _)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [hasType_iff]
    intro n y
    have hsum0 : y = 0 := funext fun k ↦ Subsingleton.elim _ _
    rw [hsum0, rademacherSecondMoment_zero]
    positivity
  · let U : PiLp ∞ (fun _ : ι ↦ ℝ) ≃L[ℝ] PiLp 2 (fun _ : ι ↦ ℝ) := PiLp.idCLE ℝ ι ∞ 2
    have h2 : HasType (PiLp 2 (fun _ : ι ↦ ℝ)) 2 1 := hasType_two_of_innerProductSpace ℝ _
    have hT := h2.of_continuousLinearEquiv U
    have hC : ‖(U.symm : PiLp 2 (fun _ : ι ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : ι ↦ ℝ))‖₊ * 1 *
        ‖(U : PiLp ∞ (fun _ : ι ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : ι ↦ ℝ))‖₊ =
        NNReal.mk √(Fintype.card ι : ℝ) (Real.sqrt_nonneg _) := by
      apply NNReal.eq
      simp only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, NNReal.coe_mk, U,
        PiLp.idCLE_symm, PiLp.coe_idCLE,
        PiLp.norm_idCLM_of_le (by simp : (2 : ℝ≥0∞) ≤ ∞),
        PiLp.norm_idCLM_of_lt (by simp : (2 : ℝ≥0∞) < ∞)]
      simp [Real.sqrt_eq_rpow]
    exact hT.mono_const hC.le

/-- **Quantitative `ℓ_r`-interpolation Rademacher type `2` of `PiLp ∞`.** For any nonempty finite
index type `ι` and any `r ≥ 2`, `PiLp ∞ (fun _ : ι ↦ ℝ)` has Rademacher type `2` with constant
`√(r - 1) * (Fintype.card ι : ℝ) ^ (1 / r)`. -/
theorem hasType_two_piLp_top_of_rpow {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ} (hr : 2 ≤ r) :
    HasType (PiLp ∞ (fun _ : ι ↦ ℝ)) 2
      (NNReal.mk (√(r - 1) * (Fintype.card ι : ℝ) ^ (1 / r)) (by positivity)) := by
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : Fact (1 ≤ p) := ⟨by
    simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ r)⟩
  have hp2 : 2 ≤ p := by
    simpa only [p, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = r := ENNReal.toReal_ofReal (by linarith)
  have htype_p : HasType (PiLp p (fun _ : ι ↦ ℝ)) 2
      (NNReal.mk √(p.toReal - 1) (Real.sqrt_nonneg _)) :=
    hasType_two_piLp_of_le hp2 hp_top
  let U : PiLp ∞ (fun _ : ι ↦ ℝ) ≃L[ℝ] PiLp p (fun _ : ι ↦ ℝ) := PiLp.idCLE ℝ ι ∞ p
  have hT := htype_p.of_continuousLinearEquiv U
  have hC : ‖(U.symm : PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : ι ↦ ℝ))‖₊ *
      NNReal.mk √(p.toReal - 1) (Real.sqrt_nonneg _) *
      ‖(U : PiLp ∞ (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ))‖₊ =
      NNReal.mk (√(r - 1) * (Fintype.card ι : ℝ) ^ (1 / r)) (by positivity) := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_mk, U,
      PiLp.idCLE_symm, PiLp.coe_idCLE,
      PiLp.norm_idCLM_of_le (le_top : p ≤ ∞),
      PiLp.norm_idCLM_of_lt (lt_top_iff_ne_top.mpr hp_top),
      ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, hp_toReal, one_div,
      one_mul]
  exact hT.mono_const hC.le

/-- **Logarithmic Rademacher type `2` of `PiLp ∞` for `|ι| ≥ 8`.** Evaluating
`hasType_two_piLp_top_of_rpow` at `r = Real.log |ι|` yields Rademacher type `2` with constant
`e * √(Real.log |ι| - 1)`. -/
theorem hasType_two_piLp_top_of_eight_le {ι : Type*} [Fintype ι] (hN : 8 ≤ Fintype.card ι) :
    HasType (PiLp ∞ (fun _ : ι ↦ ℝ)) 2
      (NNReal.mk (Real.exp 1 * √(Real.log (Fintype.card ι : ℝ) - 1)) (by positivity)) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hN_ge : (8 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hexp2 : Real.exp 2 < (Fintype.card ι : ℝ) := by
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      _ < 2.7182818286 * 2.7182818286 := by nlinarith [Real.exp_pos 1]
      _ < 8 := by norm_num
      _ ≤ (Fintype.card ι : ℝ) := hN_ge
  have hr2 : 2 ≤ Real.log (Fintype.card ι : ℝ) :=
    (Real.le_log_iff_exp_le hN_pos).2 hexp2.le
  have hlog_ne : Real.log (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hT := hasType_two_piLp_top_of_rpow (ι := ι) hr2
  have hC : NNReal.mk (√(Real.log (Fintype.card ι : ℝ) - 1) *
        (Fintype.card ι : ℝ) ^ (1 / Real.log (Fintype.card ι : ℝ))) (by positivity) =
      NNReal.mk (Real.exp 1 * √(Real.log (Fintype.card ι : ℝ) - 1)) (by positivity) := by
    apply NNReal.eq
    have hrpow : (Fintype.card ι : ℝ) ^ (1 / Real.log (Fintype.card ι : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hN_pos, mul_one_div_cancel hlog_ne]
    simp only [NNReal.coe_mk]
    rw [hrpow, mul_comm]
  exact hT.mono_const hC.le

/-- **Sub-logarithmic Rademacher type `2` on `PiLp ∞ (Fin (n.choose 2))`.** For every `n ≥ 2`,
`PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)` has Rademacher type `2` with constant
`T < √(2 * e^2 * log n)`. -/
theorem hasType_two_piLp_top_choose_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : ℝ≥0, HasType (PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)) 2 T ∧
      (T : ℝ) < √(2 * Real.exp 1 ^ 2 * Real.log n) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0.6931471803 < Real.log (n : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hn2)
  have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  by_cases h8 : n.choose 2 < 8
  · refine ⟨NNReal.mk √((n.choose 2 : ℕ) : ℝ) (Real.sqrt_nonneg _), ?_, ?_⟩
    · simpa only [Fintype.card_fin] using hasType_two_piLp_top (ι := Fin (n.choose 2))
    · have hchoose_lt : ((n.choose 2 : ℕ) : ℝ) < 8 := by exact_mod_cast h8
      have hlt : ((n.choose 2 : ℕ) : ℝ) < 2 * Real.exp 1 ^ 2 * Real.log n := by
        have hnum : (8 : ℝ) < 2 * (2.7182818283 : ℝ) ^ 2 * 0.6931471803 := by norm_num
        have hexp_sq : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
        have hmul : 2 * (2.7182818283 : ℝ) ^ 2 * 0.6931471803 <
            2 * Real.exp 1 ^ 2 * Real.log n := by nlinarith
        linarith
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hlt
  · push Not at h8
    refine ⟨NNReal.mk (Real.exp 1 * √(Real.log ((n.choose 2 : ℕ) : ℝ) - 1)) (by positivity),
      ?_, ?_⟩
    · simpa only [Fintype.card_fin] using
        hasType_two_piLp_top_of_eight_le (ι := Fin (n.choose 2)) (by simpa using h8)
    · have hc_ge : (8 : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast h8
      have hc_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by linarith
      have hc_le_sq : n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hlog_le : Real.log ((n.choose 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        calc Real.log ((n.choose 2 : ℕ) : ℝ)
            ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hc_pos (by exact_mod_cast hc_le_sq)
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have hlog_ge : 1 ≤ Real.log ((n.choose 2 : ℕ) : ℝ) := by
        have hexp_lt : Real.exp 1 < ((n.choose 2 : ℕ) : ℝ) :=
          Real.exp_one_lt_d9.trans_le (by linarith)
        exact (Real.le_log_iff_exp_le hc_pos).2 hexp_lt.le
      have hsq_eq : Real.exp 1 * √(Real.log ((n.choose 2 : ℕ) : ℝ) - 1) =
          √(Real.exp 1 ^ 2 * (Real.log ((n.choose 2 : ℕ) : ℝ) - 1)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]
      rw [NNReal.coe_mk, hsq_eq]
      refine Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hlog_ge)) ?_
      have hexp_sq_pos : 0 < Real.exp 1 ^ 2 := sq_pos_of_pos (Real.exp_pos 1)
      have hlt_log : Real.log ((n.choose 2 : ℕ) : ℝ) - 1 < 2 * Real.log (n : ℝ) := by linarith
      exact (mul_lt_mul_of_pos_left hlt_log hexp_sq_pos).trans_eq (by ring)

-- Concrete sanity check on `PiLp ∞ (Fin 10) ℝ` realizing `e * √(log 10 - 1)` Rademacher type `2`.
example :
    HasType (PiLp ∞ (fun _ : Fin 10 ↦ ℝ)) 2
      (NNReal.mk (Real.exp 1 * √(Real.log 10 - 1)) (by positivity)) := by
  simpa using hasType_two_piLp_top_of_eight_le (ι := Fin 10) (by decide)

/-- **Logarithmic sharpness lower bound on `PiLp ∞ (Fin k → Bool)`.** Using the `k` coordinate-sign
vectors `y i = (x ↦ boolSign (x i))` in `PiLp ∞ (Fin k → Bool)`, every Rademacher type `2`
constant `C` satisfies `√k ≤ C`. -/
theorem sqrt_le_of_hasType_two_piLp_top_boolCube (k : ℕ) {C : ℝ≥0}
    (hC : HasType (PiLp ∞ (fun _ : (Fin k → Bool) ↦ ℝ)) 2 C) :
    √k ≤ (C : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let y : Fin k → PiLp ∞ (fun _ : (Fin k → Bool) ↦ ℝ) :=
    fun i ↦ WithLp.toLp ∞ (fun x : Fin k → Bool ↦ CommunicationComplexity.boolSign (x i))
  have hy_norm : ∀ i : Fin k, ‖y i‖ = 1 := fun i ↦ by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
    · simp [y, Real.norm_eq_abs, CommunicationComplexity.abs_boolSign]
    · have hx0 : (1 : ℝ) = ‖(y i).ofLp (fun _ ↦ false)‖ := by
        simp [y, CommunicationComplexity.boolSign_false]
      exact hx0.symm ▸ le_ciSup (f := fun x : Fin k → Bool ↦ ‖(y i).ofLp x‖)
        (Set.Finite.bddAbove (Set.finite_range _)) (fun _ ↦ false)
  have h2norm : ‖WithLp.toLp 2 y‖ = √k := by
    rw [PiLp.norm_eq_of_L2]
    simp [hy_norm]
  have habs_unit : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hrad : rademacherSecondMoment y = k := by
    have hpt : ∀ ε : Fin k → ℤˣ, ‖∑ i : Fin k, ε i • y i‖ = k := fun ε ↦ by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
      · calc ‖(∑ i : Fin k, ε i • y i).ofLp x‖
            = |∑ i : Fin k, ((ε i : ℤ) : ℝ) * CommunicationComplexity.boolSign (x i)| := by
              rw [WithLp.ofLp_sum]
              simp [y, Real.norm_eq_abs, Finset.sum_apply, WithLp.ofLp_smul, Units.smul_def]
          _ ≤ ∑ i : Fin k, |((ε i : ℤ) : ℝ) * CommunicationComplexity.boolSign (x i)| :=
              abs_sum_le_sum_abs _ _
          _ = k := by
              simp [abs_mul, CommunicationComplexity.abs_boolSign, habs_unit]
      · let xε : Fin k → Bool := fun i ↦ decide (ε i = -1)
        have hxε : ‖(∑ i : Fin k, ε i • y i).ofLp xε‖ = k := by
          have hterm : ∀ i : Fin k,
              ((ε i : ℤ) : ℝ) * CommunicationComplexity.boolSign (xε i) = 1 := fun i ↦ by
            rcases Int.units_eq_one_or (ε i) with h1 | hm1
            · simp [xε, h1, CommunicationComplexity.boolSign_false]
            · simp [xε, hm1, CommunicationComplexity.boolSign_true]
          rw [WithLp.ofLp_sum]
          simp [y, Finset.sum_apply, WithLp.ofLp_smul, Units.smul_def, hterm]
        exact hxε ▸ le_ciSup (f := fun x : Fin k → Bool ↦ ‖(∑ i : Fin k, ε i • y i).ofLp x‖)
          (Set.Finite.bddAbove (Set.finite_range _)) xε
    rw [rademacherSecondMoment_def]
    simp [hpt]
  have hle := hC.rademacherSecondMoment_le y
  rw [hrad, h2norm] at hle
  have hk_pos : (0 : ℝ) < √k := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  have hk_sq : (k : ℝ) = √k * √k := (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
  nth_rw 1 [hk_sq] at hle
  exact le_of_mul_le_mul_right hle hk_pos

/-- **Sharpness obstruction for `PiLp ∞`.** No uniform Rademacher type `2` constant `C : ℝ≥0`
holds across all finite dimensions `PiLp ∞ (Fin n) ℝ`. -/
theorem not_exists_uniform_hasType_two_piLp_top :
    ¬ ∃ C : ℝ≥0, ∀ n : ℕ, HasType (PiLp ∞ (fun _ : Fin n ↦ ℝ)) 2 C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((C : ℝ) ^ 2)
  have hCk : HasType (PiLp ∞ (fun _ : (Fin k → Bool) ↦ ℝ)) 2 C := by
    let e := Fintype.equivFin (Fin k → Bool)
    let U : PiLp ∞ (fun _ : (Fin k → Bool) ↦ ℝ) ≃ₗᵢ[ℝ]
        PiLp ∞ (fun _ : Fin (Fintype.card (Fin k → Bool)) ↦ ℝ) :=
      LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ e
    exact (hC (Fintype.card (Fin k → Bool))).of_linearIsometry U.toLinearIsometry
  have hsqrt := sqrt_le_of_hasType_two_piLp_top_boolCube k hCk
  have hsq : (k : ℝ) ≤ (C : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg k) hsqrt 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg k)] at this
  linarith

end TypeTwoPiLp

/-! ### Section 3: Discrete Maurey's Empirical Method -/

section MaureyEmpirical

private lemma sum_pi_prod_eq_one {d m : ℕ} (w : Fin m → ℝ) (hw1 : ∑ k : Fin m, w k = 1) :
    ∑ a : Fin d → Fin m, (∏ s : Fin d, w (a s)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin d) (k : Fin m) ↦ w k)]
  simp [hw1]

private lemma sum_pi_prod_smul_coord {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {d m : ℕ} (w : Fin m → ℝ) (hw1 : ∑ k : Fin m, w k = 1) (s₀ : Fin d) (φ : Fin m → M) :
    ∑ a : Fin d → Fin m, (∏ s : Fin d, w (a s)) • φ (a s₀) = ∑ k : Fin m, w k • φ k := by
  let e : (Fin d → Fin m) ≃ Fin m × ({s : Fin d // s ≠ s₀} → Fin m) :=
    Equiv.funSplitAt s₀ (Fin m)
  rw [Fintype.sum_equiv e _ (fun p ↦ (w p.1 * ∏ s : {s : Fin d // s ≠ s₀}, w (p.2 s)) • φ p.1)]
  · rw [Fintype.sum_prod_type]
    have hrest : ∑ b : {s : Fin d // s ≠ s₀} → Fin m,
        ∏ s : {s : Fin d // s ≠ s₀}, w (b s) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {s : Fin d // s ≠ s₀}) (k : Fin m) ↦ w k)]
      simp [hw1]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_comm (w k), mul_smul, ← sum_smul, hrest, one_smul]
  · intro a
    congr 1
    change ∏ s : Fin d, w (a s) =
      w (a s₀) * ∏ s : {s : Fin d // s ≠ s₀}, w (a s.1)
    rw [← Finset.mul_prod_erase (univ : Finset (Fin d)) (fun s ↦ w (a s)) (mem_univ s₀)]
    congr 1
    exact Finset.prod_subtype (univ.erase s₀) (p := fun s : Fin d ↦ s ≠ s₀)
      (fun s ↦ by simp) (fun s ↦ w (a s))

private def coordSwapEquiv {d m : ℕ} (ε : Fin d → ℤˣ) :
    (Fin d → Fin m) × (Fin d → Fin m) ≃ (Fin d → Fin m) × (Fin d → Fin m) where
  toFun p := (fun s ↦ if ε s = 1 then p.1 s else p.2 s,
    fun s ↦ if ε s = 1 then p.2 s else p.1 s)
  invFun p := (fun s ↦ if ε s = 1 then p.1 s else p.2 s,
    fun s ↦ if ε s = 1 then p.2 s else p.1 s)
  left_inv p := by
    ext s <;> (dsimp only; split_ifs <;> rfl)
  right_inv p := by
    ext s <;> (dsimp only; split_ifs <;> rfl)

private lemma coordSwapEquiv_prod_weights {d m : ℕ} (ε : Fin d → ℤˣ) (w : Fin m → ℝ)
    (a b : Fin d → Fin m) :
    (∏ s : Fin d, w ((coordSwapEquiv ε (a, b)).1 s)) *
        (∏ s : Fin d, w ((coordSwapEquiv ε (a, b)).2 s)) =
      (∏ s : Fin d, w (a s)) * (∏ s : Fin d, w (b s)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ ↦ ?_
  dsimp [coordSwapEquiv]
  split_ifs <;> ring

private lemma coordSwapEquiv_sub {E : Type*} [AddCommGroup E]
    {d m : ℕ} (ε : Fin d → ℤˣ) (t : Fin m → E) (a b : Fin d → Fin m) (s : Fin d) :
    t ((coordSwapEquiv ε (a, b)).1 s) - t ((coordSwapEquiv ε (a, b)).2 s) =
      ε s • (t (a s) - t (b s)) := by
  dsimp [coordSwapEquiv]
  rcases Int.units_eq_one_or (ε s) with h1 | hm1
  · simp [h1]
  · simp [hm1, Units.smul_def]

private lemma probWeights_sq_norm_le_sum_sub {α E : Type*} [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : α → ℝ) (hW0 : ∀ a, 0 ≤ W a)
    (hW1 : ∑ a : α, W a = 1) (u : α → E) (hu_mean : ∑ b : α, W b • u b = 0) (a : α) :
    ‖u a‖ ^ 2 ≤ ∑ b : α, W b * ‖u a - u b‖ ^ 2 := by
  have hrep : u a = ∑ b : α, W b • (u a - u b) := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hW1, one_smul, hu_mean, sub_zero]
  have hnorm : ‖u a‖ ≤ ∑ b : α, W b * ‖u a - u b‖ := by
    calc ‖u a‖ = ‖∑ b : α, W b • (u a - u b)‖ := congrArg norm hrep
      _ ≤ ∑ b : α, ‖W b • (u a - u b)‖ := norm_sum_le _ _
      _ = ∑ b : α, W b * ‖u a - u b‖ :=
          sum_congr rfl fun b _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hW0 b)]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset α)
    (fun b ↦ √(W b)) (fun b ↦ √(W b) * ‖u a - u b‖)
  have h1 : (∑ b : α, √(W b) * (√(W b) * ‖u a - u b‖)) = ∑ b : α, W b * ‖u a - u b‖ := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hW0 b)]
  have h2 : (∑ b : α, √(W b) ^ 2) = 1 := by
    simpa only [Real.sq_sqrt (hW0 _)] using hW1
  have h3 : (∑ b : α, (√(W b) * ‖u a - u b‖) ^ 2) = ∑ b : α, W b * ‖u a - u b‖ ^ 2 := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hW0 b)]
  rw [h1, h2, h3, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

private lemma productWeights_symm_expect_sq {E : Type*} [NormedAddCommGroup E]
    {d m : ℕ} (t : Fin m → E) (w : Fin m → ℝ) :
    let W : (Fin d → Fin m) → ℝ := fun a ↦ ∏ s : Fin d, w (a s)
    let u : (Fin d → Fin m) → E := fun a ↦ ∑ s : Fin d, t (a s)
    (∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2) =
      ∑ p : (Fin d → Fin m) × (Fin d → Fin m),
        W p.1 * W p.2 * rademacherSecondMoment (fun s ↦ t (p.1 s) - t (p.2 s)) ^ 2 := by
  intro W u
  have hsymm : ∀ ε : Fin d → ℤˣ,
      (∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2) =
        ∑ p : (Fin d → Fin m) × (Fin d → Fin m),
          W p.1 * W p.2 * ‖∑ s : Fin d, ε s • (t (p.1 s) - t (p.2 s))‖ ^ 2 := fun ε ↦ by
    refine Fintype.sum_equiv (coordSwapEquiv ε) _ _ fun p ↦ ?_
    have hsub_eq : u p.1 - u p.2 =
        ∑ s : Fin d, ε s • (t ((coordSwapEquiv ε p).1 s) - t ((coordSwapEquiv ε p).2 s)) := by
      dsimp only [u]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [coordSwapEquiv_sub, smul_smul, Int.units_mul_self, one_smul]
    rw [hsub_eq, ← coordSwapEquiv_prod_weights ε w p.1 p.2]
  have hexp := expect_congr (rfl : (univ : Finset (Fin d → ℤˣ)) = univ) fun ε _ ↦ hsymm ε
  rw [expect_const univ_nonempty, expect_sum_comm] at hexp
  rw [hexp]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_expect, rademacherSecondMoment_sq]

/-- **Discrete Maurey's empirical method.** In any real normed space `E` with Rademacher type `2`
constant `T`, every finite convex combination `z = ∑ k, w k • t k` admits a `d`-element empirical
sample `idx : Fin d → Fin m` satisfying
`‖(d : ℝ)⁻¹ • (∑ s : Fin d, t (idx s)) - z‖ ≤ 2 * (T : ℝ) / √d * √(∑ k, w k * ‖t k - z‖ ^ 2)`. -/
theorem exists_empiricalAvg_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} (hT : HasType E 2 T) {m d : ℕ} (hd : 0 < d) (t : Fin m → E) (w : Fin m → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (z : E) (hz : z = ∑ k, w k • t k) :
    ∃ idx : Fin d → Fin m,
      ‖(d : ℝ)⁻¹ • (∑ s : Fin d, t (idx s)) - z‖ ≤
        2 * (T : ℝ) / √d * √(∑ k, w k * ‖t k - z‖ ^ 2) := by
  -- Step 1: Form the product probability weights `W` and centered deviations `u`.
  let W : (Fin d → Fin m) → ℝ := fun a ↦ ∏ s : Fin d, w (a s)
  have hW0 : ∀ a, 0 ≤ W a := fun a ↦ prod_nonneg fun s _ ↦ hw0 (a s)
  have hW1 : ∑ a : Fin d → Fin m, W a = 1 := sum_pi_prod_eq_one w hw1
  let u : (Fin d → Fin m) → E := fun a ↦ ∑ s : Fin d, (t (a s) - z)
  have hu_mean : ∑ b : Fin d → Fin m, W b • u b = 0 := by
    have hswap : ∑ b : Fin d → Fin m, W b • u b =
        ∑ s : Fin d, ∑ b : Fin d → Fin m, W b • (t (b s) - z) := by
      simp_rw [u, smul_sum]
      exact sum_comm
    rw [hswap]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [sum_pi_prod_smul_coord w hw1 s (fun k ↦ t k - z)]
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul, ← hz, sub_self]
  let V : ℝ := ∑ k : Fin m, w k * ‖t k - z‖ ^ 2
  have hV0 : 0 ≤ V := sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) (sq_nonneg _)
  have hsum_single : ∑ a : Fin d → Fin m, W a * ∑ s : Fin d, ‖t (a s) - z‖ ^ 2 = (d : ℝ) * V := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have hcoord : ∀ s : Fin d,
        ∑ a : Fin d → Fin m, W a * ‖t (a s) - z‖ ^ 2 = V := fun s ↦ by
      simpa only [smul_eq_mul] using
        sum_pi_prod_smul_coord w hw1 s (fun k ↦ ‖t k - z‖ ^ 2)
    simp [hcoord]
  -- Step 2: Symmetrize `𝔼 ‖u‖²` via Jensen and Rademacher signs, then apply `HasType E 2 T`.
  have hexp_bound : ∑ a : Fin d → Fin m, W a * ‖u a‖ ^ 2 ≤
      4 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
    have h1 : ∑ a : Fin d → Fin m, W a * ‖u a‖ ^ 2 ≤
        ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2 := by
      calc ∑ a : Fin d → Fin m, W a * ‖u a‖ ^ 2
          ≤ ∑ a : Fin d → Fin m, W a * ∑ b : Fin d → Fin m, W b * ‖u a - u b‖ ^ 2 :=
            sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (probWeights_sq_norm_le_sum_sub W hW0 hW1 u hu_mean a)
                (hW0 a)
        _ = ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun b _ ↦ by ring
    have h2 : ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2 =
        ∑ p : (Fin d → Fin m) × (Fin d → Fin m),
          W p.1 * W p.2 * rademacherSecondMoment (fun s ↦ t (p.1 s) - t (p.2 s)) ^ 2 := by
      simpa only [u, sum_sub_distrib, sub_sub_sub_cancel_right] using
        productWeights_symm_expect_sq (d := d) (fun k ↦ t k - z) w
    have h3 : ∀ a b : Fin d → Fin m,
        rademacherSecondMoment (fun s ↦ t (a s) - t (b s)) ^ 2 ≤
          (T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (a s) - z‖ ^ 2 + 2 * ‖t (b s) - z‖ ^ 2) :=
      fun a b ↦ by
        have ht := hT.rademacherSecondMoment_le (fun s ↦ t (a s) - t (b s))
        have hsq := pow_le_pow_left₀ (rademacherSecondMoment_nonneg _) ht 2
        rw [mul_pow, PiLp.norm_sq_eq_of_L2] at hsq
        refine hsq.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) (sq_nonneg _))
        have htri : ‖t (a s) - t (b s)‖ ≤ ‖t (a s) - z‖ + ‖t (b s) - z‖ := by
          simpa only [sub_sub_sub_cancel_right] using norm_sub_le (t (a s) - z) (t (b s) - z)
        have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖t (a s) - z‖ - ‖t (b s) - z‖)]
    have h4 : ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 *
        ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (p.1 s) - z‖ ^ 2 + 2 * ‖t (p.2 s) - z‖ ^ 2)) =
        4 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
      have hterm1 : ∑ a : Fin d → Fin m, ∑ b : Fin d → Fin m,
          W a * W b * ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (a s) - z‖ ^ 2)) =
          2 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
        have hsplit : ∀ a b : Fin d → Fin m,
            W a * W b * ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (a s) - z‖ ^ 2)) =
            (2 * (T : ℝ) ^ 2 * (W a * ∑ s : Fin d, ‖t (a s) - z‖ ^ 2)) * W b := fun a b ↦ by
          rw [← mul_sum]; ring
        simp_rw [hsplit, ← mul_sum, hW1, mul_one, ← mul_sum, hsum_single]; ring
      have hterm2 : ∑ a : Fin d → Fin m, ∑ b : Fin d → Fin m,
          W a * W b * ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (b s) - z‖ ^ 2)) =
          2 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
        have hsplit : ∀ a b : Fin d → Fin m,
            W a * W b * ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (b s) - z‖ ^ 2)) =
            W a * (2 * (T : ℝ) ^ 2 * (W b * ∑ s : Fin d, ‖t (b s) - z‖ ^ 2)) := fun a b ↦ by
          rw [← mul_sum]; ring
        simp_rw [hsplit, ← mul_sum, ← sum_mul, hW1, one_mul, hsum_single]; ring
      rw [Fintype.sum_prod_type]
      simp_rw [sum_add_distrib, mul_add, sum_add_distrib, hterm1, hterm2]; ring
    calc ∑ a : Fin d → Fin m, W a * ‖u a‖ ^ 2
        ≤ ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 * ‖u p.1 - u p.2‖ ^ 2 := h1
      _ = ∑ p : (Fin d → Fin m) × (Fin d → Fin m),
            W p.1 * W p.2 * rademacherSecondMoment (fun s ↦ t (p.1 s) - t (p.2 s)) ^ 2 := h2
      _ ≤ ∑ p : (Fin d → Fin m) × (Fin d → Fin m), W p.1 * W p.2 *
            ((T : ℝ) ^ 2 * ∑ s : Fin d, (2 * ‖t (p.1 s) - z‖ ^ 2 + 2 * ‖t (p.2 s) - z‖ ^ 2)) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (h3 p.1 p.2) (mul_nonneg (hW0 _) (hW0 _))
      _ = 4 * (T : ℝ) ^ 2 * (d : ℝ) * V := h4
  -- Step 3: Select an index tuple `idx` realizing at most the expectation, then divide by `d`.
  have hex_pos : ∃ a : Fin d → Fin m, 0 < W a := by
    by_contra! hall
    have hzero : ∑ a : Fin d → Fin m, W a = 0 :=
      sum_eq_zero fun a _ ↦ le_antisymm (hall a) (hW0 a)
    linarith [hW1]
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin d → Fin m, ‖u idx‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
    by_contra! hall
    obtain ⟨a₀, ha₀⟩ := hex_pos
    have hlt : ∑ a : Fin d → Fin m, W a * (4 * (T : ℝ) ^ 2 * (d : ℝ) * V) <
        ∑ a : Fin d → Fin m, W a * ‖u a‖ ^ 2 :=
      sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le (hW0 a))
        ⟨a₀, mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀⟩
    rw [← sum_mul, hW1, one_mul] at hlt
    linarith [hexp_bound]
  refine ⟨idx, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsqrt_d : (0 : ℝ) < √d := Real.sqrt_pos.2 hd_pos
  have hdiff_eq : (d : ℝ)⁻¹ • (∑ s : Fin d, t (idx s)) - z = (d : ℝ)⁻¹ • u idx := by
    dsimp [u]
    rw [sum_sub_distrib, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hd_pos.ne', one_smul]
  have hnorm_idx : ‖u idx‖ ≤ 2 * (T : ℝ) * √d * √V := by
    have hsq_eq : (2 * (T : ℝ) * √d * √V) ^ 2 = 4 * (T : ℝ) ^ 2 * (d : ℝ) * V := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hV0]; ring
    exact (Real.le_sqrt_of_sq_le (hidx.trans_eq hsq_eq.symm)).trans_eq
      (Real.sqrt_sq (by positivity))
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le)]
  calc (d : ℝ)⁻¹ * ‖u idx‖
      ≤ (d : ℝ)⁻¹ * (2 * (T : ℝ) * √d * √V) :=
        mul_le_mul_of_nonneg_left hnorm_idx (inv_nonneg.2 hd_pos.le)
    _ = 2 * (T : ℝ) / √d * √V := by
        have hd_eq : (d : ℝ) = √d * √d := (Real.mul_self_sqrt hd_pos.le).symm
        nth_rw 1 [hd_eq]
        field_simp [hsqrt_d.ne']

/-- **Norm-bounded discrete Maurey's empirical method.** If every dictionary atom satisfies
`‖t k‖ ≤ R`, then `‖z‖ ≤ R` and `‖t k - z‖ ≤ 2 * R`, yielding a `d`-element empirical sample
`idx : Fin d → Fin m` with `‖(d : ℝ)⁻¹ • (∑ s : Fin d, t (idx s)) - z‖ ≤ 4 * R * (T : ℝ) / √d`. -/
theorem exists_empiricalAvg_dist_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} (hT : HasType E 2 T) {m d : ℕ} (hd : 0 < d) (t : Fin m → E) (w : Fin m → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (z : E) (hz : z = ∑ k, w k • t k)
    {R : ℝ} (htR : ∀ k, ‖t k‖ ≤ R) :
    ∃ idx : Fin d → Fin m,
      ‖(d : ℝ)⁻¹ • (∑ s : Fin d, t (idx s)) - z‖ ≤ 4 * R * (T : ℝ) / √d := by
  have hm : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨k₀⟩ := hm
  have hR : 0 ≤ R := (norm_nonneg (t k₀)).trans (htR k₀)
  have hz_norm : ‖z‖ ≤ R := by
    calc ‖z‖ = ‖∑ k : Fin m, w k • t k‖ := by rw [hz]
      _ ≤ ∑ k : Fin m, ‖w k • t k‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, w k * ‖t k‖ :=
          sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
      _ ≤ ∑ k : Fin m, w k * R := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (htR k) (hw0 k)
      _ = R := by rw [← sum_mul, hw1, one_mul]
  have hdiff_norm : ∀ k : Fin m, ‖t k - z‖ ≤ 2 * R := fun k ↦
    (norm_sub_le (t k) z).trans (by linarith [htR k])
  have hvar : ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 ≤ (2 * R) ^ 2 := by
    calc ∑ k : Fin m, w k * ‖t k - z‖ ^ 2
        ≤ ∑ k : Fin m, w k * (2 * R) ^ 2 :=
          sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdiff_norm k) 2) (hw0 k)
      _ = (2 * R) ^ 2 := by rw [← sum_mul, hw1, one_mul]
  obtain ⟨idx, hidx⟩ := exists_empiricalAvg_dist_le hT hd t w hw0 hw1 z hz
  refine ⟨idx, hidx.trans ?_⟩
  have hsqrt_le : √(∑ k : Fin m, w k * ‖t k - z‖ ^ 2) ≤ 2 * R :=
    (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq (by positivity))
  have hcoeff_nn : 0 ≤ 2 * (T : ℝ) / √d := by positivity
  calc 2 * (T : ℝ) / √d * √(∑ k : Fin m, w k * ‖t k - z‖ ^ 2)
      ≤ 2 * (T : ℝ) / √d * (2 * R) := mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nn
    _ = 4 * R * (T : ℝ) / √d := by ring

-- Concrete sanity check: approximating `(1/2, 1/3, 1/6)` in `PiLp ∞ (Fin 3) ℝ` via a
-- `100`-term empirical average of standard basis vectors achieves distance at most `(2 * √3) / 5`.
example :
    let t : Fin 3 → PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
      ![PiLp.single ∞ 0 1, PiLp.single ∞ 1 1, PiLp.single ∞ 2 1]
    let z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1 / 2, 1 / 3, 1 / 6]
    ∃ idx : Fin 100 → Fin 3,
      ‖(100 : ℝ)⁻¹ • (∑ s : Fin 100, t (idx s)) - z‖ ≤ 2 * √3 / 5 := by
  intro t z
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hw0 : ∀ k : Fin 3, 0 ≤ w k := by
    intro k; fin_cases k <;> norm_num [w]
  have hw1 : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hz : z = ∑ k : Fin 3, w k • t k := by
    ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [z, w, t]
  have htR : ∀ k : Fin 3, ‖t k‖ ≤ 1 := by
    intro k; fin_cases k <;> simp [t]
  have hT : HasType (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) 2 (NNReal.mk √3 (Real.sqrt_nonneg _)) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hasType_two_piLp_top (ι := Fin 3)
  obtain ⟨idx, hidx⟩ := exists_empiricalAvg_dist_le_of_norm_le hT (by norm_num : 0 < 100)
    t w hw0 hw1 z hz htR
  have hsum_inst : ∀ (f : Fin 100 → PiLp ∞ (fun _ : Fin 3 ↦ ℝ)),
      @Finset.sum (Fin 100) _
        NormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid univ f =
      ∑ i : Fin 100, f i := fun f ↦
    Finset.sum_hom_rel (r := (· = ·)) rfl fun a b c hbc ↦ by rw [hbc]
  rw [hsum_inst] at hidx
  have h100 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcast : ((100 : ℕ) : ℝ) = (100 : ℝ) := by norm_num
  have hrhs : 4 * 1 * ((NNReal.mk √3 (Real.sqrt_nonneg _) : ℝ≥0) : ℝ) / √(100 : ℝ) =
      2 * √3 / 5 := by
    rw [NNReal.coe_mk, h100]; ring
  rw [hcast] at hidx
  rw [hrhs] at hidx
  exact ⟨idx, hidx⟩

end MaureyEmpirical

end PaperLib.NormedSpace

end
