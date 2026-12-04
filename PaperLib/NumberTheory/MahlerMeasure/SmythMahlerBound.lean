module

public import PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smyth's Theorem on Non-Reciprocal Mahler Measures and Lehmer's Reciprocal Witness

This module proves C. J. Smyth's 1971 sharp lower bound for the Mahler measure of non-reciprocal
irreducible integer polynomials and algebraic integers, together with the sharpness witness given
by Lehmer's irreducible degree-10 reciprocal polynomial, under standard Lean axioms.

* `PaperLib.Polynomial.smythPlasticPoly` (`X ^ 3 - X - 1`) and `PaperLib.Real.smythPlasticConstant`
  (`θ₀`): irreducibility, non-reciprocity, numerical bounds, and exact Mahler measure `M = θ₀`.
* `PaperLib.Polynomial.smyth_mahlerMeasure_ge_plasticConstant`,
  `PaperLib.Polynomial.smyth_mahlerMeasure_attained`, and
  `PaperLib.NumberField.smyth_mahlerMeasure_ge_plasticConstant`: sharp lower bound `θ₀ ≤ M(P)` and
  `θ₀ ≤ TauCeti.mahlerMeasure α` for non-reciprocal irreducible polynomials and algebraic integers.
* `PaperLib.Polynomial.lehmerPoly` and `PaperLib.Polynomial.lehmerPoly_irreducible`: Lehmer's
  degree-10 reciprocal polynomial is irreducible and satisfies `1 < M(L) < θ₀`.

References: C. J. Smyth, *Bull. London Math. Soc.* 3 (1971), 169–175;
D. H. Lehmer, *Ann. of Math.* (2) 34 (1933), 461–479.
-/

open scoped Polynomial Real
open Complex Filter Metric Topology

public section

/-! ### Section 1: The plastic cubic and plastic constant -/

namespace PaperLib.Real

private theorem exists_smythPlasticConstant :
    ∃ x ∈ Set.Icc ((13247 : ℝ) / 10000) ((132472 : ℝ) / 100000), x ^ 3 - x - 1 = 0 :=
  intermediate_value_Icc (by norm_num)
    (((continuous_pow 3).sub continuous_id |>.sub continuous_const).continuousOn)
    ⟨by norm_num, by norm_num⟩

/-- The plastic constant `θ₀ ≈ 1.324717957...`, the unique real root of `x ^ 3 - x - 1 = 0`. -/
noncomputable def smythPlasticConstant : ℝ := Classical.choose exists_smythPlasticConstant

/-- The plastic constant satisfies `θ₀ ^ 3 = θ₀ + 1`. -/
theorem smythPlasticConstant_cube : smythPlasticConstant ^ 3 = smythPlasticConstant + 1 := by
  have h := (Classical.choose_spec exists_smythPlasticConstant).2
  change smythPlasticConstant ^ 3 - smythPlasticConstant - 1 = 0 at h; linarith

/-- Lower numerical bound `1.3247 < θ₀`. -/
theorem smythPlasticConstant_gt : (13247 : ℝ) / 10000 < smythPlasticConstant :=
  lt_of_le_of_ne (Classical.choose_spec exists_smythPlasticConstant).1.1 fun heq ↦ by
    have h := smythPlasticConstant_cube; rw [← heq] at h; norm_num at h

private theorem smythPlasticConstant_lt_tight : smythPlasticConstant < (132472 : ℝ) / 100000 :=
  lt_of_le_of_ne (Classical.choose_spec exists_smythPlasticConstant).1.2 fun heq ↦ by
    have h := smythPlasticConstant_cube; rw [heq] at h; norm_num at h

/-- Upper numerical bound `θ₀ < 1.3248`. -/
theorem smythPlasticConstant_lt : smythPlasticConstant < (13248 : ℝ) / 10000 := by
  linarith [smythPlasticConstant_lt_tight]

/-- The plastic constant is positive. -/
theorem smythPlasticConstant_pos : 0 < smythPlasticConstant := by linarith [smythPlasticConstant_gt]

/-- The plastic constant is strictly greater than `1`. -/
theorem one_lt_smythPlasticConstant : 1 < smythPlasticConstant := by
  linarith [smythPlasticConstant_gt]

/-- Uniqueness of the real root of `x ^ 3 = x + 1`. -/
theorem smythPlasticConstant_unique {x : ℝ} (hx : x ^ 3 = x + 1) : x = smythPlasticConstant := by
  set y := smythPlasticConstant
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 - 1 := by
    nlinarith [smythPlasticConstant_gt, sq_nonneg (x + y / 2)]
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by nlinarith [smythPlasticConstant_cube]
  rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith

/-- Reciprocal identity `θ₀⁻¹ ^ 2 + θ₀⁻¹ ^ 3 = 1`. -/
theorem inv_smythPlasticConstant_sq_add_cube :
    smythPlasticConstant⁻¹ ^ 2 + smythPlasticConstant⁻¹ ^ 3 = 1 := by
  field_simp [smythPlasticConstant_pos.ne']; linarith [smythPlasticConstant_cube]

private theorem smythPlasticConstant_le_inv_of_sq_add_cube_le_one {c : ℝ}
    (hc : 0 < c) (h : c ^ 2 + c ^ 3 ≤ 1) : smythPlasticConstant ≤ c⁻¹ := by
  set x := c⁻¹; set y := smythPlasticConstant
  have hx : x + 1 ≤ x ^ 3 := le_of_mul_le_mul_left (by
    have h1 : c ^ 3 * (x + 1) = c ^ 2 + c ^ 3 := by dsimp only [x]; field_simp [hc.ne']
    have h2 : c ^ 3 * x ^ 3 = 1 := by dsimp only [x]; field_simp [hc.ne']
    linarith) (pow_pos hc 3)
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 - 1 := by
    nlinarith [smythPlasticConstant_gt, sq_nonneg (x + y / 2)]
  nlinarith [smythPlasticConstant_cube,
    show (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = (x ^ 3 - x) - (y ^ 3 - y) by ring]

end PaperLib.Real

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The plastic cubic polynomial `X ^ 3 - X - 1 ∈ ℤ[X]`. -/
noncomputable def smythPlasticPoly : ℤ[X] := X ^ 3 - X - 1

theorem smythPlasticPoly_def : smythPlasticPoly = X ^ 3 - X - 1 := by rfl

/-- The plastic cubic `X ^ 3 - X - 1` has degree `3`. -/
@[simp]
theorem smythPlasticPoly_natDegree : smythPlasticPoly.natDegree = 3 := by
  rw [smythPlasticPoly_def]; compute_degree!

/-- The plastic cubic `X ^ 3 - X - 1` is monic. -/
@[simp]
theorem smythPlasticPoly_monic : smythPlasticPoly.Monic := by rw [smythPlasticPoly_def]; monicity!

/-- The plastic cubic `X ^ 3 - X - 1` is not reciprocal. -/
theorem smythPlasticPoly_not_isReciprocal : ¬ IsReciprocal smythPlasticPoly :=
  not_isReciprocal_X_cube_sub_X_sub_one

/-- The plastic cubic `X ^ 3 - X - 1` is distinct from `X`. -/
theorem smythPlasticPoly_ne_X : smythPlasticPoly ≠ X := fun h ↦ by
  have := congr_arg Polynomial.natDegree h
  rw [smythPlasticPoly_natDegree, Polynomial.natDegree_X] at this; omega

private theorem monic_irreducible_of_no_factor {P : ℤ[X]} (hm : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hno : ∀ a b : ℤ[X], P = a * b → IsUnit a.leadingCoeff → IsUnit b.leadingCoeff →
      1 ≤ a.natDegree → 1 ≤ b.natDegree → False) : Irreducible P := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    simpa [hm.leadingCoeff, Polynomial.leadingCoeff_mul] using
      (congr_arg Polynomial.leadingCoeff hab).symm
  have ha_u : IsUnit a.leadingCoeff := isUnit_iff_dvd_one.mpr ⟨b.leadingCoeff, hlc.symm⟩
  have hb_u : IsUnit b.leadingCoeff :=
    isUnit_iff_dvd_one.mpr ⟨a.leadingCoeff, by rw [mul_comm]; exact hlc.symm⟩
  by_cases had : a.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero had,
      show a.coeff 0 = a.leadingCoeff by rw [Polynomial.leadingCoeff, had]]
    exact ha_u.map Polynomial.C
  · by_cases hbd : b.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hbd,
        show b.coeff 0 = b.leadingCoeff by rw [Polynomial.leadingCoeff, hbd]]
      exact hb_u.map Polynomial.C
    · exact False.elim (hno a b hab ha_u hb_u (by omega) (by omega))

/-- The plastic cubic `X ^ 3 - X - 1` is irreducible in `ℤ[X]`. -/
theorem smythPlasticPoly_irreducible : Irreducible smythPlasticPoly := by
  refine monic_irreducible_of_no_factor smythPlasticPoly_monic
    (by rw [smythPlasticPoly_natDegree]; omega) fun a b hab ha_u hb_u ha1 hb1 ↦ ?_
  have hdeg : a.natDegree + b.natDegree = 3 := by
    have := congr_arg Polynomial.natDegree hab
    rw [smythPlasticPoly_natDegree, Polynomial.natDegree_mul (fun h ↦ by simp [h] at ha1)
      (fun h ↦ by simp [h] at hb1)] at this; exact this.symm
  rcases (if h1 : a.natDegree = 1 then ⟨a, ⟨b, hab⟩, h1, ha_u⟩
    else ⟨b, ⟨a, by rw [mul_comm, hab]⟩, by omega, hb_u⟩ :
      ∃ f : ℤ[X], f ∣ smythPlasticPoly ∧ f.natDegree = 1 ∧ IsUnit f.leadingCoeff) with
    ⟨f, ⟨q, hfq⟩, hfdeg, hflc⟩
  have hfeq : f = C (f.coeff 1) * X + C (f.coeff 0) := by
    ext k; match k with
    | 0 => simp
    | 1 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        ↓reduceIte, one_ne_zero, add_zero]
    | k + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, add_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  have hno_root : ∀ r : ℤ, smythPlasticPoly.eval r ≠ 0 := fun r hr ↦ by
    rw [smythPlasticPoly_def] at hr; simp at hr
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨r ^ 2 - 1, by linarith⟩) with rfl | rfl <;>
      omega
  rcases Int.isUnit_iff.mp (by rw [← hfdeg]; exact hflc : IsUnit (f.coeff 1)) with h1 | hm1
  · exact hno_root (-f.coeff 0) (by rw [hfq, Polynomial.eval_mul, hfeq, h1]; simp)
  · exact hno_root (f.coeff 0) (by rw [hfq, Polynomial.eval_mul, hfeq, hm1]; simp)

/-- The Mahler measure of `X ^ 3 - X - 1` equals the plastic constant `θ₀`. -/
theorem smythPlasticPoly_mahlerMeasure_eq :
    (smythPlasticPoly.map (Int.castRingHom ℂ)).mahlerMeasure = Real.smythPlasticConstant := by
  set θ := Real.smythPlasticConstant
  have hθpos := Real.smythPlasticConstant_pos; have hθgt1 := Real.one_lt_smythPlasticConstant
  have hθcube := Real.smythPlasticConstant_cube; have hθlt := Real.smythPlasticConstant_lt
  have hDpos : 0 < 4 * θ⁻¹ - θ ^ 2 := by
    have : θ * (4 * θ⁻¹ - θ ^ 2) = 4 - θ ^ 3 := by
      rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hθpos.ne', mul_one]; ring
    nlinarith
  set s := Real.sqrt (4 * θ⁻¹ - θ ^ 2)
  have hs_sq : s ^ 2 = 4 * θ⁻¹ - θ ^ 2 := Real.sq_sqrt hDpos.le
  set w₁ : ℂ := ((-θ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  set w₂ : ℂ := ((-θ / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
  have hfac : smythPlasticPoly.map (Int.castRingHom ℂ) =
      (X - C (θ : ℂ)) * ((X - C w₁) * (X - C w₂)) := by
    have hquad : (X - C w₁) * (X - C w₂) = X ^ 2 + C (θ : ℂ) * X + C ((θ⁻¹ : ℝ) : ℂ) := by
      have : (X - C w₁) * (X - C w₂) = X ^ 2 - C (w₁ + w₂) * X + C (w₁ * w₂) := by
        simp only [map_add, map_mul]; ring
      rw [this, show w₁ + w₂ = -(θ : ℂ) from Complex.ext (by simp [w₁, w₂]) (by simp [w₁, w₂]),
        show w₁ * w₂ = ((θ⁻¹ : ℝ) : ℂ) from Complex.ext (by simp [w₁, w₂]; nlinarith)
          (by simp [w₁, w₂]; ring), map_neg]; ring
    rw [hquad, smythPlasticPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hmul : (X - C (θ : ℂ)) * (X ^ 2 + C (θ : ℂ) * X + C ((θ⁻¹ : ℝ) : ℂ)) =
        X ^ 3 + C (((θ⁻¹ : ℝ) : ℂ) - (θ : ℂ) ^ 2) * X - C ((θ : ℂ) * ((θ⁻¹ : ℝ) : ℂ)) := by
      simp only [map_sub, map_pow, map_mul]; ring
    have hinv_sub : θ⁻¹ - θ ^ 2 = -1 := mul_left_cancel₀ hθpos.ne' (by
      rw [mul_sub, mul_inv_cancel₀ hθpos.ne']; linarith)
    rw [hmul, show ((θ⁻¹ : ℝ) : ℂ) - (θ : ℂ) ^ 2 = -1 by exact_mod_cast hinv_sub,
      show (θ : ℂ) * ((θ⁻¹ : ℝ) : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ hθpos.ne',
      map_neg, map_one]; ring
  have hinv_le : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθgt1.le
  have hnorm_w : ∀ w : ℂ, w.re = -θ / 2 → w.im ^ 2 = s ^ 2 / 4 → ‖w‖ ≤ 1 := fun w hre him ↦ by
    have : ‖w‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]; nlinarith [hs_sq, him]
    nlinarith [norm_nonneg w]
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    mahlerMeasure_X_sub_C, max_eq_left (hnorm_w w₁ (by simp [w₁]) (by simp [w₁]; ring)),
    max_eq_left (hnorm_w w₂ (by simp [w₂]) (by simp [w₂]; ring)), mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hθpos.le, max_eq_right hθgt1.le]

/-! ### Section 2: Elementary Parseval contraction lemma -/

private theorem summable_mul_pow_of_norm {a : ℕ → ℂ} (hsum : Summable fun n ↦ ‖a n‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun n ↦ a n * z ^ n :=
  Summable.of_norm <| hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private theorem tsum_eq_zero_imp_coeff_zero {a : ℕ → ℂ} (hsum : Summable (fun n ↦ ‖a n‖))
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, a n * z ^ n = 0) : ∀ n, a n = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
    have hsum_shift := (summable_nat_add_iff (n + 1)).mpr hsum
    set C := ∑' m, ‖a (m + (n + 1))‖; have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
    set t : ℝ := min 1 (‖a n‖ / (2 * (C + 1)))
    have htpos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have htle1 : t ≤ 1 := min_le_left _ _
    have htnorm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg htpos.le]; exact htle1
    have hsplit := (summable_mul_pow_of_norm hsum htnorm).sum_add_tsum_nat_add n
    rw [Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul],
      zero_add, h0 (t : ℂ) htnorm, show ∑' m, a (m + n) * (t : ℂ) ^ (m + n) =
        (t : ℂ) ^ n * ∑' m, a (m + n) * (t : ℂ) ^ m by rw [← tsum_mul_left]; congr 1; ext; ring]
      at hsplit
    have hstep :=
      (summable_mul_pow_of_norm ((summable_nat_add_iff n).mpr hsum) htnorm).tsum_eq_zero_add
    rw [(mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero n (Complex.ofReal_ne_zero.mpr htpos.ne')),
      zero_add, pow_zero, mul_one] at hstep
    have hle : ‖a n‖ ≤ t * C := by
      rw [eq_neg_of_add_eq_zero_left hstep.symm, norm_neg]
      have hterm_le : ∀ m, ‖a (m + 1 + n) * (t : ℂ) ^ (m + 1)‖ ≤ t * ‖a (m + (n + 1))‖ := fun m ↦ by
        rw [show m + 1 + n = m + (n + 1) by omega, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg htpos.le, mul_comm t]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one htpos.le htle1 (Nat.succ_ne_zero m))
          (norm_nonneg _)
      have hst := (hsum_shift.mul_left t).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hst).trans <|
        (hst.tsum_le_tsum hterm_le (hsum_shift.mul_left t)).trans_eq tsum_mul_left
    have htC : t * C < ‖a n‖ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hC0)
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)
    linarith

private theorem tsum_mul_poly_eval {c : ℕ → ℂ} (hsum : Summable (fun n ↦ ‖c n‖)) (U : ℂ[X]) :
    let v : ℕ → ℂ := fun n ↦ ∑ j ∈ U.support.filter (· ≤ n), U.coeff j * c (n - j)
    Summable (fun n ↦ ‖v n‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, v n * z ^ n = U.eval z * ∑' m, c m * z ^ m := by
  intro v
  have hterm : ∀ j : ℕ, Summable (fun n ↦ ‖if j ≤ n then U.coeff j * c (n - j) else 0‖) :=
    fun j ↦ (summable_nat_add_iff j).mp <| (hsum.mul_left ‖U.coeff j‖).congr fun _ ↦ by simp
  refine ⟨(summable_sum fun j _ ↦ hterm j).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [show v n = ∑ j ∈ U.support, if j ≤ n then U.coeff j * c (n - j) else 0 from
        Finset.sum_filter ..]; exact norm_sum_le _ _, fun z hz ↦ ?_⟩
  have hsum_j := fun j ↦ summable_mul_pow_of_norm (hterm j) hz
  calc ∑' n, v n * z ^ n
      = ∑' n, ∑ j ∈ U.support, (if j ≤ n then U.coeff j * c (n - j) else 0) * z ^ n := by
          congr 1; ext n; dsimp only [v]; rw [Finset.sum_filter, Finset.sum_mul]
    _ = ∑ j ∈ U.support, ∑' n, (if j ≤ n then U.coeff j * c (n - j) else 0) * z ^ n :=
          Summable.tsum_finsetSum fun j _ ↦ hsum_j j
    _ = ∑ j ∈ U.support, U.coeff j * z ^ j * ∑' m, c m * z ^ m := Finset.sum_congr rfl fun j _ ↦ by
          rw [← (hsum_j j).sum_add_tsum_nat_add j,
            Finset.sum_eq_zero fun n hn ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hn)],
            zero_add, ← tsum_mul_left]
          congr 1; ext m; simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right]
          rw [pow_add]; ring
    _ = U.eval z * ∑' m, c m * z ^ m := by
          rw [← Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.sum_def]

private theorem exists_real_powerSeries_div_of_no_roots_closedBall
    {A B : ℂ[X]} (hA : A.map (starRingEnd ℂ) = A) (hB : B.map (starRingEnd ℂ) = B)
    (hB0 : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) :
    ∃ c : ℕ → ℝ, Summable (fun n ↦ |c n|) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, (c n : ℂ) * z ^ n = A.eval z / B.eval z := by
  have hBne : B ≠ 0 := fun h ↦ hB0 0 (by simp) (by simp [h])
  have hR_ex : ∃ R : ℝ, 1 < R ∧ ∀ z : ℂ, ‖z‖ ≤ R → B.eval z ≠ 0 := by
    by_cases hr : B.roots = 0
    · exact ⟨2, by norm_num, fun z _ hz ↦ by
        have := (Polynomial.mem_roots hBne).mpr hz; simp [hr] at this⟩
    · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hr
      have hne : B.roots.toFinset.Nonempty := ⟨r₀, Multiset.mem_toFinset.mpr hr₀⟩
      have hm1 : 1 < B.roots.toFinset.inf' hne (fun r ↦ ‖r‖) :=
        (Finset.lt_inf'_iff hne).mpr fun r hr' ↦ by_contra fun hle ↦
          hB0 r (not_lt.mp hle) ((Polynomial.mem_roots hBne).mp (Multiset.mem_toFinset.mp hr'))
      refine ⟨(1 + B.roots.toFinset.inf' hne (fun r ↦ ‖r‖)) / 2, by linarith, fun z hz hBz ↦ ?_⟩
      linarith [Finset.inf'_le (fun r ↦ ‖r‖)
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hBne).mpr hBz))]
  rcases hR_ex with ⟨R, hR1, hBR⟩; set Rnn : NNReal := ⟨R, by linarith⟩
  have hdiff : DifferentiableOn ℂ (fun z ↦ A.eval z / B.eval z) (closedBall (0 : ℂ) Rnn) :=
    fun z hz ↦ by
      have hz' : ‖z‖ ≤ (Rnn : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact (A.differentiable.differentiableAt.div B.differentiable.differentiableAt
        (hBR z hz')).differentiableWithinAt
  have hfps := hdiff.hasFPowerSeriesOnBall
    (show (0 : NNReal) < Rnn by exact_mod_cast (by linarith : (0 : ℝ) < R))
  set p := cauchyPowerSeries (fun z ↦ A.eval z / B.eval z) 0 Rnn
  set cC : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hcC_sum : Summable (fun n ↦ ‖cC n‖) := by
    have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      simpa [Metric.mem_eball, edist_zero_right] using lt_of_lt_of_le
        (by exact_mod_cast (show (1 : NNReal) < Rnn by exact_mod_cast hR1)) hfps.r_le
    simpa [cC] using p.summable_norm_apply hmem
  have hcC_eval : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, cC n * z ^ n = A.eval z / B.eval z := fun z hz ↦ by
    have hhs := hfps.hasSum_sub (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact_mod_cast (show ‖z‖₊ < Rnn by exact_mod_cast lt_of_le_of_lt hz hR1))
    simp only [sub_zero] at hhs
    exact (hhs.congr_fun fun n ↦ by
      rw [show (fun _ : Fin n ↦ z) = fun _ ↦ z • (1 : ℂ) by ext; simp, (p n).map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, cC]; ring
    ).tsum_eq
  have hcC_real : ∀ n, starRingEnd ℂ (cC n) = cC n := by
    have hds : Summable (fun n ↦ ‖cC n - starRingEnd ℂ (cC n)‖) :=
      (hcC_sum.add hcC_sum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
        (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])
    refine fun n ↦ (sub_eq_zero.mp (tsum_eq_zero_imp_coeff_zero hds (fun z hz ↦ ?_) n)).symm
    have hz' : ‖starRingEnd ℂ z‖ ≤ 1 := by simpa [Complex.norm_conj] using hz
    rw [show (fun n ↦ (cC n - starRingEnd ℂ (cC n)) * z ^ n) =
        fun n ↦ cC n * z ^ n - starRingEnd ℂ (cC n) * z ^ n by ext; ring,
      (summable_mul_pow_of_norm hcC_sum hz).tsum_sub
        (summable_mul_pow_of_norm (hcC_sum.congr fun _ ↦ by rw [Complex.norm_conj]) hz),
      hcC_eval z hz]
    have hcs : ∑' n, starRingEnd ℂ (cC n) * z ^ n =
        starRingEnd ℂ (∑' n, cC n * (starRingEnd ℂ z) ^ n) := by
      rw [show starRingEnd ℂ (∑' n, cC n * (starRingEnd ℂ z) ^ n) =
        Complex.conjCLE (∑' n, cC n * (starRingEnd ℂ z) ^ n) from rfl,
        Complex.conjCLE.map_tsum]; congr 1; ext; simp [map_mul, map_pow]
    have hce : ∀ (q : ℂ[X]), q.map (starRingEnd ℂ) = q → ∀ w,
        starRingEnd ℂ (q.eval w) = q.eval (starRingEnd ℂ w) := fun q hq w ↦ by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hq]
    rw [hcs, hcC_eval _ hz', map_div₀, hce A hA, hce B hB, starRingEnd_self_apply, sub_self]
  refine ⟨fun n ↦ (cC n).re, hcC_sum.congr fun n ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← Complex.conj_eq_iff_re.mp (hcC_real n), Complex.norm_real, Real.norm_eq_abs]
  · rw [← hcC_eval z hz]; congr 1; ext n; rw [Complex.conj_eq_iff_re.mp (hcC_real n)]

private theorem finset_monomial_sum_spec (I : Finset ℕ) (w : ℕ → ℝ) :
    let P : ℂ[X] := ∑ j ∈ I, Polynomial.monomial j (w j : ℂ)
    (∀ j, P.coeff j = if j ∈ I then (w j : ℂ) else 0) ∧
    (∀ z, P.eval z = ∑ j ∈ I, (w j : ℂ) * z ^ j) ∧
    ∑ j ∈ I, (w j) ^ 2 = Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 := by
  intro P
  have hcoeff : ∀ j, P.coeff j = if j ∈ I then (w j : ℂ) else 0 := fun j ↦ by
    have hs : P.coeff j = ∑ k ∈ I, (Polynomial.monomial k (w k : ℂ)).coeff j :=
      map_sum (Polynomial.lcoeff ℂ j) _ _
    rw [hs]; by_cases hj : j ∈ I
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [Polynomial.coeff_monomial, hbj])
        (fun h ↦ absurd hj h)]; simp [hj]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [Polynomial.coeff_monomial, show b ≠ j from fun h ↦ hj (h ▸ hb)]]; simp [hj]
  refine ⟨hcoeff, fun z ↦ by
    have h1 : (Polynomial.evalRingHom z) P =
        ∑ j ∈ I, (Polynomial.evalRingHom z) (Polynomial.monomial j (w j : ℂ)) :=
      map_sum (Polynomial.evalRingHom z) _ _
    simpa [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using h1, ?_⟩
  rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage]; symm
  have hsub : P.support ⊆ I := fun j hj ↦ by_contra fun hnot ↦
    (Polynomial.mem_support_iff.mp hj)
      (by rw [hcoeff j, ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
  refine (Finset.sum_subset hsub fun j _ hnot ↦ ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [show P.coeff j = 0 from by_contra fun hne ↦ hnot (Polynomial.mem_support_iff.mpr hne),
      norm_zero, zero_pow two_ne_zero]
  · rw [hcoeff j, ite_eq_left_iff.mpr fun h ↦ absurd hj h, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]

private theorem parseval_contraction_of_tsum_norm_le_one {c : ℕ → ℝ}
    (hc_sum : Summable (fun n ↦ |c n|))
    (hc_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖∑' n, (c n : ℂ) * z ^ n‖ ≤ 1)
    (S I : Finset ℕ) (u : ℕ → ℝ) :
    ∑ n ∈ S, (∑ j ∈ I.filter (· ≤ n), c (n - j) * u j) ^ 2 ≤ ∑ j ∈ I, (u j) ^ 2 := by
  set U : ℂ[X] := ∑ j ∈ I, Polynomial.monomial j (u j : ℂ)
  obtain ⟨hU_coeff, hU_ev, hU_sq⟩ := finset_monomial_sum_spec I u
  set v : ℕ → ℝ := fun n ↦ ∑ j ∈ I.filter (· ≤ n), c (n - j) * u j
  have hprod := tsum_mul_poly_eval (hc_sum.congr fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]) U
  have hv_eq : ∀ n, (v n : ℂ) = ∑ j ∈ U.support.filter (· ≤ n), U.coeff j * (c (n - j) : ℂ) := by
    intro n; dsimp only [v]; rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j hj ↦ show
        ((c (n - j) * u j : ℝ) : ℂ) = U.coeff j * (c (n - j) : ℂ) by
      rw [hU_coeff j, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).1 h]
      push_cast; ring]
    symm; refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨by_contra fun hni ↦ (Polynomial.mem_support_iff.mp hj.1)
        (by rw [hU_coeff j, ite_eq_right_iff.mpr fun h ↦ absurd h hni]), hj.2⟩
    · rw [Finset.mem_filter] at hj hnot; push Not at hnot
      rw [show U.coeff j = 0 from by_contra fun hne ↦
        Nat.not_le.mpr (hnot (Polynomial.mem_support_iff.mpr hne)) hj.2, zero_mul]
  have hv_sum : Summable (fun n ↦ |v n|) :=
    hprod.1.congr fun n ↦ by dsimp only; rw [← hv_eq n, Complex.norm_real, Real.norm_eq_abs]
  have hv_eval : ∀ z : ℂ, ‖z‖ = 1 → ‖∑' n, (v n : ℂ) * z ^ n‖ ≤ ‖U.eval z‖ := fun z hz ↦ by
    rw [show ∑' n, (v n : ℂ) * z ^ n = U.eval z * ∑' m, (c m : ℂ) * z ^ m by
      rw [← hprod.2 z hz.le]; congr 1; ext n; rw [hv_eq n], norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc_norm z hz)
  set M : ℝ := ∑ j ∈ I, |u j|
  have hU_le : ∀ z : ℂ, ‖z‖ = 1 → ‖U.eval z‖ ≤ M := fun z hz ↦ by
    rw [hU_ev z]; exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set tail : ℕ → ℝ := fun N ↦ ∑' n, |v (n + N)|
  have htail_nn : ∀ N, 0 ≤ tail N := fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have h3 := tendsto_const_nhds (x := ∑' n, |v n|) |>.sub hv_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at h3
    exact h3.congr fun N ↦ by have := hv_sum.sum_add_tsum_nat_add N; dsimp only [tail]; linarith
  refine ge_of_tendsto (show Tendsto (fun N ↦ ∑ j ∈ I, (u j) ^ 2 + (2 * M * tail N +
      (tail N) ^ 2)) atTop (𝓝 (∑ j ∈ I, (u j) ^ 2)) by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul htail_tendsto).add
      (htail_tendsto.pow 2))) ?_
  filter_upwards [Filter.eventually_ge_atTop ((S.sup id) + 1)] with N hN
  set VN : ℂ[X] := ∑ n ∈ Finset.range N, Polynomial.monomial n (v n : ℂ)
  obtain ⟨_, hVN_ev, hVN_sq⟩ := finset_monomial_sum_spec (Finset.range N) v
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |1|,
      ‖VN.eval z‖ ^ 2 ≤ ‖U.eval z‖ ^ 2 + (2 * M * tail N + (tail N) ^ 2) := fun z hz ↦ by
    have hzn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hvz_sum := summable_mul_pow_of_norm (hv_sum.congr fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]) hzn.le
    have hdiff : ‖VN.eval z - ∑' n, (v n : ℂ) * z ^ n‖ ≤ tail N := by
      have hterm : ∀ n, ‖(v (n + N) : ℂ) * z ^ (n + N)‖ = |v (n + N)| := fun _ ↦ by
        rw [norm_mul, norm_pow, hzn, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hVN_ev z, ← hvz_sum.sum_add_tsum_nat_add N, sub_add_cancel_left, norm_neg]
      exact (norm_tsum_le_tsum_norm (((summable_nat_add_iff N).mpr hv_sum).congr fun n ↦
        (hterm n).symm)).trans_eq (by dsimp only [tail]; congr 1; ext; exact hterm _)
    have hnorm_le : ‖VN.eval z‖ ≤ ‖U.eval z‖ + tail N :=
      (congr_arg norm (sub_add_cancel (VN.eval z) (∑' n, (v n : ℂ) * z ^ n)).symm).le.trans
        ((norm_add_le _ _).trans (by linarith [hv_eval z hzn]))
    nlinarith [hU_le z hzn, htail_nn N, norm_nonneg (VN.eval z), norm_nonneg (U.eval z)]
  have hci_VN : CircleIntegrable (fun z ↦ ‖VN.eval z‖ ^ 2) 0 1 :=
    (VN.continuous.norm.pow 2).continuousOn.circleIntegrable (by norm_num)
  have hci_U : CircleIntegrable (fun z ↦ ‖U.eval z‖ ^ 2) 0 1 :=
    (U.continuous.norm.pow 2).continuousOn.circleIntegrable (by norm_num)
  have hci_c : CircleIntegrable (fun _ : ℂ ↦ 2 * M * tail N + (tail N) ^ 2) 0 1 :=
    continuous_const.continuousOn.circleIntegrable (by norm_num)
  have havg_le := (Real.circleAverage_mono hci_VN (hci_U.add hci_c) hpt).trans_eq
    (by rw [Real.circleAverage_add hci_U hci_c, Real.circleAverage_const])
  have hS_le : ∑ n ∈ S, (v n) ^ 2 ≤ ∑ n ∈ Finset.range N, (v n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by omega)))
      (fun _ _ _ ↦ sq_nonneg _)
  linarith [hS_le, hVN_sq, hU_sq, havg_le]

/-! ### Section 3: Smyth's 3-case contraction proof -/

private abbrev IsContraction (h : ℕ → ℝ) : Prop :=
  ∀ S I : Finset ℕ, ∀ u : ℕ → ℝ,
    ∑ n ∈ S, (∑ j ∈ I.filter (· ≤ n), h (n - j) * u j) ^ 2 ≤ ∑ j ∈ I, (u j) ^ 2

private theorem contraction_strictMono {h : ℕ → ℝ} (hh : IsContraction h) {m : ℕ}
    (idx : Fin m → ℕ) (hidx : StrictMono idx) (u : Fin m → ℝ) :
    ∑ i : Fin m, (∑ j : Fin m, if j ≤ i then h (idx i - idx j) * u j else 0) ^ 2 ≤
      ∑ j : Fin m, (u j) ^ 2 := by
  classical
  let U : ℕ → ℝ := fun n ↦ if h : ∃ i, idx i = n then u h.choose else 0
  have hU : ∀ i, U (idx i) = u i := fun i ↦ by
    have hex : ∃ j, idx j = idx i := ⟨i, rfl⟩
    simp only [U, hex, ↓reduceDIte]; congr 1; exact hidx.injective hex.choose_spec
  have h1 := hh (Finset.univ.image idx) (Finset.univ.image idx) U
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hidx.injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ hidx.injective h)] at h1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le
    (h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ by rw [hU j]))
  congr 1; rw [← Finset.sum_filter,
    show (Finset.univ.image idx).filter (· ≤ idx i) = (Finset.univ.filter (· ≤ i)).image idx by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨j, hj⟩, hle⟩ ↦ ⟨j, hidx.le_iff_le.mp (hj ▸ hle), hj⟩,
        fun ⟨j, hle, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ hidx.monotone hle⟩⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ hidx.injective h)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hU j]

private theorem contraction_abs_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {h : ℕ → ℝ}
    (hh0 : h 0 = c) (hh_con : IsContraction h) {k : ℕ} (hk : 1 ≤ k) : |h k| ≤ 1 - c ^ 2 := by
  have h1 := contraction_strictMono hh_con ![0, k] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; simp; omega) ![1 - c ^ 2, c * h k]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, le_refl, ↓reduceIte, Fin.zero_le, show ¬((1 : Fin 2) ≤ 0) by decide,
    Nat.sub_self, Nat.sub_zero, hh0, add_zero] at h1
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hmul : (1 - c ^ 2) * (h k) ^ 2 ≤ (1 - c ^ 2) * (1 - c ^ 2) ^ 2 := by nlinarith
  have hsq : (h k) ^ 2 ≤ (1 - c ^ 2) ^ 2 := le_of_mul_le_mul_left hmul h1c
  rw [abs_le]; constructor <;> nlinarith

private theorem contraction_triple {c : ℝ} {h : ℕ → ℝ} (hh0 : h 0 = c) (hh_con : IsContraction h)
    {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ u₂ : ℝ) :
    (c * u₀) ^ 2 + (h k * u₀ + c * u₁) ^ 2 + (h (2 * k) * u₀ + h k * u₁ + c * u₂) ^ 2 ≤
      u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := by
  have h1 := contraction_strictMono hh_con ![0, k, 2 * k] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp <;> omega) ![u₀, u₁, u₂]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, le_refl, ↓reduceIte, Fin.zero_le, show ¬((1 : Fin 3) ≤ 0) by decide,
    show ¬((2 : Fin 3) ≤ 0) by decide, show ¬((2 : Fin 3) ≤ 1) by decide,
    show ((1 : Fin 3) ≤ 2) by decide, Nat.sub_self, Nat.sub_zero, show 2 * k - k = k by omega,
    hh0, add_zero] at h1; linarith

private theorem contraction_two_step_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {h : ℕ → ℝ}
    (hh0 : h 0 = c) (hh_con : IsContraction h) {k : ℕ} (hk : 1 ≤ k) :
    (1 - c) * h (2 * k) ≤ (1 - c) * (1 - c ^ 2) - (h k) ^ 2 ∧
      (1 + c) * (-(1 - c ^ 2)) + (h k) ^ 2 ≤ (1 + c) * h (2 * k) :=
  ⟨by have := contraction_triple hh0 hh_con hk (1 - c) (h k) (c * (1 - c))
      have : (h (2 * k) * (1 - c) + (h k) ^ 2 + c ^ 2 * (1 - c)) ^ 2 ≤ (1 - c) ^ 2 := by nlinarith
      nlinarith,
   by have := contraction_triple hh0 hh_con hk (-(1 + c)) (h k) (c * (1 + c))
      have : (-(h (2 * k) * (1 + c)) + (h k) ^ 2 + c ^ 2 * (1 + c)) ^ 2 ≤ (1 + c) ^ 2 := by
        nlinarith
      nlinarith⟩

private theorem smyth_caseB_alg {c d y₁ y₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd : -(1 - c ^ 2) ≤ d)
    (hy₁ : (1 - c) * y₁ ≤ (1 - c) * (1 - c ^ 2) - (d + c) ^ 2)
    (hy₂ : (1 + c) * (-(1 - c ^ 2)) + d ^ 2 ≤ (1 + c) * y₂)
    (hdiff : d + c ≤ y₁ - y₂) : c ^ 2 + c ^ 3 ≤ 1 := by
  by_cases hc35 : c ≤ 3 / 5
  · nlinarith
  · push Not at hc35; have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
    have h1 : (1 - c ^ 2) * y₁ ≤ (1 - c ^ 2) * (1 - c ^ 2) - (1 + c) * (d + c) ^ 2 := by nlinarith
    have h2 : (1 - c ^ 2) * (-(1 - c ^ 2)) + (1 - c) * d ^ 2 ≤ (1 - c ^ 2) * y₂ := by nlinarith
    have h3 : (1 - c ^ 2) * (d + c) ≤ (1 - c ^ 2) * (y₁ - y₂) := by nlinarith
    have hid : 2 * (1 - c ^ 2) ^ 2 - (1 - c ^ 2) * (d + c) - (1 + c) * (d + c) ^ 2 -
        (1 - c) * d ^ 2 = (1 + c) * (1 - c ^ 2 - c ^ 3) - 2 * (d + 1 - c ^ 2) ^ 2 -
          (1 + c) * (5 * c - 3) * (d + 1 - c ^ 2) := by ring
    nlinarith [h1, h2, h3, hid, sq_nonneg (d + 1 - c ^ 2)]

private theorem smyth_caseC_alg {c e m : ℝ} (hc0 : 0 < c) (hm : 1 ≤ m)
    (hmat : ∀ u₀ u₁ u₂ u₃ : ℝ,
      (c * u₀) ^ 2 + (e * u₀ + c * u₁) ^ 2 + (c / 2 * u₀ + c * u₂) ^ 2 +
        ((e + m * c) / 2 * u₀ + c / 2 * u₁ + e * u₂ + c * u₃) ^ 2 ≤
          u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) :
    Real.smythPlasticConstant ≤ c⁻¹ := by
  set y : ℝ := e / c; have he : e = y * c := (div_mul_cancel₀ e hc0.ne').symm
  let F : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ u₃ ↦
    1 + (y + u₁) ^ 2 + (1 / 2 + u₂) ^ 2 + ((y + m) / 2 + u₁ / 2 + y * u₂ + u₃) ^ 2
  have hQ : ∀ u₁ u₂ u₃ : ℝ, c ^ 2 * F u₁ u₂ u₃ ≤ 1 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := fun u₁ u₂ u₃ ↦ by
    have h := hmat 1 u₁ u₂ u₃; rw [he] at h; dsimp only [F]; nlinarith
  have hcsq : (17549 : ℝ) / 10000 * c ^ 2 ≤ 1 := by
    set s : ℝ := m - 1; have _ : 0 ≤ s := by dsimp only [s]; linarith
    by_cases hy : y ≤ -(2738 : ℝ) / 10000 * m
    · set t : ℝ := -(2738 : ℝ) / 10000 * m - y; have ht : 0 ≤ t := by dsimp only [t]; linarith
      have h1 := hQ (-124 / 100) (114 / 100) (-755 / 1000)
      have hval : (17549 : ℝ) / 10000 * (1 + (-124 / 100) ^ 2 + (114 / 100) ^ 2 +
          (-755 / 1000) ^ 2) ≤ F (-124 / 100) (114 / 100) (-755 / 1000) := by
        dsimp only [F]; rw [show m = 1 + s by dsimp only [s]; ring,
          show y = -(2738 : ℝ) / 10000 * (1 + s) - t by dsimp only [t, s]; ring]
        nlinarith [sq_nonneg (2738 / 10000 * s + t),
          sq_nonneg (-50968 / 1000000 * s + 164 / 100 * t)]
      nlinarith [sq_nonneg c]
    · push Not at hy
      set t : ℝ := y + (2738 : ℝ) / 10000 * m; have ht : 0 ≤ t := by dsimp only [t]; linarith
      have h1 := hQ (515 / 1000) (183 / 1000) (755 / 1000)
      have hval : (17549 : ℝ) / 10000 * (1 + (515 / 1000) ^ 2 + (183 / 1000) ^ 2 +
          (755 / 1000) ^ 2) ≤ F (515 / 1000) (183 / 1000) (755 / 1000) := by
        dsimp only [F]; rw [show m = 1 + s by dsimp only [s]; ring,
          show y = -(2738 : ℝ) / 10000 * (1 + s) + t by dsimp only [t, s]; ring]
        nlinarith [sq_nonneg (-2738 / 10000 * s + t),
          sq_nonneg (3129946 / 10000000 * s + 683 / 1000 * t)]
      nlinarith [sq_nonneg c]
  have h1 : Real.smythPlasticConstant ^ 2 < (17549 : ℝ) / 10000 := by
    nlinarith [Real.smythPlasticConstant_lt_tight, Real.smythPlasticConstant_pos]
  have h2 : (17549 : ℝ) / 10000 ≤ (c⁻¹) ^ 2 := le_of_mul_le_mul_left (by
    have hinv : c ^ 2 * (c⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
    linarith) (sq_pos_of_pos hc0)
  nlinarith [Real.smythPlasticConstant_pos, inv_pos.mpr hc0]

private theorem contraction_quad {c : ℝ} {h : ℕ → ℝ} (hh0 : h 0 = c) (hh_con : IsContraction h)
    {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) (u₀ u₁ u₂ u₃ : ℝ) :
    (c * u₀) ^ 2 + (h r * u₀ + c * u₁) ^ 2 + (h k * u₀ + h (k - r) * u₁ + c * u₂) ^ 2 +
      (h (k + r) * u₀ + h k * u₁ + h r * u₂ + c * u₃) ^ 2 ≤
        u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
  have h1 := contraction_strictMono hh_con ![0, r, k, k + r]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp <;> omega) ![u₀, u₁, u₂, u₃]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, le_refl, ↓reduceIte, Fin.zero_le, show ¬((1 : Fin 4) ≤ 0) by decide,
    show ¬((2 : Fin 4) ≤ 0) by decide, show ¬((3 : Fin 4) ≤ 0) by decide,
    show ¬((2 : Fin 4) ≤ 1) by decide, show ¬((3 : Fin 4) ≤ 1) by decide,
    show ¬((3 : Fin 4) ≤ 2) by decide, show ((1 : Fin 4) ≤ 2) by decide,
    show ((1 : Fin 4) ≤ 3) by decide, show ((2 : Fin 4) ≤ 3) by decide,
    Nat.sub_self, Nat.sub_zero, show k + r - r = k by omega, show k + r - k = r by omega,
    hh0, add_zero] at h1
  linarith

private theorem smyth_caseC_avg_matrix {c e b gk gkr aℓ u₀ u₁ u₂ u₃ : ℝ}
    (h1 : (c * u₀) ^ 2 + (e * u₀ + c * u₁) ^ 2 + ((gk + c) * u₀ + b * u₁ + c * u₂) ^ 2 +
      ((gkr + e + aℓ * c) * u₀ + (gk + c) * u₁ + e * u₂ + c * u₃) ^ 2 ≤
        u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2)
    (h2 : (c * u₀) ^ 2 + (e * u₀ + c * u₁) ^ 2 + (gk * u₀ + b * u₁ + c * (-u₂)) ^ 2 +
      (gkr * u₀ + gk * u₁ + e * (-u₂) + c * (-u₃)) ^ 2 ≤
        u₀ ^ 2 + u₁ ^ 2 + (-u₂) ^ 2 + (-u₃) ^ 2) :
    (c * u₀) ^ 2 + (e * u₀ + c * u₁) ^ 2 + (c / 2 * u₀ + c * u₂) ^ 2 +
      ((e + aℓ * c) / 2 * u₀ + c / 2 * u₁ + e * u₂ + c * u₃) ^ 2 ≤
        u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
  nlinarith [sq_nonneg ((gk + c) * u₀ + b * u₁ + c * u₂ + (gk * u₀ + b * u₁ + c * (-u₂))),
    sq_nonneg ((gkr + e + aℓ * c) * u₀ + (gk + c) * u₁ + e * u₂ + c * u₃ +
      (gkr * u₀ + gk * u₁ + e * (-u₂) + c * (-u₃)))]

private theorem smyth_contraction_core {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {f g : ℕ → ℝ} (hf0 : f 0 = c) (hg0 : g 0 = c)
    (hf_con : IsContraction f) (hg_con : IsContraction g)
    {a : ℕ → ℤ} (ha0 : a 0 = 1)
    (hfg : ∀ n, f n = ∑ j ∈ Finset.range (n + 1), (a j : ℝ) * g (n - j))
    {k : ℕ} (hk : 1 ≤ k) (hak_min : ∀ j, 1 ≤ j → j < k → a j = 0) (hak_pos : 1 ≤ a k) :
    Real.smythPlasticConstant ≤ c⁻¹ := by
  have hfk : f k = g k + (a k : ℝ) * c := by
    rw [hfg k, Finset.sum_range_succ, Nat.sub_self, hg0, show k = (k - 1) + 1 by omega,
      Finset.sum_range_succ', Finset.sum_eq_zero fun j hj ↦ by
        rw [hak_min (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega),
          Int.cast_zero, zero_mul], zero_add, Nat.sub_zero, ha0, Int.cast_one, one_mul,
      show k - 1 + 1 = k by omega]
  have hfk_abs := contraction_abs_le hc0 hc1 hf0 hf_con hk
  have hgk_abs := contraction_abs_le hc0 hc1 hg0 hg_con hk
  by_cases ha2 : 2 ≤ a k
  · have : (2 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha2
    exact Real.smythPlasticConstant_le_inv_of_sq_add_cube_le_one hc0
      (by nlinarith [(abs_le.mp hfk_abs).2, (abs_le.mp hgk_abs).1])
  · have ha1 : a k = 1 := by omega
    have hfk1 : f k = g k + c := by rw [hfk, ha1, Int.cast_one, one_mul]
    have hthree : ∀ m, k < m → (∀ j, k < j → j < m → a j = 0) →
        f m = g m + g (m - k) + (a m : ℝ) * c := fun m hkm hgap ↦ by
      rw [hfg m]
      have hsub : ({0, k, m} : Finset ℕ) ⊆ Finset.range (m + 1) := fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub fun j hj hnot ↦ by
        rw [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [if hjk : j < k then hak_min j (by omega) hjk else hgap j (by omega) (by omega),
          Int.cast_zero, zero_mul],
        Finset.sum_insert (by simp; omega : (0 : ℕ) ∉ ({k, m} : Finset ℕ)),
        Finset.sum_pair hkm.ne, ha0, ha1, Nat.sub_zero, Nat.sub_self, hg0]
      simp only [Int.cast_one, one_mul]; ring
    by_cases hmid_ex : ∃ ℓ, k < ℓ ∧ ℓ < 2 * k ∧ a ℓ ≠ 0
    · classical
      set ℓ := Nat.find hmid_ex
      have hℓ_spec : k < ℓ ∧ ℓ < 2 * k ∧ a ℓ ≠ 0 := Nat.find_spec hmid_ex
      have hkℓ : k < ℓ := hℓ_spec.1; have hℓ2k : ℓ < 2 * k := hℓ_spec.2.1
      have haℓ_ne : a ℓ ≠ 0 := hℓ_spec.2.2
      have hℓ_min : ∀ j, k < j → j < ℓ → a j = 0 := fun j hkj hjℓ ↦
        by_contra fun hne ↦ Nat.find_min hmid_ex hjℓ ⟨hkj, lt_trans hjℓ hℓ2k, hne⟩
      set r := ℓ - k; have hr : 1 ≤ r ∧ r < k := by omega
      have hfg_lt : ∀ m, m < k → f m = g m := fun m hm ↦ by
        rw [hfg m, Finset.sum_range_succ', Finset.sum_eq_zero fun j hj ↦ by
          rw [hak_min (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega),
            Int.cast_zero, zero_mul], zero_add, Nat.sub_zero, ha0, Int.cast_one, one_mul]
      have hfℓ : f (k + r) = g (k + r) + g r + (a ℓ : ℝ) * c := by
        simpa [show k + r = ℓ by omega, show ℓ - k = r from rfl] using hthree ℓ hkℓ hℓ_min
      have havg : ∀ u₀ u₁ u₂ u₃ : ℝ,
          (c * u₀) ^ 2 + (g r * u₀ + c * u₁) ^ 2 + (c / 2 * u₀ + c * u₂) ^ 2 +
            ((g r + (a ℓ : ℝ) * c) / 2 * u₀ + c / 2 * u₁ + g r * u₂ + c * u₃) ^ 2 ≤
              u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := fun u₀ u₁ u₂ u₃ ↦ by
        have h1 := contraction_quad hf0 hf_con hr.1 hr.2 u₀ u₁ u₂ u₃
        rw [hfg_lt r hr.2, hfg_lt (k - r) (by omega), hfk1, hfℓ] at h1
        exact smyth_caseC_avg_matrix h1 (contraction_quad hg0 hg_con hr.1 hr.2 u₀ u₁ (-u₂) (-u₃))
      by_cases haℓ_pos : 1 ≤ a ℓ
      · exact smyth_caseC_alg hc0 (by exact_mod_cast haℓ_pos) havg
      · refine smyth_caseC_alg hc0 (e := -g r) (m := ((-a ℓ : ℤ) : ℝ))
          (by exact_mod_cast (by omega : 1 ≤ -a ℓ)) fun u₀ u₁ u₂ u₃ ↦ ?_
        have h := havg u₀ (-u₁) u₂ (-u₃)
        rw [show ((-a ℓ : ℤ) : ℝ) = -(a ℓ : ℝ) by push_cast; ring]; nlinarith
    · push Not at hmid_ex
      have hf2k : f (2 * k) = g (2 * k) + g k + (a (2 * k) : ℝ) * c := by
        simpa [show 2 * k - k = k by omega] using hthree (2 * k) (by omega) hmid_ex
      have hf_bds := contraction_two_step_bounds hc0 hc1 hf0 hf_con hk
      have hg_bds := contraction_two_step_bounds hc0 hc1 hg0 hg_con hk
      rw [hfk1] at hf_bds
      refine Real.smythPlasticConstant_le_inv_of_sq_add_cube_le_one hc0 ?_
      by_cases ha2k : 1 ≤ a (2 * k)
      · have : (1 : ℝ) ≤ (a (2 * k) : ℝ) := by exact_mod_cast ha2k
        exact smyth_caseB_alg hc0 hc1 (abs_le.mp hgk_abs).1 hf_bds.1 hg_bds.2 (by nlinarith)
      · have : (a (2 * k) : ℝ) ≤ 0 := by exact_mod_cast (by omega : a (2 * k) ≤ 0)
        refine smyth_caseB_alg hc0 hc1 (d := -f k) (y₁ := g (2 * k)) (y₂ := f (2 * k))
          (by linarith [(abs_le.mp hfk_abs).2]) ?_ ?_ (by nlinarith [hfk1, hf2k])
        · rw [show (-f k + c) ^ 2 = (g k) ^ 2 by rw [hfk1]; ring]; exact hg_bds.1
        · rw [show (-f k) ^ 2 = (g k + c) ^ 2 by rw [hfk1]; ring]; exact hf_bds.2

private noncomputable def divSeries (A B : ℤ[X]) : ℕ → ℤ
  | n => A.coeff n - ∑ j : Fin n, B.coeff (j.val + 1) * divSeries A B (n - 1 - j.val)
termination_by n => n
decreasing_by omega

private theorem sum_mul_divSeries {A B : ℤ[X]} (hB0 : B.coeff 0 = 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), B.coeff j * divSeries A B (n - j) = A.coeff n := by
  rw [Finset.sum_range_succ', Nat.sub_zero, hB0, one_mul, divSeries,
    ← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun j _ ↦ show B.coeff (j.val + 1) *
      divSeries A B (n - (j.val + 1)) = B.coeff (j.val + 1) * divSeries A B (n - 1 - j.val) by
      congr 2; omega]
  ring

private theorem double_sum_cauchy_swap {R : Type*} [CommRing R] (u v w : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), u i * (∑ j ∈ Finset.range (n - i + 1), v j * w (n - i - j)) =
      ∑ m ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (m + 1), u i * v (m - i)) * w (n - m) := by
  rw [Finset.sum_congr rfl fun i hi ↦ show u i *
        (∑ j ∈ Finset.range (n - i + 1), v j * w (n - i - j)) =
        ∑ j ∈ Finset.range (n + 1), if i + j ≤ n then u i * v j * w (n - (i + j)) else 0 by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.mul_sum, ← Finset.sum_filter, show (Finset.range (n + 1)).filter (fun j ↦ i + j ≤
        n) = Finset.range (n - i + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range]
                                         omega]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show n - i - j = n - (i + j) by omega]; ring,
    Finset.sum_congr rfl fun m hm ↦ show (∑ i ∈ Finset.range (m + 1), u i * v (m - i)) * w (n - m) =
        ∑ i ∈ Finset.range (n + 1), if i ≤ m then u i * v (m - i) * w (n - m) else 0 by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.sum_mul, ← Finset.sum_filter, show (Finset.range (n + 1)).filter (fun i ↦ i ≤ m) =
        Finset.range (m + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j ↦ i + j)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
    (fun _ _ _ _ heq ↦ by dsimp only at heq; omega)
    (fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨m - i, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩)
    (fun _ _ ↦ by rw [Nat.add_sub_cancel_left])

private theorem series_conv_eq_of_poly_conv_eq {A B : ℤ[X]} (hB0 : B.coeff 0 = 1) {u v : ℕ → ℝ}
    (hconv : ∀ n, ∑ j ∈ Finset.range (n + 1), (B.coeff j : ℝ) * u (n - j) =
      ∑ j ∈ Finset.range (n + 1), (A.coeff j : ℝ) * v (n - j)) :
    ∀ n, u n = ∑ j ∈ Finset.range (n + 1), (divSeries A B j : ℝ) * v (n - j) := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set err : ℕ → ℝ := fun m ↦ u m - ∑ j ∈ Finset.range (m + 1), (divSeries A B j : ℝ) * v (m - j)
    have hsum0 : ∑ i ∈ Finset.range (n + 1), (B.coeff i : ℝ) * err (n - i) = 0 := by
      rw [show ∑ i ∈ Finset.range (n + 1), (B.coeff i : ℝ) * err (n - i) =
          (∑ i ∈ Finset.range (n + 1), (B.coeff i : ℝ) * u (n - i)) -
          ∑ i ∈ Finset.range (n + 1), (B.coeff i : ℝ) *
            (∑ j ∈ Finset.range (n - i + 1), (divSeries A B j : ℝ) * v (n - i - j)) by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [err]; ring,
        double_sum_cauchy_swap, hconv n, Finset.sum_congr rfl fun m _ ↦ show
          (∑ i ∈ Finset.range (m + 1), (B.coeff i : ℝ) * (divSeries A B (m - i) : ℝ)) * v (n - m) =
            (A.coeff m : ℝ) * v (n - m) by
          congr 1; exact_mod_cast sum_mul_divSeries hB0 m, sub_self]
    rw [Finset.sum_range_succ', Nat.sub_zero, hB0, Int.cast_one, one_mul,
      Finset.sum_eq_zero fun i hi ↦ by
        dsimp only [err]
        rw [sub_eq_zero.mpr (ih _ (by have := Finset.mem_range.mp hi; omega)), mul_zero],
      zero_add] at hsum0
    exact sub_eq_zero.mp hsum0

private theorem divSeries_swap_sign {A B : ℤ[X]} (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hmin : ∀ j, 1 ≤ j → j < k → divSeries A B j = 0) :
    divSeries B A 0 = 1 ∧ (∀ j, 1 ≤ j → j < k → divSeries B A j = 0) ∧
      divSeries B A k = -divSeries A B k := by
  have hd0 : ∀ {P Q : ℤ[X]}, P.coeff 0 = 1 → Q.coeff 0 = 1 → divSeries P Q 0 = 1 :=
    fun {P Q} hP0 hQ0 ↦ by
      have h := sum_mul_divSeries (A := P) hQ0 0
      rwa [Finset.sum_range_one, Nat.sub_zero, hQ0, one_mul, hP0] at h
  have hstep : ∀ {P Q : ℤ[X]}, P.coeff 0 = 1 → Q.coeff 0 = 1 → ∀ m, 1 ≤ m →
      (∀ j, 1 ≤ j → j < m → divSeries P Q j = 0) → P.coeff m = Q.coeff m + divSeries P Q m :=
    fun {P Q} hP0 hQ0 m hm h0 ↦ by
      have h := sum_mul_divSeries (A := P) hQ0 m
      rw [Finset.sum_range_succ', Nat.sub_zero, hQ0, one_mul, show m = (m - 1) + 1 by omega,
        Finset.sum_range_succ, show m - 1 + 1 = m by omega, Nat.sub_self, hd0 hP0 hQ0, mul_one,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [h0 (m - (j + 1)) (by have := Finset.mem_range.mp hj; omega)
            (by have := Finset.mem_range.mp hj; omega), mul_zero], zero_add] at h
      linarith
  have hAB_lt : ∀ m, 1 ≤ m → m < k → A.coeff m = B.coeff m := fun m hm1 hmk ↦ by
    have := hstep hA0 hB0 m hm1 fun j hj1 hjm ↦ hmin j hj1 (lt_trans hjm hmk)
    rw [hmin m hm1 hmk, add_zero] at this; exact this
  have hAB_k := hstep hA0 hB0 k hk1 hmin
  have hb_lt : ∀ j, 1 ≤ j → j < k → divSeries B A j = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1 hjk
      have := hstep hB0 hA0 j hj1 fun i hi1 hij ↦ ih i hij hi1 (lt_trans hij hjk)
      rw [hAB_lt j hj1 hjk] at this; omega
  exact ⟨hd0 hB0 hA0, hb_lt, by have := hstep hB0 hA0 k hk1 hb_lt; omega⟩

private theorem norm_eval_reverse_eq_of_conj_eq {q : ℂ[X]} (hq : q.map (starRingEnd ℂ) = q)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖q.reverse.eval z‖ = ‖q.eval z‖ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hinv : z⁻¹ = starRingEnd ℂ z := inv_eq_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have hnorm := congr_arg norm (show q.reverse.eval z * (z⁻¹) ^ q.natDegree = q.eval z⁻¹ by
    simpa [invOf_eq_inv] using Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ q)
  simp only [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one] at hnorm
  rw [hnorm, hinv, show q.eval (starRingEnd ℂ z) = starRingEnd ℂ (q.eval z) by
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hq], Complex.norm_conj]

private theorem reverse_prod_X_sub_C_eval_ne_zero {R : Multiset ℂ}
    (hR : ∀ α ∈ R, ‖α‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((R.map fun α : ℂ ↦ X - C α).prod).reverse.eval z ≠ 0 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
      Polynomial.eval_mul]
    have hlin : (X - C α : ℂ[X]).reverse = C (-α) * X + C 1 := by
      ext k; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
      match k with
      | 0 => simp [Polynomial.revAt_le]
      | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
      | k + 2 => rw [Polynomial.revAt_eq_self_of_lt (by omega)]
                 simp [Polynomial.coeff_X, Polynomial.coeff_one]
    have h1 : (X - C α : ℂ[X]).reverse.eval z ≠ 0 := fun h0 ↦ by
      rw [hlin] at h0; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at h0
      have : ‖α‖ * ‖z‖ = 1 := by rw [← norm_mul, show α * z = 1 by linear_combination -h0, norm_one]
      nlinarith [hR α (Multiset.mem_cons_self α s), norm_nonneg α, norm_nonneg z]
    exact mul_ne_zero h1 (ih fun β hβ ↦ hR β (Multiset.mem_cons_of_mem hβ))

private theorem prod_X_sub_C_conj_eq {R : Multiset ℂ} (hR : R.map (starRingEnd ℂ) = R) :
    ((R.map fun α : ℂ ↦ X - C α).prod).map (starRingEnd ℂ) = (R.map fun α ↦ X - C α).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]; conv_rhs => rw [← hR, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun _ _ ↦ by simp

private theorem reverse_conj_eq {q : ℂ[X]} (hq : q.map (starRingEnd ℂ) = q) :
    q.reverse.map (starRingEnd ℂ) = q.reverse := by
  rw [Polynomial.reverse, ← Polynomial.reflect_map, hq]

private theorem re_poly_conv_eq (Q : ℂ[X]) (h : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Q.support.filter (· ≤ n), Q.coeff j * (h (n - j) : ℂ)).re =
      ∑ j ∈ Finset.range (n + 1), (Q.coeff j).re * h (n - j) := by
  rw [Complex.re_sum]
  have hsub : Q.support.filter (· ≤ n) ⊆ Finset.range (n + 1) := fun j hj ↦
    Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
  rw [Finset.sum_subset hsub fun j hj hnot ↦ by
    have h0 : Q.coeff j = 0 := by_contra fun hne ↦
      hnot (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
    simp [h0]]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Smyth's Theorem (1971)**: Every monic irreducible non-reciprocal integer polynomial `P ≠ X`
has Mahler measure at least the plastic constant `θ₀ ≈ 1.324718`. -/
theorem smyth_mahlerMeasure_ge_plasticConstant {P : ℤ[X]} (hm : P.Monic) (hirr : Irreducible P)
    (hnonrec : ¬ IsReciprocal P) (hX : P ≠ X) :
    Real.smythPlasticConstant ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hc0_ne : P.coeff 0 ≠ 0 := fun h0 ↦ by
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hXu | hqu
    · exact Polynomial.not_isUnit_X hXu
    · have hqd := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hqlc : q.leadingCoeff = 1 := by
        simpa [hm.leadingCoeff, Polynomial.leadingCoeff_mul] using
          (congr_arg Polynomial.leadingCoeff hq).symm
      exact hX (by rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hqd,
        show q.coeff 0 = 1 by rw [← hqd, ← Polynomial.leadingCoeff, hqlc], map_one, mul_one])
  by_cases h2 : 2 ≤ (P.coeff 0).natAbs
  · have : (2 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
      (show (2 : ℝ) ≤ |(P.coeff 0 : ℝ)| by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h2).trans
        (Polynomial.abs_coeff_zero_le_mahlerMeasure_int P)
    linarith [Real.smythPlasticConstant_lt]
  · have habs1 : (P.coeff 0).natAbs = 1 := by have := Int.natAbs_pos.mpr hc0_ne; omega
    set ε : ℤ := P.coeff 0
    have hε_cases : ε = 1 ∨ ε = -1 := Int.natAbs_eq_iff.mp habs1
    have hε_sq : ε * ε = 1 := by rcases hε_cases with h | h <;> simp [h]
    have hPdeg_pos : 0 < P.natDegree := by
      by_contra h0; have hd : P.natDegree = 0 := by omega
      exact hirr.not_isUnit ((show P = 1 by rw [Polynomial.eq_C_of_natDegree_eq_zero hd,
        show P.coeff 0 = 1 by rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff], map_one]) ▸
        isUnit_one)
    set PC : ℂ[X] := P.map (Int.castRingHom ℂ); have hPC_monic : PC.Monic := hm.map _
    have hPC_conj : PC.map (starRingEnd ℂ) = PC := by
      rw [Polynomial.map_map, show (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ
        from RingHom.ext fun _ ↦ by simp]
    have hPC_rev : PC.reverse = P.reverse.map (Int.castRingHom ℂ) := by
      rw [Polynomial.reverse, Polynomial.reverse, ← Polynomial.reflect_map,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hPrev0 : P.reverse.coeff 0 = 1 := by rw [Polynomial.coeff_zero_reverse, hm.leadingCoeff]
    have hno_unit : ∀ α ∈ PC.roots, ‖α‖ ≠ 1 := fun α hα ↦
      Polynomial.norm_ne_one_of_irreducible_not_isReciprocal hm hirr hnonrec hX (by
        rw [aeval_def, ← Polynomial.eval_map]; exact (Polynomial.mem_roots hPC_monic.ne_zero).mp hα)
    set R_in : Multiset ℂ := PC.roots.filter (fun α ↦ ‖α‖ < 1)
    set R_out : Multiset ℂ := PC.roots.filter (fun α ↦ 1 < ‖α‖)
    have hroots_split : PC.roots = R_in + R_out := by
      rw [← Multiset.filter_add_not (fun α : ℂ ↦ ‖α‖ < 1) PC.roots]
      congr 1; exact Multiset.filter_congr fun α hα ↦
        ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hno_unit α hα).symm, fun h ↦ not_lt.mpr h.le⟩
    set P_in : ℂ[X] := (R_in.map fun α ↦ X - C α).prod
    set P_out : ℂ[X] := (R_out.map fun α ↦ X - C α).prod
    have hPC_fac : PC = P_in * P_out := by
      have h1 := (IsAlgClosed.splits PC).eq_prod_roots
      rw [hPC_monic.leadingCoeff, map_one, one_mul, hroots_split, Multiset.map_add,
        Multiset.prod_add] at h1; exact h1
    have hmon : ∀ R : Multiset ℂ, (R.map fun α ↦ X - C α).prod.Monic := fun R ↦
      Polynomial.monic_multiset_prod_of_monic R _ fun α _ ↦ Polynomial.monic_X_sub_C α
    have hroots_conj : PC.roots.map (starRingEnd ℂ) = PC.roots := by
      have h2 : PC = ((PC.roots.map (starRingEnd ℂ)).map fun a ↦ X - C a).prod := by
        conv_lhs => rw [← hPC_conj, (IsAlgClosed.splits PC).eq_prod_roots]
        rw [hPC_monic.leadingCoeff, map_one, one_mul, Polynomial.map_multiset_prod,
          Multiset.map_map, Multiset.map_map]
        congr 1; exact Multiset.map_congr rfl fun _ _ ↦ by simp
      conv_rhs => rw [h2]; rw [Polynomial.roots_multiset_prod_X_sub_C]
    have hfilt_conj : ∀ (p : ℝ → Prop) [DecidablePred p],
        ((PC.roots.filter (fun α ↦ p ‖α‖)).map fun α ↦ X - C α).prod.map (starRingEnd ℂ) =
          ((PC.roots.filter (fun α ↦ p ‖α‖)).map fun α ↦ X - C α).prod := fun p _ ↦
      prod_X_sub_C_conj_eq <| by
        rw [show (PC.roots.filter (fun α ↦ p ‖α‖)).map (starRingEnd ℂ) =
          (PC.roots.map (starRingEnd ℂ)).filter (fun α ↦ p ‖α‖) by
          rw [Multiset.filter_map]; congr 1; ext; simp, hroots_conj]
    have hPin_conj : P_in.map (starRingEnd ℂ) = P_in := hfilt_conj (· < 1)
    have hPout_conj : P_out.map (starRingEnd ℂ) = P_out := hfilt_conj (1 < ·)
    have hPin_rev_ne0 : ∀ z : ℂ, ‖z‖ ≤ 1 → P_in.reverse.eval z ≠ 0 :=
      fun z hz ↦ reverse_prod_X_sub_C_eval_ne_zero (fun α hα ↦ (Multiset.mem_filter.mp hα).2) hz
    have hPout_ne0 : ∀ z : ℂ, ‖z‖ ≤ 1 → P_out.eval z ≠ 0 := fun z hz h0 ↦ by
      rw [Polynomial.eval_multiset_prod] at h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨q, hq, hq0⟩
      rcases Multiset.mem_map.mp hq with ⟨α, hα, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
      linarith [hq0 ▸ (Multiset.mem_filter.mp hα).2]
    have hcoeff0_prod : ∀ R : Multiset ℂ,
        ‖((R.map fun α : ℂ ↦ X - C α).prod).coeff 0‖ = (R.map fun α ↦ ‖α‖).prod := fun R ↦ by
      induction R using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero, norm_mul, ih,
          Multiset.map_cons, Multiset.prod_cons]; simp
    have hM_PC : PC.mahlerMeasure = ‖P_out.coeff 0‖ := by
      rw [hPC_fac, mahlerMeasure_mul, prod_mahlerMeasure_eq_mahlerMeasure_prod,
        prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map, Multiset.map_map, hcoeff0_prod,
        Multiset.prod_eq_one fun r hr ↦ by
          rcases Multiset.mem_map.mp hr with ⟨α, hα, rfl⟩
          simpa [mahlerMeasure_X_sub_C] using (Multiset.mem_filter.mp hα).2.le, one_mul]
      exact congr_arg Multiset.prod <| Multiset.map_congr rfl fun α hα ↦ by
        simpa [mahlerMeasure_X_sub_C] using (Multiset.mem_filter.mp hα).2.le
    have hc0_mul : P_in.coeff 0 * P_out.coeff 0 = (ε : ℂ) := by
      rw [← Polynomial.mul_coeff_zero, ← hPC_fac]; simp [PC, ε]
    have hM_gt1 : 1 < PC.mahlerMeasure := by
      by_cases hRout : R_out = 0
      · exfalso
        have hcard : R_in.card = P.natDegree := by
          have := congr_arg Multiset.card hroots_split
          rw [Multiset.card_add, hRout, Multiset.card_zero, add_zero,
            IsAlgClosed.card_roots_eq_natDegree,
            Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at this; exact this.symm
        have hlt1 : (R_in.map fun α ↦ ‖α‖).prod < 1 := by
          obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero
            (show R_in ≠ 0 from fun h ↦ by rw [h, Multiset.card_zero] at hcard; omega)
          rcases Multiset.exists_cons_of_mem hα₀ with ⟨s, hs⟩
          have hle1 : ∀ t : Multiset ℝ, (∀ x ∈ t, 0 ≤ x ∧ x ≤ 1) → 0 ≤ t.prod ∧ t.prod ≤ 1 := by
            intro t; induction t using Multiset.induction_on with
            | empty => intro _; simp
            | cons a u ih =>
              intro hu; rw [Multiset.prod_cons]
              have ha := hu a (Multiset.mem_cons_self a u)
              have hu' := ih fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx)
              exact ⟨by nlinarith, by nlinarith⟩
          rw [hs, Multiset.map_cons, Multiset.prod_cons]
          have hs_bd := hle1 (s.map fun α ↦ ‖α‖) fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨γ, hγ, rfl⟩
            exact ⟨norm_nonneg γ, (Multiset.mem_filter.mp (hs ▸ Multiset.mem_cons_of_mem hγ)).2.le⟩
          nlinarith [(Multiset.mem_filter.mp hα₀).2, norm_nonneg α₀]
        have := congr_arg norm hc0_mul
        rw [show P_out = 1 by simp [P_out, hRout], show (1 : ℂ[X]).coeff 0 = 1 by simp, mul_one,
          hcoeff0_prod, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, habs1] at this
        norm_num at this; linarith
      · obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hRout
        rcases Multiset.exists_cons_of_mem hα₀ with ⟨s, hs⟩
        rw [hM_PC, hcoeff0_prod, hs, Multiset.map_cons, Multiset.prod_cons]
        have hs_ge : 1 ≤ (s.map fun α ↦ ‖α‖).prod := Multiset.one_le_prod fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨γ, hγ, rfl⟩
          exact (Multiset.mem_filter.mp (hs ▸ Multiset.mem_cons_of_mem hγ)).2.le
        nlinarith [(Multiset.mem_filter.mp hα₀).2]
    set c : ℝ := PC.mahlerMeasure⁻¹
    have hc0 : 0 < c := inv_pos.mpr (lt_trans zero_lt_one hM_gt1)
    have hc1 : c < 1 := inv_lt_one_of_one_lt₀ hM_gt1
    have hcM : c * PC.mahlerMeasure = 1 := inv_mul_cancel₀ (lt_trans zero_lt_one hM_gt1).ne'
    have hre_c0 : ∀ {Q : ℂ[X]}, Q.map (starRingEnd ℂ) = Q → ((Q.coeff 0).re : ℂ) = Q.coeff 0 :=
      fun hQ ↦ Complex.conj_eq_iff_re.mp (by simpa using congr_arg (fun q : ℂ[X] ↦ q.coeff 0) hQ)
    have hPin_c0 := hre_c0 hPin_conj; have hPout_c0 := hre_c0 hPout_conj
    have hPout_abs : |(P_out.coeff 0).re| = PC.mahlerMeasure := by
      rw [hM_PC]; conv_rhs => rw [← hPout_c0]; rw [Complex.norm_real, Real.norm_eq_abs]
    have hre_mul : (P_in.coeff 0).re * (P_out.coeff 0).re = (ε : ℝ) := by
      have := congr_arg Complex.re hc0_mul; rw [← hPin_c0, ← hPout_c0] at this; simpa using this
    have hPin_abs : |(P_in.coeff 0).re| = c := by
      have h1 : |(P_in.coeff 0).re| * PC.mahlerMeasure = 1 := by
        rw [← hPout_abs, ← abs_mul, hre_mul]; rcases hε_cases with h | h <;> simp [h]
      dsimp only [c]; field_simp [(lt_trans zero_lt_one hM_gt1).ne']; linarith
    let sgn : ℝ → ℝ := fun x ↦ if 0 < x then 1 else -1
    have hsgn_mul : ∀ x : ℝ, sgn x * x = |x| := fun x ↦ by
      dsimp only [sgn]; split_ifs with h <;> simp [abs_of_pos, abs_of_nonpos, le_of_not_gt, *]
    have hsgn_abs : ∀ x : ℝ, |sgn x| = 1 := fun x ↦ by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_sq : ∀ x : ℝ, sgn x * sgn x = 1 := fun x ↦ by dsimp only [sgn]; split_ifs <;> norm_num
    set ε₁ : ℝ := sgn (P_in.coeff 0).re; set ε₂ : ℝ := sgn (P_out.coeff 0).re
    have hε₁_mul : ε₁ * (P_in.coeff 0).re = c := (hsgn_mul _).trans hPin_abs
    have hε₂_mul : ε₂ * (P_out.coeff 0).re = PC.mahlerMeasure := (hsgn_mul _).trans hPout_abs
    have hε_prod : ε₁ * ε₂ = (ε : ℝ) := by
      have h1 : (ε₁ * ε₂) * (ε : ℝ) = 1 := by
        rw [← hre_mul, show (ε₁ * ε₂) * ((P_in.coeff 0).re * (P_out.coeff 0).re) =
          (ε₁ * (P_in.coeff 0).re) * (ε₂ * (P_out.coeff 0).re) by ring, hε₁_mul, hε₂_mul, hcM]
      have hεR : (ε : ℝ) * (ε : ℝ) = 1 := by exact_mod_cast hε_sq
      linear_combination (ε : ℝ) * h1 - (ε₁ * ε₂) * hεR
    obtain ⟨f, hf_sum, hf_eval⟩ := exists_real_powerSeries_div_of_no_roots_closedBall
      (A := C (ε₁ : ℂ) * P_in) (B := P_in.reverse)
      (by rw [Polynomial.map_mul, Polynomial.map_C, Complex.conj_ofReal, hPin_conj])
      (reverse_conj_eq hPin_conj) hPin_rev_ne0
    obtain ⟨g, hg_sum, hg_eval⟩ := exists_real_powerSeries_div_of_no_roots_closedBall
      (A := C (ε₂ : ℂ) * P_out.reverse) (B := P_out)
      (by rw [Polynomial.map_mul, Polynomial.map_C, Complex.conj_ofReal,
        reverse_conj_eq hPout_conj]) hPout_conj hPout_ne0
    have htsum0 : ∀ h : ℕ → ℝ, ∑' n, (h n : ℂ) * (0 : ℂ) ^ n = (h 0 : ℂ) := fun h ↦ by
      rw [tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]; simp
    have hf0 : f 0 = c := by
      have h0 := hf_eval 0 (by simp)
      rw [htsum0, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
        (hmon R_in).leadingCoeff, div_one, ← hPin_c0] at h0
      simpa [hε₁_mul] using congr_arg Complex.re h0
    have hg0 : g 0 = c := by
      have h0 := hg_eval 0 (by simp)
      rw [htsum0, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
        (hmon R_out).leadingCoeff, mul_one, ← hPout_c0] at h0
      have hdiv : ε₂ / (P_out.coeff 0).re = c := by
        have hε₂_ne : ε₂ ≠ 0 := fun h ↦ by
          have h1 : ε₂ * ε₂ = 1 := hsgn_sq _; rw [h, zero_mul] at h1; norm_num at h1
        rw [← mul_div_mul_left _ _ hε₂_ne, hsgn_sq, hε₂_mul, one_div]
      simpa [hdiv] using congr_arg Complex.re h0
    have hmk_con : ∀ {h : ℕ → ℝ} {A B : ℂ[X]} {x : ℝ}, Summable (fun n ↦ |h n|) →
        (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, (h n : ℂ) * z ^ n = (C (sgn x : ℂ) * A).eval z / B.eval z) →
        (∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ = ‖A.eval z‖) → IsContraction h :=
      fun hs hev hnorm ↦ parseval_contraction_of_tsum_norm_le_one hs fun z hz ↦ by
        rw [hev z hz.le, Polynomial.eval_mul, Polynomial.eval_C, norm_div, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul, hnorm z hz]
        exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
    have hf_con := hmk_con hf_sum hf_eval fun z hz ↦ norm_eval_reverse_eq_of_conj_eq hPin_conj hz
    have hg_con := hmk_con hg_sum hg_eval fun z hz ↦
      (norm_eval_reverse_eq_of_conj_eq hPout_conj hz).symm
    have hconv_eq : ∀ n,
        ∑ j ∈ Finset.range (n + 1), (P.reverse.coeff j : ℝ) * f (n - j) =
          ∑ j ∈ Finset.range (n + 1), ((C ε * P).coeff j : ℝ) * g (n - j) := by
      have hL := tsum_mul_poly_eval (hf_sum.congr fun _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]) PC.reverse
      have hR := tsum_mul_poly_eval (hg_sum.congr fun _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]) (C (ε : ℂ) * PC)
      set vL : ℕ → ℂ := fun n ↦ ∑ j ∈ PC.reverse.support.filter (· ≤ n),
        PC.reverse.coeff j * (f (n - j) : ℂ)
      set vR : ℕ → ℂ := fun n ↦ ∑ j ∈ (C (ε : ℂ) * PC).support.filter (· ≤ n),
        (C (ε : ℂ) * PC).coeff j * (g (n - j) : ℂ)
      have hds : Summable (fun n ↦ ‖vL n - vR n‖) :=
        (hL.1.add hR.1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
      have hd0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' n, (vL n - vR n) * z ^ n = 0 := fun z hz ↦ by
        rw [show (fun n ↦ (vL n - vR n) * z ^ n) = fun n ↦ vL n * z ^ n - vR n * z ^ n by
            ext; ring,
          (summable_mul_pow_of_norm hL.1 hz).tsum_sub (summable_mul_pow_of_norm hR.1 hz),
          hL.2 z hz, hR.2 z hz, hf_eval z hz, hg_eval z hz,
          show PC.reverse = P_in.reverse * P_out.reverse by
            rw [hPC_fac, Polynomial.reverse_mul_of_domain], hPC_fac]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        have hε_eq : (ε : ℂ) * (ε₂ : ℂ) = (ε₁ : ℂ) := by
          exact_mod_cast (show (ε : ℝ) * ε₂ = ε₁ by rw [← hε_prod, mul_assoc, hsgn_sq, mul_one])
        field_simp [hPin_rev_ne0 z hz, hPout_ne0 z hz]
        linear_combination (P_in.eval z * P_out.reverse.eval z) * (-hε_eq)
      intro n
      have hre := congr_arg Complex.re (sub_eq_zero.mp (tsum_eq_zero_imp_coeff_zero hds hd0 n))
      rw [re_poly_conv_eq PC.reverse f n, re_poly_conv_eq (C (ε : ℂ) * PC) g n] at hre
      refine (Finset.sum_congr rfl fun _ _ ↦ ?_).symm.trans
        (hre.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
      · rw [hPC_rev, Polynomial.coeff_map, Int.coe_castRingHom]; simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Int.coe_castRingHom]; simp
    have hεP0 : (C ε * P).coeff 0 = 1 := by rw [Polynomial.coeff_C_mul]; exact hε_sq
    set a : ℕ → ℤ := divSeries (C ε * P) P.reverse
    have ha0 : a 0 = 1 := by
      have h := sum_mul_divSeries (A := C ε * P) hPrev0 0
      rwa [Finset.sum_range_one, Nat.sub_zero, hPrev0, one_mul, hεP0] at h
    have hfg := series_conv_eq_of_poly_conv_eq hPrev0 hconv_eq
    have hex_ne : ∃ n, 1 ≤ n ∧ a n ≠ 0 := by
      by_contra hall; push Not at hall
      have hrev_eq : P.reverse = C ε * P := by
        ext n; have h := sum_mul_divSeries (A := C ε * P) hPrev0 n
        rw [Finset.sum_range_succ, Nat.sub_self, show divSeries (C ε * P) P.reverse 0 = 1 from ha0,
          mul_one, Finset.sum_eq_zero fun j hj ↦ by
            rw [show divSeries (C ε * P) P.reverse (n - j) = 0 from
              hall (n - j) (by have := Finset.mem_range.mp hj; omega), mul_zero], zero_add] at h
        exact h
      apply hnonrec; rw [isReciprocal_def]
      rcases hε_cases with h | h
      · exact Or.inl (by rw [hrev_eq, h, map_one, one_mul])
      · exact Or.inr (by rw [hrev_eq, h, map_neg, map_one, neg_one_mul])
    classical
    set k := Nat.find hex_ne
    have hk_spec : 1 ≤ k ∧ a k ≠ 0 := Nat.find_spec hex_ne
    have hk1 : 1 ≤ k := hk_spec.1; have hak_ne : a k ≠ 0 := hk_spec.2
    have hak_min : ∀ j, 1 ≤ j → j < k → a j = 0 := fun j hj1 hjk ↦
      by_contra fun hne ↦ Nat.find_min hex_ne hjk ⟨hj1, hne⟩
    rw [← inv_inv PC.mahlerMeasure]
    by_cases hak_pos : 1 ≤ a k
    · exact smyth_contraction_core hc0 hc1 hf0 hg0 hf_con hg_con ha0 hfg hk1 hak_min hak_pos
    · have ⟨hb0, hbk_min, hbk_eq⟩ := divSeries_swap_sign hεP0 hPrev0 hk1 hak_min
      have hgf := series_conv_eq_of_poly_conv_eq hεP0 fun n ↦ (hconv_eq n).symm
      exact smyth_contraction_core hc0 hc1 hg0 hf0 hg_con hf_con hb0 hgf hk1 hbk_min
        (by rw [hbk_eq]; change 1 ≤ -a k; omega)

/-- Attainment of Smyth's lower bound: `X ^ 3 - X - 1` is monic, irreducible, non-reciprocal,
distinct from `X`, and has Mahler measure equal to `PaperLib.Real.smythPlasticConstant`. -/
theorem smyth_mahlerMeasure_attained :
    smythPlasticPoly.Monic ∧ Irreducible smythPlasticPoly ∧ ¬ IsReciprocal smythPlasticPoly ∧
      smythPlasticPoly ≠ X ∧
      (smythPlasticPoly.map (Int.castRingHom ℂ)).mahlerMeasure = Real.smythPlasticConstant :=
  ⟨smythPlasticPoly_monic, smythPlasticPoly_irreducible, smythPlasticPoly_not_isReciprocal,
    smythPlasticPoly_ne_X, smythPlasticPoly_mahlerMeasure_eq⟩

end PaperLib.Polynomial

/-! ### Section 4: Algebraic-integer formulation of Smyth's theorem -/

namespace PaperLib.NumberField

/-- **Smyth's Theorem for algebraic integers**: Every nonzero algebraic integer `α` whose integer
minimal polynomial is not reciprocal satisfies
`PaperLib.Real.smythPlasticConstant ≤ TauCeti.mahlerMeasure α`. -/
theorem smyth_mahlerMeasure_ge_plasticConstant {F : Type*} [Field F] [CharZero F] {α : F}
    (hint : IsIntegral ℤ α) (h0 : α ≠ 0)
    (hnonrec : ¬ PaperLib.Polynomial.IsReciprocal (minpoly ℤ α)) :
    PaperLib.Real.smythPlasticConstant ≤ TauCeti.mahlerMeasure α := by
  rw [mahlerMeasure_eq_minpoly_int hint]
  have hneX : minpoly ℤ α ≠ _root_.Polynomial.X := fun hX ↦ by
    have hroot : _root_.Polynomial.aeval α (minpoly ℤ α) = 0 := minpoly.aeval ℤ α
    rw [hX, _root_.Polynomial.aeval_X] at hroot; exact h0 hroot
  exact PaperLib.Polynomial.smyth_mahlerMeasure_ge_plasticConstant (minpoly.monic hint)
    (minpoly.irreducible hint) hnonrec hneX

end PaperLib.NumberField

/-! ### Section 5: Lehmer's degree-10 irreducible reciprocal sharpness witness -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Lehmer's degree-10 reciprocal polynomial
`X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1 ∈ ℤ[X]`. -/
noncomputable def lehmerPoly : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

theorem lehmerPoly_def :
    lehmerPoly = X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by rfl

/-- Lehmer's polynomial has degree `10`. -/
@[simp]
theorem lehmerPoly_natDegree : lehmerPoly.natDegree = 10 := by rw [lehmerPoly_def]; compute_degree!

/-- Lehmer's polynomial is monic. -/
@[simp]
theorem lehmerPoly_monic : lehmerPoly.Monic := by rw [lehmerPoly_def]; monicity!

/-- Lehmer's polynomial is self-reciprocal (`lehmerPoly.reverse = lehmerPoly`). -/
@[simp]
theorem lehmerPoly_isReciprocal : IsReciprocal lehmerPoly := by
  rw [isReciprocal_def]; left; ext k
  rw [Polynomial.coeff_reverse, lehmerPoly_natDegree]
  by_cases hk : k ≤ 10
  · rw [Polynomial.revAt_le hk, lehmerPoly_def]
    interval_cases k <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one] <;> norm_num
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private theorem prod_X_sub_C_dvd_of_roots :
    ∀ (l : List ℝ) (Q : ℝ[X]), l.Nodup → (∀ t ∈ l, Q.eval t = 0) →
      (l.map fun t ↦ X - C t).prod ∣ Q := fun l ↦ by
  induction l with
  | nil => intro _ _ _; simp
  | cons t ts ih =>
    intro Q hnd hroots; rw [List.nodup_cons] at hnd
    rcases Polynomial.dvd_iff_isRoot.mpr (hroots t List.mem_cons_self) with ⟨Q', hQ'⟩
    have hts : ∀ s ∈ ts, Q'.eval s = 0 := fun s hs ↦ by
      have hev := congr_arg (Polynomial.eval s) hQ'
      rw [hroots s (List.mem_cons_of_mem t hs), Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr fun h ↦ hnd.1 (h ▸ hs))
    rcases ih Q' hnd.2 hts with ⟨R, hR⟩
    exact ⟨R, by rw [List.map_cons, List.prod_cons, hQ', hR]; ring⟩

private theorem lehmerPoly_factorization :
    ∃ (t₁ t₂ t₃ t₄ t₅ : ℝ),
      -2 < t₁ ∧ t₁ < 2 ∧ -2 < t₂ ∧ t₂ < 2 ∧ -2 < t₃ ∧ t₃ < 2 ∧ -2 < t₄ ∧ t₄ < 2 ∧
      2 < t₅ ∧ t₅ < (203 : ℝ) / 100 ∧
      lehmerPoly.map (Int.castRingHom ℂ) =
        (X ^ 2 - C (t₁ : ℂ) * X + 1) * (X ^ 2 - C (t₂ : ℂ) * X + 1) *
        (X ^ 2 - C (t₃ : ℂ) * X + 1) * (X ^ 2 - C (t₄ : ℂ) * X + 1) *
        (X ^ 2 - C (t₅ : ℂ) * X + 1) := by
  set Q : ℝ[X] := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3
  have hQe : ∀ x : ℝ, Q.eval x = x ^ 5 + x ^ 4 - 5 * x ^ 3 - 5 * x ^ 2 + 4 * x + 3 :=
    fun _ ↦ by simp [Q]
  have hivt : ∀ a b : ℝ, a < b → Q.eval a * Q.eval b < 0 → ∃ t, a < t ∧ t < b ∧ Q.eval t = 0 :=
    fun a b hab h ↦ by
      have hsign := (mul_neg_iff.mp h).symm
      obtain ⟨t, ht, hQt⟩ : ∃ t ∈ Set.Icc a b, Q.eval t = 0 := by
        rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact intermediate_value_Icc hab.le Q.continuous.continuousOn ⟨ha.le, hb.le⟩
        · exact intermediate_value_Icc' hab.le Q.continuous.continuousOn ⟨hb.le, ha.le⟩
      exact ⟨t, lt_of_le_of_ne ht.1 fun he ↦ by rcases hsign with ⟨ha, _⟩ | ⟨ha,
        _⟩ <;> linarith [he ▸ hQt],
        lt_of_le_of_ne ht.2 fun he ↦ by rcases hsign with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith [he ▸ hQt],
          hQt⟩
  obtain ⟨t₁, ht₁a, ht₁b, hQt₁⟩ := hivt (-2) (-3 / 2) (by norm_num) (by rw [hQe, hQe]; norm_num)
  obtain ⟨t₂, ht₂a, ht₂b, hQt₂⟩ := hivt (-3 / 2) (-1) (by norm_num) (by rw [hQe, hQe]; norm_num)
  obtain ⟨t₃, ht₃a, ht₃b, hQt₃⟩ := hivt (-1) 0 (by norm_num) (by rw [hQe, hQe]; norm_num)
  obtain ⟨t₄, ht₄a, ht₄b, hQt₄⟩ := hivt 0 1 (by norm_num) (by rw [hQe, hQe]; norm_num)
  obtain ⟨t₅, ht₅a, ht₅b, hQt₅⟩ := hivt 2 (203 / 100) (by norm_num) (by rw [hQe, hQe]; norm_num)
  have hQ_fac : Q = (X - C t₁) * (X - C t₂) * (X - C t₃) * (X - C t₄) * (X - C t₅) := by
    have hnd : ([t₁, t₂, t₃, t₄, t₅] : List ℝ).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    have hdvd := prod_X_sub_C_dvd_of_roots [t₁, t₂, t₃, t₄, t₅] Q hnd fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdvd
    rcases hdvd with ⟨q, hq⟩
    set P5 : ℝ[X] := (X - C t₁) * (X - C t₂) * (X - C t₃) * (X - C t₄) * (X - C t₅)
    have hq_eq : Q = P5 * q := by rw [hq]; dsimp only [P5]; ring
    have hQ_deg : Q.natDegree = 5 := by dsimp only [Q]; compute_degree!
    have hQ_mon : Q.Monic := by dsimp only [Q]; monicity!
    have hP5_mon : P5.Monic := by dsimp only [P5]; monicity!
    have hP5_deg : P5.natDegree = 5 := by dsimp only [P5]; compute_degree!
    have hq_ne : q ≠ 0 := fun h ↦ hQ_mon.ne_zero (by rw [hq_eq, h, mul_zero])
    have hqd : q.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hq_eq
      rw [hQ_deg, Polynomial.natDegree_mul hP5_mon.ne_zero hq_ne, hP5_deg] at this; omega
    have hqlc : q.leadingCoeff = 1 := by
      simpa [hQ_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP5_mon.leadingCoeff] using
        (congr_arg Polynomial.leadingCoeff hq_eq).symm
    rw [hq_eq, Polynomial.eq_C_of_natDegree_eq_zero hqd,
      show q.coeff 0 = 1 by rw [← hqd, ← Polynomial.leadingCoeff, hqlc], map_one, mul_one]
  refine ⟨t₁, t₂, t₃, t₄, t₅, ht₁a, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ht₅a, ht₅b, ?_⟩
  apply Polynomial.funext; intro z
  by_cases hz : z = 0
  · subst hz; simp [lehmerPoly_def]
  · have hLHS : (lehmerPoly.map (Int.castRingHom ℂ)).eval z =
        z ^ 5 * (Q.map (algebraMap ℝ ℂ)).eval (z + z⁻¹) := by
      rw [lehmerPoly_def]; simp [Q]; field_simp [hz]; ring
    rw [hLHS, hQ_fac]; simp [Complex.coe_algebraMap]; field_simp [hz]; ring

private theorem mahlerMeasure_quad_unit_circle {t : ℝ} (ht1 : -2 < t) (ht2 : t < 2) :
    (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = 1 ∧
      ∀ z ∈ (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]).roots, ‖z‖ ≤ 1 := by
  set s := Real.sqrt (1 - t ^ 2 / 4)
  have hs_sq : s ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  set w₁ : ℂ := ((t / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I
  set w₂ : ℂ := ((t / 2 : ℝ) : ℂ) - (s : ℂ) * Complex.I
  have hfac : (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]) = (X - C w₁) * (X - C w₂) := by
    have : (X - C w₁) * (X - C w₂) = X ^ 2 - C (w₁ + w₂) * X + C (w₁ * w₂) := by
      simp only [map_add, map_mul]; ring
    rw [this, show w₁ + w₂ = (t : ℂ) from Complex.ext (by simp [w₁, w₂]) (by simp [w₁, w₂]),
      show w₁ * w₂ = 1 from Complex.ext (by simp [w₁, w₂]; nlinarith) (by simp [w₁, w₂]; ring),
      map_one]
  have hn : ∀ w : ℂ, w.re = t / 2 → w.im ^ 2 = s ^ 2 → ‖w‖ = 1 := fun w hre him ↦ by
    have : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]; nlinarith
    nlinarith [norm_nonneg w]
  have hn₁ : ‖w₁‖ = 1 := hn w₁ (by simp [w₁]) (by simp [w₁])
  have hn₂ : ‖w₂‖ = 1 := hn w₂ (by simp [w₂]) (by simp [w₂])
  refine ⟨by rw [hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, hn₁, hn₂]
             norm_num, fun z hz ↦ ?_⟩
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> linarith

private theorem mahlerMeasure_quad_real_gt_two {t : ℝ} (ht1 : 2 < t) (ht2 : t < (203 : ℝ) / 100) :
    ∃ r : ℝ, 1 < r ∧ r < (13 : ℝ) / 10 ∧
      (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]) = (X - C (r : ℂ)) * (X - C ((r⁻¹ : ℝ) : ℂ)) ∧
      (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = r := by
  set s := Real.sqrt (t ^ 2 - 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set r : ℝ := (t + s) / 2; have hr1 : 1 < r := by dsimp only [r]; linarith
  have hr_add : r + r⁻¹ = t := by
    rw [inv_eq_of_mul_eq_one_right (by dsimp only [r]; nlinarith : r * ((t - s) / 2) = 1)]
    dsimp only [r]; ring
  have hr_lt : r < (13 : ℝ) / 10 := by
    have hsq : r ^ 2 - t * r + 1 = 0 := by dsimp only [r]; nlinarith
    by_contra hge; push Not at hge; nlinarith [sq_nonneg (r - 13 / 10)]
  have hfac : (X ^ 2 - C (t : ℂ) * X + 1 : ℂ[X]) = (X - C (r : ℂ)) * (X - C ((r⁻¹ : ℝ) : ℂ)) := by
    have : (X - C (r : ℂ)) * (X - C ((r⁻¹ : ℝ) : ℂ)) =
        X ^ 2 - C ((r : ℂ) + ((r⁻¹ : ℝ) : ℂ)) * X + C ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) := by
      simp only [map_add, map_mul]; ring
    rw [this, show (r : ℂ) + ((r⁻¹ : ℝ) : ℂ) = (t : ℂ) by exact_mod_cast hr_add,
      show (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ (by linarith : r ≠ 0),
      map_one]
  refine ⟨r, hr1, hr_lt, hfac, ?_⟩
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
    max_eq_right hr1.le, max_eq_left (inv_le_one_of_one_le₀ hr1.le), mul_one]

private theorem lehmerPoly_mahlerMeasure_bounds :
    1 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure < (13 : ℝ) / 10 := by
  obtain ⟨t₁, t₂, t₃, t₄, t₅, ht₁a, ht₁b, ht₂a, ht₂b, ht₃a, ht₃b, ht₄a, ht₄b, ht₅a, ht₅b, hfac⟩ :=
    lehmerPoly_factorization
  obtain ⟨r, hr1, hr_lt, _, hM₅⟩ := mahlerMeasure_quad_real_gt_two ht₅a ht₅b
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul,
    (mahlerMeasure_quad_unit_circle ht₁a ht₁b).1, (mahlerMeasure_quad_unit_circle ht₂a ht₂b).1,
    (mahlerMeasure_quad_unit_circle ht₃a ht₃b).1, (mahlerMeasure_quad_unit_circle ht₄a ht₄b).1, hM₅]
  exact ⟨by linarith, by linarith⟩

/-- Lehmer's polynomial has Mahler measure strictly greater than `1`. -/
theorem lehmerPoly_mahlerMeasure_gt_one :
    1 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure :=
  lehmerPoly_mahlerMeasure_bounds.1

/-- Lehmer's polynomial has Mahler measure strictly smaller than the plastic constant `θ₀`. -/
theorem lehmerPoly_mahlerMeasure_lt_plasticConstant :
    (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure < Real.smythPlasticConstant := by
  linarith [lehmerPoly_mahlerMeasure_bounds.2, Real.smythPlasticConstant_gt]

private theorem nat_le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  suffices h : ∀ m : ℕ, m ≤ (if Even m then 2 else 1) * m.totient ^ 2 by
    have := h n; split_ifs at this <;> omega
  intro m; induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.totient_prime_pow hp (Nat.succ_pos j), Nat.add_one_sub_one, mul_pow]
      by_cases hp2 : p = 2
      · subst hp2
        have hev : Even (2 ^ (j + 1)) := by rw [pow_succ]; exact even_two.mul_left _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, pow_succ, mul_comm (2 ^ j)]
        simpa using Nat.mul_le_mul_left 2 (Nat.le_self_pow two_ne_zero (2 ^ j))
      · have hne : ¬ Even (p ^ (j + 1)) := fun h ↦ by
          have := (hp.dvd_iff_eq (by norm_num)).mp
            (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp h)); omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, one_mul, pow_succ]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          cases p with | zero => omega | succ q => simp; nlinarith
        exact Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) hp_sq
  | coprime a b _ _ hcop iha ihb =>
    rw [Nat.totient_mul hcop, mul_pow]; have hmul := Nat.mul_le_mul iha ihb
    by_cases ha : Even a <;> by_cases hb : Even b
    · have := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
      rw [hcop.gcd_eq_one] at this; omega
    · simp only [ha, hb, ↓reduceIte, one_mul, Nat.even_mul, true_or] at hmul ⊢; nlinarith
    · simp only [ha, hb, ↓reduceIte, one_mul, Nat.even_mul, or_true] at hmul ⊢; nlinarith
    · simp only [ha, hb, ↓reduceIte, one_mul, Nat.even_mul, or_self] at hmul ⊢; exact hmul

private def checkPow2Mod1291 (acc : ZMod 1291) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (acc ≠ 1) && checkPow2Mod1291 (2 * acc) k

private theorem checkPow2Mod1291_spec :
    ∀ (k : ℕ) (acc : ZMod 1291), checkPow2Mod1291 acc k = true →
      ∀ j, j < k → (2 : ZMod 1291) ^ j * acc ≠ 1 := fun k ↦ by
  induction k with
  | zero => intro _ _ j hj; omega
  | succ k ih =>
    intro acc h j hj
    simp only [checkPow2Mod1291, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j => have := ih (2 * acc) h.2 j (by omega); rwa [pow_succ, mul_assoc]

private theorem zmod_1291_pow_two_ne_one {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 162) :
    (2 : ZMod 1291) ^ n ≠ 1 := by
  have h := checkPow2Mod1291_spec 162 2 (by decide) (n - 1) (by omega)
  rwa [← pow_succ, Nat.sub_add_cancel hn1] at h

/-- Lehmer's degree-10 reciprocal polynomial is irreducible in `ℤ[X]`. -/
theorem lehmerPoly_irreducible : Irreducible lehmerPoly := by
  refine monic_irreducible_of_no_factor lehmerPoly_monic (by rw [lehmerPoly_natDegree]; omega) ?_
  intro A B hAB hA_u hB_u hA1 hB1
  have hdeg : A.natDegree + B.natDegree = 10 := by
    have := congr_arg Polynomial.natDegree hAB
    rw [lehmerPoly_natDegree, Polynomial.natDegree_mul (fun h ↦ by simp [h] at hA1)
      (fun h ↦ by simp [h] at hB1)] at this; exact this.symm
  obtain ⟨t₁, t₂, t₃, t₄, t₅, ht₁a, ht₁b, ht₂a, ht₂b, ht₃a, ht₃b, ht₄a, ht₄b, ht₅a, ht₅b, hfac⟩ :=
    lehmerPoly_factorization
  obtain ⟨r, hr1, _, hfac₅, _⟩ := mahlerMeasure_quad_real_gt_two ht₅a ht₅b
  set LC := lehmerPoly.map (Int.castRingHom ℂ)
  set AC := A.map (Int.castRingHom ℂ); set BC := B.map (Int.castRingHom ℂ)
  have hLC_eq : LC = AC * BC := by rw [← Polynomial.map_mul, ← hAB]
  have hLC_ne : LC ≠ 0 := (lehmerPoly_monic.map (Int.castRingHom ℂ)).ne_zero
  have hcard_gt1 : (LC.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
    have hfilt0 : ∀ q : ℂ[X], (∀ z ∈ q.roots, ‖z‖ ≤ 1) →
        q.roots.filter (fun z ↦ 1 < ‖z‖) = 0 := fun q hq ↦
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt.mpr (hq z hz)
    have hL_roots : LC.roots =
        (X ^ 2 - C (t₁ : ℂ) * X + 1).roots + (X ^ 2 - C (t₂ : ℂ) * X + 1).roots +
        (X ^ 2 - C (t₃ : ℂ) * X + 1).roots + (X ^ 2 - C (t₄ : ℂ) * X + 1).roots +
        (X ^ 2 - C (t₅ : ℂ) * X + 1).roots := by
      have hne' := hLC_ne; rw [show LC = _ from hfac] at hne' ⊢
      repeat rw [Polynomial.roots_mul]
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne'))
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul hne')
      · exact left_ne_zero_of_mul hne'
      · exact hne'
    rw [hL_roots]; simp only [Multiset.filter_add,
      hfilt0 _ (mahlerMeasure_quad_unit_circle ht₁a ht₁b).2,
      hfilt0 _ (mahlerMeasure_quad_unit_circle ht₂a ht₂b).2,
      hfilt0 _ (mahlerMeasure_quad_unit_circle ht₃a ht₃b).2,
      hfilt0 _ (mahlerMeasure_quad_unit_circle ht₄a ht₄b).2, zero_add]
    rw [hfac₅, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.filter_add, Multiset.card_add]
    have hr_gt : 1 < ‖(r : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hrinv_le : ¬ 1 < ‖((r : ℂ)⁻¹)‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact not_lt.mpr (inv_le_one_of_one_le₀ hr1.le)
    simp only [Complex.ofReal_inv, Multiset.filter_singleton, hr_gt, hrinv_le, ↓reduceIte,
      Multiset.card_singleton]; rfl
  have hcard_sum : (AC.roots.filter (fun z ↦ 1 < ‖z‖)).card +
      (BC.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
    rw [← Multiset.card_add, ← Multiset.filter_add, ← Polynomial.roots_mul (hLC_eq ▸ hLC_ne),
      ← hLC_eq, hcard_gt1]
  have hfilt_le : ∀ (Q : ℂ[X]), (Q.roots.filter (fun w ↦ 1 < ‖w‖)).card = 0 →
      ∀ z ∈ Q.roots, ‖z‖ ≤ 1 := fun Q hQ z hz ↦ by_contra fun hgt ↦ by
    push Not at hgt
    have hmem : z ∈ Q.roots.filter (fun w ↦ 1 < ‖w‖) := Multiset.mem_filter.mpr ⟨hz, hgt⟩
    have := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩; omega
  rcases (if hAz : (AC.roots.filter (fun z ↦ 1 < ‖z‖)).card = 0
    then ⟨A, ⟨B, hAB⟩, by omega, by omega, hA_u, hfilt_le AC hAz⟩
    else ⟨B, ⟨A, by rw [mul_comm, hAB]⟩, by omega, by omega, hB_u,
      hfilt_le BC (show (BC.roots.filter (fun w ↦ 1 < ‖w‖)).card = 0 by omega)⟩ :
      ∃ F : ℤ[X], F ∣ lehmerPoly ∧ 1 ≤ F.natDegree ∧ F.natDegree ≤ 9 ∧
        IsUnit F.leadingCoeff ∧ ∀ z ∈ (F.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1) with
    ⟨F, hFdvd, hF1, hF9, hFulc, hFroots⟩
  have hFM1 : (F.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective, Int.coe_castRingHom,
      Complex.norm_intCast,
      show |(F.leadingCoeff : ℝ)| = 1 by rcases Int.isUnit_iff.mp hFulc with h | h <;> simp [h],
      one_mul]
    exact Multiset.prod_eq_one fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩; exact max_eq_left (hFroots z hz)
  have hnotX : ¬ X ∣ F := fun hXdvd ↦ by
    have hc0 := Polynomial.X_dvd_iff.mp (hXdvd.trans hFdvd); rw [lehmerPoly_def] at hc0; simp at hc0
  obtain ⟨n, hn_pos, hcyc_dvd⟩ := Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hFM1 hnotX
    (fun h0 ↦ by have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega)
  have hcyc_L := hcyc_dvd.trans hFdvd
  have htot_le : n.totient ≤ 9 := by
    have := Polynomial.natDegree_le_of_dvd hcyc_dvd (fun h ↦ by simp [h] at hF1)
    rw [Polynomial.natDegree_cyclotomic] at this; omega
  have hn_gt1 : 1 < n := by
    have : n ≠ 1 := fun h1 ↦ by
      rw [h1, Polynomial.cyclotomic_one] at hcyc_L
      have hev := Polynomial.dvd_iff_isRoot.mp hcyc_L; rw [lehmerPoly_def] at hev; simp at hev
    omega
  have hev2_dvd : (Polynomial.cyclotomic n ℤ).eval 2 ∣ 1291 := by
    rcases hcyc_L with ⟨q, hq⟩
    exact ⟨q.eval 2, by rw [← (by simp [lehmerPoly_def] : lehmerPoly.eval 2 = 1291), hq,
      Polynomial.eval_mul]⟩
  have hgt1 : 1 < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := by
    simpa using Polynomial.sub_one_lt_natAbs_cyclotomic_eval hn_gt1 (q := 2) (by decide)
  have heq1291 : ((Polynomial.cyclotomic n ℤ).eval 2).natAbs = 1291 :=
    ((by norm_num : Nat.Prime 1291).eq_one_or_self_of_dvd _
      (Int.natAbs_dvd_natAbs.mpr hev2_dvd)).resolve_left (by omega)
  have h1291_dvd_pow : (1291 : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    rcases Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ with ⟨q, hq⟩
    exact (Int.natAbs_dvd_natAbs.mp (by rw [heq1291]; exact dvd_refl 1291)).trans
      ⟨q.eval 2, by simpa using congr_arg (Polynomial.eval (2 : ℤ)) hq⟩
  have hzmod_eq : (2 : ZMod 1291) ^ n = 1 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n - 1) 1291).mpr h1291_dvd_pow
    push_cast at h0; exact sub_eq_zero.mp h0
  exact zmod_1291_pow_two_ne_one hn_pos (by have := nat_le_two_mul_totient_sq n; nlinarith) hzmod_eq

end PaperLib.Polynomial
