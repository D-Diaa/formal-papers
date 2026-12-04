module

public import PaperLib.Analysis.TorusSobolev.Fractional
public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import PaperLib.Analysis.TorusSobolev.SplitBracketConv
public import PaperLib.Analysis.TorusSobolev.SplitSobolevNorm

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.Fourier.Monomial

/-!
# Pointwise Sobolev Algebra and Tame Product on the Unit Torus

Develops the pointwise product algebra `sobolevMul` on `FracSobolev d s` in the supercritical
regime `(Fintype.card d : ℝ) / 2 < s`, the `H^{s₀} × H^0 → H^0` product `sobolevMulL2`,
pointwise identification with `sobolevRep` and `toContinuousMapCLM`, constant Sobolev functions
`constSobolev`, tame product inequalities in both the canonical norm and `splitNorm`, and
preservation of reality and parity symmetries (`IsRealSym`, `IsEvenSym`, `IsOddSym`).

## Main declarations

* `UnitAddTorus.FracSobolev.sobolevMul`, `UnitAddTorus.FracSobolev.sobolevMulCLM`,
  `UnitAddTorus.FracSobolev.toLower_sobolevMul`, `UnitAddTorus.FracSobolev.sobolevMul_comm`,
  `UnitAddTorus.FracSobolev.sobolevMul_assoc`.
* `UnitAddTorus.FracSobolev.sobolevRep_sobolevMul`,
  `UnitAddTorus.FracSobolev.toContinuousMap_sobolevMul`,
  `UnitAddTorus.FracSobolev.val_sobolevMul_ae_eq`.
* `UnitAddTorus.FracSobolev.norm_sobolevMul_le_tame`,
  `UnitAddTorus.FracSobolev.splitNorm_sobolevMul_le`.
* `UnitAddTorus.FracSobolev.sobolevMulL2`, `UnitAddTorus.FracSobolev.sobolevMulL2CLM`,
  `UnitAddTorus.FracSobolev.norm_sobolevMulL2_le`,
  `UnitAddTorus.FracSobolev.splitNorm_sobolevMulL2_le`,
  `UnitAddTorus.FracSobolev.toLower_sobolevMul_eq_sobolevMulL2`,
  `UnitAddTorus.FracSobolev.val_sobolevMulL2_ae_eq`.
* `UnitAddTorus.FracSobolev.constSobolev`, `UnitAddTorus.FracSobolev.sobolevRep_constSobolev`,
  `UnitAddTorus.FracSobolev.sobolevMul_constSobolev_one`,
  `UnitAddTorus.FracSobolev.constSobolev_one_sobolevMul`.
* `UnitAddTorus.FracSobolev.IsRealSym.sobolevMul`,
  `UnitAddTorus.FracSobolev.IsEvenSym.sobolevMul`,
  `UnitAddTorus.FracSobolev.IsOddSym.sobolevMul_even`,
  `UnitAddTorus.FracSobolev.IsEvenSym.sobolevMul_odd`,
  `UnitAddTorus.FracSobolev.IsOddSym.sobolevMul_odd`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped Real

namespace UnitAddTorus

namespace FracSobolev

/-! ### 1. Euclidean Weight Properties and Convolution Helpers -/

section ProductAlgebra

private def euclidWeight {d : Type*} [Fintype d] (k : d → ℤ) : ℝ :=
  Real.sqrt (torusBracketSq k)

private theorem one_le_euclidWeight {d : Type*} [Fintype d] (k : d → ℤ) :
    1 ≤ euclidWeight k := by
  simpa only [euclidWeight, Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_torusBracketSq k)

private theorem euclidWeight_pos {d : Type*} [Fintype d] (k : d → ℤ) :
    0 < euclidWeight k :=
  zero_lt_one.trans_le (one_le_euclidWeight k)

private theorem euclidWeight_rpow_two_mul {d : Type*} [Fintype d] (r : ℝ) (k : d → ℤ) :
    euclidWeight k ^ (2 * r) = torusBracketSq k ^ r := by
  rw [euclidWeight, Real.sqrt_eq_rpow, ← Real.rpow_mul (torusBracketSq_pos k).le]
  congr 1; ring

private theorem euclidWeight_add_le {d : Type*} [Fintype d] (k₁ k₂ : d → ℤ) :
    euclidWeight (k₁ + k₂) ≤ euclidWeight k₁ + euclidWeight k₂ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset d)
    (fun i ↦ (k₁ i : ℝ)) (fun i ↦ (k₂ i : ℝ))
  have hs1 : ∑ i : d, (k₁ i : ℝ) ^ 2 ≤ torusBracketSq k₁ := by
    rw [torusBracketSq_apply]; linarith
  have hs2 : ∑ i : d, (k₂ i : ℝ) ^ 2 ≤ torusBracketSq k₂ := by
    rw [torusBracketSq_apply]; linarith
  have hcross : ∑ i : d, (k₁ i : ℝ) * (k₂ i : ℝ) ≤ euclidWeight k₁ * euclidWeight k₂ :=
    hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hs1) (Real.sqrt_le_sqrt hs2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcross2 : ∑ i : d, 2 * (k₁ i : ℝ) * (k₂ i : ℝ) =
      2 * ∑ i : d, (k₁ i : ℝ) * (k₂ i : ℝ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsq : euclidWeight (k₁ + k₂) ^ 2 ≤ (euclidWeight k₁ + euclidWeight k₂) ^ 2 := by
    rw [euclidWeight, euclidWeight, euclidWeight,
      Real.sq_sqrt (torusBracketSq_pos _).le, add_sq,
      Real.sq_sqrt (torusBracketSq_pos _).le, Real.sq_sqrt (torusBracketSq_pos _).le,
      torusBracketSq_apply, torusBracketSq_apply, torusBracketSq_apply]
    simp only [Pi.add_apply, Int.cast_add, add_sq, Finset.sum_add_distrib]
    rw [hcross2]
    have hcross' : ∑ i : d, (k₁ i : ℝ) * (k₂ i : ℝ) ≤
        Real.sqrt (torusBracketSq k₁) * Real.sqrt (torusBracketSq k₂) := hcross
    rw [torusBracketSq_apply, torusBracketSq_apply] at hcross'
    linarith
  nlinarith [euclidWeight_pos (k₁ + k₂), euclidWeight_pos k₁, euclidWeight_pos k₂]

private theorem summable_euclidWeight_neg {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) :
    Summable fun k : d → ℤ ↦ euclidWeight k ^ (-2 * s₀) :=
  (summable_torusBracketSq_rpow_neg hs₀).congr fun k ↦ by
    rw [← euclidWeight_rpow_two_mul (-s₀) k]; ring_nf

private theorem l1_sq_le_of_weighted_l2_loc {κ : Type*} {w a : κ → ℝ} {s₀ : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (ha0 : ∀ k, 0 ≤ a k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀)) (ha : Summable fun k ↦ w k ^ (2 * s₀) * a k ^ 2) :
    Summable a ∧
      (∑' k, a k) ^ 2 ≤ (∑' k, w k ^ (-2 * s₀)) * ∑' k, w k ^ (2 * s₀) * a k ^ 2 := by
  have hwpos (k : κ) : 0 < w k := zero_lt_one.trans_le (hw1 k)
  have hu2 : Summable fun k ↦ (w k ^ (-s₀)) ^ 2 :=
    hw.congr fun k ↦ by rw [← Real.rpow_two, ← Real.rpow_mul (hwpos k).le]; ring_nf
  have hv2 : Summable fun k ↦ (w k ^ s₀ * a k) ^ 2 := ha.congr fun k ↦ by
    rw [mul_pow, ← Real.rpow_two (w k ^ s₀), ← Real.rpow_mul (hwpos k).le]; ring_nf
  have hbound (S : Finset κ) : ∑ k ∈ S, a k ≤
      Real.sqrt (∑' k, w k ^ (-2 * s₀)) * Real.sqrt (∑' k, w k ^ (2 * s₀) * a k ^ 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun k ↦ w k ^ (-s₀)) fun k ↦ w k ^ s₀ * a k
    simp_rw [fun k ↦ show w k ^ (-s₀) * (w k ^ s₀ * a k) = a k by
      rw [← mul_assoc, ← Real.rpow_add (hwpos k), neg_add_cancel, Real.rpow_zero, one_mul]] at hcs
    exact hcs.trans (mul_le_mul
      (Real.sqrt_le_sqrt ((hu2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr fun k ↦
        by rw [← Real.rpow_two, ← Real.rpow_mul (hwpos k).le]; ring_nf)))
      (Real.sqrt_le_sqrt ((hv2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr fun k ↦
        by rw [mul_pow, ← Real.rpow_two (w k ^ s₀), ← Real.rpow_mul (hwpos k).le]; ring_nf)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨summable_of_sum_le ha0 hbound, ?_⟩
  have hsq := pow_le_pow_left₀ (tsum_nonneg ha0) (Real.tsum_le_of_sum_le ha0 hbound) 2
  rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun k ↦ Real.rpow_nonneg (hwpos k).le _),
    Real.sq_sqrt (tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _)
      (sq_nonneg _))] at hsq

private theorem mFourierCoeff_add_loc {d : Type*} [Fintype d] {s : ℝ}
    (u v : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (u + v).val k = mFourierCoeff u.val k + mFourierCoeff v.val k := by
  rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply]

private theorem mFourierCoeff_smul_loc {d : Type*} [Fintype d] {s : ℝ}
    (c : ℂ) (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (c • u).val k = c * mFourierCoeff u.val k := by
  rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]

private theorem norm_seqConv_le {κ : Type*} [AddCommGroup κ] {a b : κ → ℂ} {k : κ}
    (hs : Summable fun m ↦ ‖a m‖ * ‖b (k - m)‖) :
    ‖seqConv a b k‖ ≤ nnSeqConv (fun m ↦ ‖a m‖) (fun n ↦ ‖b n‖) k := by
  rw [seqConv_apply, nnSeqConv_apply]
  refine (norm_tsum_le_tsum_norm (hs.congr fun m ↦ (norm_mul _ _).symm)).trans_eq ?_
  exact tsum_congr fun m ↦ norm_mul _ _

private theorem summable_norm_mFourierCoeff_mul_sub {d : Type*} [Fintype d] {s₀ r : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (hr : 0 ≤ r) (u : FracSobolev d s₀)
    (v : FracSobolev d r) (k : d → ℤ) :
    Summable fun m : d → ℤ ↦ ‖mFourierCoeff u.val m‖ * ‖mFourierCoeff v.val (k - m)‖ := by
  have ha1 : Summable fun m : d → ℤ ↦ ‖mFourierCoeff u.val m‖ :=
    (l1_sq_le_of_weighted_l2_loc (one_le_euclidWeight (d := d)) (fun _ ↦ norm_nonneg _)
      (summable_euclidWeight_neg hs₀)
      (((memFracSobolev_iff s₀ u.val).1 u.mem).congr fun m ↦ by
        rw [euclidWeight_rpow_two_mul])).1
  have hb2 : Summable fun n : d → ℤ ↦ ‖mFourierCoeff v.val n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_torusBracketSq_rpow hr n))
      ((memFracSobolev_iff r v.val).1 v.mem)
  exact summable_mul_sub_of_l1_l2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha1 hb2 k

private theorem tame_sobolev_conv_aux {d : Type*} [Fintype d] {s₀ s : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (hs₀s : s₀ ≤ s)
    (u v : FracSobolev d s) :
    Summable (fun k : d → ℤ ↦ torusBracketSq k ^ s *
        ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2) ∧
      Summable (fun k : d → ℤ ↦ ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2) ∧
      ∑' k : d → ℤ, torusBracketSq k ^ s *
          ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
        2 * 2 ^ (2 * s) * (∑' k : d → ℤ, torusBracketSq k ^ (-s₀)) *
          (‖toLower hs₀s u‖ ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 * ‖toLower hs₀s v‖ ^ 2) := by
  have hs₀_nonneg : 0 ≤ s₀ := le_trans (by positivity) hs₀.le
  have hs_nonneg : 0 ≤ s := hs₀_nonneg.trans hs₀s
  have hsu : Summable fun k : d → ℤ ↦
      euclidWeight k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 :=
    ((memFracSobolev_iff s u.val).1 u.mem).congr fun k ↦ by rw [euclidWeight_rpow_two_mul]
  have hsv : Summable fun k : d → ℤ ↦
      euclidWeight k ^ (2 * s) * ‖mFourierCoeff v.val k‖ ^ 2 :=
    ((memFracSobolev_iff s v.val).1 v.mem).congr fun k ↦ by rw [euclidWeight_rpow_two_mul]
  have hsum_nn := summable_weight_mul_nnSeqConv_sq (one_le_euclidWeight (d := d))
    (euclidWeight_add_le (d := d)) hs₀_nonneg hs₀s (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (summable_euclidWeight_neg hs₀) hsu hsv
  have hbd_nn := tsum_weight_mul_nnSeqConv_sq_le (one_le_euclidWeight (d := d))
    (euclidWeight_add_le (d := d)) hs₀_nonneg hs₀s (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (summable_euclidWeight_neg hs₀) hsu hsv
  have hpt (k : d → ℤ) : torusBracketSq k ^ s *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
      euclidWeight k ^ (2 * s) *
        nnSeqConv (fun m ↦ ‖mFourierCoeff u.val m‖) (fun n ↦ ‖mFourierCoeff v.val n‖) k ^ 2 := by
    rw [euclidWeight_rpow_two_mul]
    have hnorm := norm_seqConv_le
      (summable_norm_mFourierCoeff_mul_sub hs₀ hs_nonneg (toLower hs₀s u) v k)
    simp only [val_toLower] at hnorm
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (torusBracketSq_rpow_nonneg s k)
  have hsum_seq : Summable fun k : d → ℤ ↦
      torusBracketSq k ^ s * ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s k) (sq_nonneg _))
      hpt hsum_nn
  have hsum_l2 : Summable fun k : d → ℤ ↦
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_torusBracketSq_rpow hs_nonneg k))
      hsum_seq
  have hle_nn : ∑' k : d → ℤ, torusBracketSq k ^ s *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
      ∑' k : d → ℤ, euclidWeight k ^ (2 * s) *
        nnSeqConv (fun m ↦ ‖mFourierCoeff u.val m‖) (fun n ↦ ‖mFourierCoeff v.val n‖) k ^ 2 :=
    hsum_seq.tsum_le_tsum hpt hsum_nn
  have hw_eq : (∑' k : d → ℤ, euclidWeight k ^ (-2 * s₀)) =
      ∑' k : d → ℤ, torusBracketSq k ^ (-s₀) :=
    tsum_congr fun k ↦ by rw [← euclidWeight_rpow_two_mul (-s₀) k]; ring_nf
  have hnorm_u0 : ‖toLower hs₀s u‖ ^ 2 =
      ∑' k : d → ℤ, euclidWeight k ^ (2 * s₀) * ‖mFourierCoeff u.val k‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun k ↦ by rw [val_toLower, euclidWeight_rpow_two_mul]
  have hnorm_v0 : ‖toLower hs₀s v‖ ^ 2 =
      ∑' k : d → ℤ, euclidWeight k ^ (2 * s₀) * ‖mFourierCoeff v.val k‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun k ↦ by rw [val_toLower, euclidWeight_rpow_two_mul]
  have hnorm_u :
      ‖u‖ ^ 2 = ∑' k : d → ℤ, euclidWeight k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun k ↦ by rw [euclidWeight_rpow_two_mul]
  have hnorm_v :
      ‖v‖ ^ 2 = ∑' k : d → ℤ, euclidWeight k ^ (2 * s) * ‖mFourierCoeff v.val k‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun k ↦ by rw [euclidWeight_rpow_two_mul]
  rw [hw_eq, ← hnorm_u0, ← hnorm_v0, ← hnorm_u, ← hnorm_v] at hbd_nn
  exact ⟨hsum_seq, hsum_l2, hle_nn.trans hbd_nn⟩

/-- Summability of the weighted discrete convolution of Fourier coefficients for `sobolevMul`. -/
theorem summable_torusBracketSq_seqConv {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) :
    Summable fun k : d → ℤ ↦ torusBracketSq k ^ s *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
  (tame_sobolev_conv_aux hs le_rfl u v).1

/-- **Pointwise Sobolev product** on `FracSobolev d s` in the supercritical regime
`(Fintype.card d : ℝ) / 2 < s`. -/
def sobolevMul {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u v : FracSobolev d s) : FracSobolev d s :=
  ofCoefficientsOfNonneg (le_trans (by positivity) hs.le)
    (seqConv (mFourierCoeff u.val) (mFourierCoeff v.val))
    (summable_torusBracketSq_seqConv hs u v)

/-- Definitional unfolding of `sobolevMul`. -/
theorem sobolevMul_def {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    sobolevMul hs = fun (u v : FracSobolev d s) ↦ ofCoefficientsOfNonneg
      (le_trans (by positivity) hs.le) (seqConv (mFourierCoeff u.val) (mFourierCoeff v.val))
      (summable_torusBracketSq_seqConv hs u v) := by rfl

/-- Fourier coefficients of `sobolevMul hs u v` are given by discrete convolution `seqConv`. -/
@[simp, grind =]
theorem mFourierCoeff_sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (sobolevMul hs u v).val k =
      seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k := by
  rw [sobolevMul_def]; exact mFourierCoeff_ofCoefficientsOfNonneg _ _ _ k

private theorem seqConv_add_left {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u₁ u₂ v : FracSobolev d s) (k : d → ℤ) :
    seqConv (mFourierCoeff (u₁ + u₂).val) (mFourierCoeff v.val) k =
      seqConv (mFourierCoeff u₁.val) (mFourierCoeff v.val) k +
        seqConv (mFourierCoeff u₂.val) (mFourierCoeff v.val) k := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have h1 : Summable fun m : d → ℤ ↦ mFourierCoeff u₁.val m * mFourierCoeff v.val (k - m) :=
    Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs hs0 u₁ v k).congr
      fun m ↦ (norm_mul _ _).symm)
  have h2 : Summable fun m : d → ℤ ↦ mFourierCoeff u₂.val m * mFourierCoeff v.val (k - m) :=
    Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs hs0 u₂ v k).congr
      fun m ↦ (norm_mul _ _).symm)
  simp_rw [seqConv_apply, mFourierCoeff_add_loc, add_mul]
  exact h1.tsum_add h2

private theorem seqConv_add_right {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v₁ v₂ : FracSobolev d s) (k : d → ℤ) :
    seqConv (mFourierCoeff u.val) (mFourierCoeff (v₁ + v₂).val) k =
      seqConv (mFourierCoeff u.val) (mFourierCoeff v₁.val) k +
        seqConv (mFourierCoeff u.val) (mFourierCoeff v₂.val) k := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have h1 : Summable fun m : d → ℤ ↦ mFourierCoeff u.val m * mFourierCoeff v₁.val (k - m) :=
    Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs hs0 u v₁ k).congr
      fun m ↦ (norm_mul _ _).symm)
  have h2 : Summable fun m : d → ℤ ↦ mFourierCoeff u.val m * mFourierCoeff v₂.val (k - m) :=
    Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs hs0 u v₂ k).congr
      fun m ↦ (norm_mul _ _).symm)
  simp_rw [seqConv_apply, mFourierCoeff_add_loc, mul_add]
  exact h1.tsum_add h2

private theorem seqConv_smul_left {d : Type*} [Fintype d] {s₀ r : ℝ}
    (c : ℂ) (u : FracSobolev d s₀) (v : FracSobolev d r) (k : d → ℤ) :
    seqConv (mFourierCoeff (c • u).val) (mFourierCoeff v.val) k =
      c * seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k := by
  simp_rw [seqConv_apply, mFourierCoeff_smul_loc, mul_assoc, tsum_mul_left]

private theorem seqConv_smul_right {d : Type*} [Fintype d] {s₀ r : ℝ}
    (c : ℂ) (u : FracSobolev d s₀) (v : FracSobolev d r) (k : d → ℤ) :
    seqConv (mFourierCoeff u.val) (mFourierCoeff (c • v).val) k =
      c * seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k := by
  simp_rw [seqConv_apply, mFourierCoeff_smul_loc, mul_left_comm, tsum_mul_left]

/-- **Tame Sobolev product inequality** in the canonical `FracSobolev` norm for
`(Fintype.card d : ℝ) / 2 < s₀` and `s₀ ≤ s`. -/
theorem norm_sobolevMul_le_tame {d : Type*} [Fintype d] {s₀ s : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (hs₀s : s₀ ≤ s) :
    ∃ C > 0, ∀ u v : FracSobolev d s,
      ‖sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v‖ ≤
        C * (‖toLower hs₀s u‖ * ‖v‖ + ‖u‖ * ‖toLower hs₀s v‖) := by
  let K : ℝ := 2 * 2 ^ (2 * s) * (∑' k : d → ℤ, torusBracketSq k ^ (-s₀))
  have hK_ge1 : 1 ≤ ∑' k : d → ℤ, torusBracketSq k ^ (-s₀) := by
    have h0 := (summable_torusBracketSq_rpow_neg hs₀).le_tsum (0 : d → ℤ)
      fun _ _ ↦ torusBracketSq_rpow_nonneg _ _
    simpa only [torusBracketSq_zero, Real.one_rpow] using h0
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK_pos, fun u v ↦ ?_⟩
  have hbd := (tame_sobolev_conv_aux hs₀ hs₀s u v).2.2
  have hsq1 : ‖sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v‖ ^ 2 ≤
      K * (‖toLower hs₀s u‖ * ‖v‖ + ‖u‖ * ‖toLower hs₀s v‖) ^ 2 := by
    rw [norm_sq_eq_tsum]
    have heq : ∑' k : d → ℤ, torusBracketSq k ^ s *
          ‖mFourierCoeff (sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v).val k‖ ^ 2 =
        ∑' k : d → ℤ, torusBracketSq k ^ s *
          ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [mFourierCoeff_sobolevMul]
    rw [heq]
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
    have hxy : 0 ≤ ‖toLower hs₀s u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hyx : 0 ≤ ‖u‖ * ‖toLower hs₀s v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [add_sq, mul_pow, mul_pow]
    nlinarith [mul_nonneg hxy hyx]
  have hsq2 : ‖sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v‖ ^ 2 ≤
      (Real.sqrt K * (‖toLower hs₀s u‖ * ‖v‖ + ‖u‖ * ‖toLower hs₀s v‖)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hK_pos.le]
  nlinarith [norm_nonneg (sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v),
    mul_nonneg (Real.sqrt_nonneg K)
      (add_nonneg (mul_nonneg (norm_nonneg (toLower hs₀s u)) (norm_nonneg v))
        (mul_nonneg (norm_nonneg u) (norm_nonneg (toLower hs₀s v))))]

/-- Bilinear continuous linear map realizing `sobolevMul` on `FracSobolev d s`. -/
def sobolevMulCLM {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    FracSobolev d s →L[ℂ] FracSobolev d s →L[ℂ] FracSobolev d s :=
  let C : ℝ := (norm_sobolevMul_le_tame hs le_rfl).choose
  have hC : ∀ u v : FracSobolev d s, ‖sobolevMul hs u v‖ ≤ (2 * C) * ‖u‖ * ‖v‖ := by
    intro u v
    obtain ⟨_, hbd⟩ := (norm_sobolevMul_le_tame hs le_rfl).choose_spec
    exact (hbd u v).trans_eq (by dsimp only [C]; simp only [toLower_refl]; ring)
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ sobolevMul hs u v
          map_add' := fun v₁ v₂ ↦ eq_of_mFourierCoeff_eq fun k ↦ by
            rw [mFourierCoeff_sobolevMul, mFourierCoeff_add_loc, mFourierCoeff_sobolevMul,
              mFourierCoeff_sobolevMul]
            exact seqConv_add_right hs u v₁ v₂ k
          map_smul' := fun c v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
            simp only [RingHom.id_apply, mFourierCoeff_sobolevMul, mFourierCoeff_smul_loc]
            exact seqConv_smul_right c u v k }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [mFourierCoeff_sobolevMul, mFourierCoeff_add_loc, mFourierCoeff_sobolevMul,
          mFourierCoeff_sobolevMul]
        exact seqConv_add_left hs u₁ u₂ v k
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          mFourierCoeff_sobolevMul, mFourierCoeff_smul_loc]
        exact seqConv_smul_left c u v k }
    (2 * C) hC

/-- Definitional unfolding of `sobolevMulCLM`. -/
theorem sobolevMulCLM_def {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    (fun (u v : FracSobolev d s) ↦ sobolevMulCLM hs u v) = sobolevMul hs := by rfl

/-- Evaluation formula for `sobolevMulCLM`. -/
@[simp, grind =]
theorem sobolevMulCLM_apply {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) :
    sobolevMulCLM hs u v = sobolevMul hs u v := by rfl

/-- Compatibility of `sobolevMul` with canonical regularity inclusions `toLower`. -/
theorem toLower_sobolevMul {d : Type*} [Fintype d] {s₁ s₂ : ℝ}
    (hs₁ : (Fintype.card d : ℝ) / 2 < s₁) (h : s₁ ≤ s₂) (u v : FracSobolev d s₂) :
    toLower h (sobolevMul (lt_of_lt_of_le hs₁ h) u v) =
      sobolevMul hs₁ (toLower h u) (toLower h v) :=
  eq_of_mFourierCoeff_eq fun k ↦ by
    simp only [val_toLower, mFourierCoeff_sobolevMul]

/-- Commutativity of `sobolevMul`. -/
theorem sobolevMul_comm {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u v : FracSobolev d s) : sobolevMul hs u v = sobolevMul hs v u := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_sobolevMul, mFourierCoeff_sobolevMul, seqConv_apply, seqConv_apply,
    ← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [mul_comm]

/-- Pointwise Fourier series of `sobolevMul` equals the pointwise product of `sobolevRep`. -/
theorem sobolevRep_sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) (z : UnitAddTorus d) :
    sobolevRep (sobolevMul hs u v).val z = sobolevRep u.val z * sobolevRep v.val z := by
  have hsu : Summable fun m : d → ℤ ↦ ‖mFourierCoeff u.val m‖ :=
    (l1_sq_le_of_weighted_l2_loc (one_le_euclidWeight (d := d)) (fun _ ↦ norm_nonneg _)
      (summable_euclidWeight_neg hs)
      (((memFracSobolev_iff s u.val).1 u.mem).congr fun m ↦ by
        rw [euclidWeight_rpow_two_mul])).1
  have hsv : Summable fun n : d → ℤ ↦ ‖mFourierCoeff v.val n‖ :=
    (l1_sq_le_of_weighted_l2_loc (one_le_euclidWeight (d := d)) (fun _ ↦ norm_nonneg _)
      (summable_euclidWeight_neg hs)
      (((memFracSobolev_iff s v.val).1 v.mem).congr fun n ↦ by
        rw [euclidWeight_rpow_two_mul])).1
  have hfn_u : Summable fun m : d → ℤ ↦ ‖mFourierCoeff u.val m * mFourier m z‖ :=
    hsu.congr fun m ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hfn_v : Summable fun n : d → ℤ ↦ ‖mFourierCoeff v.val n * mFourier n z‖ :=
    hsv.congr fun n ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hprod : Summable fun p : (d → ℤ) × (d → ℤ) ↦
      (mFourierCoeff u.val p.1 * mFourier p.1 z) * (mFourierCoeff v.val p.2 * mFourier p.2 z) :=
    summable_mul_of_summable_norm hfn_u hfn_v
  let e : (d → ℤ) × (d → ℤ) ≃ (d → ℤ) × (d → ℤ) :=
    { toFun := fun km ↦ (km.2, km.1 - km.2)
      invFun := fun mn ↦ (mn.1 + mn.2, mn.1)
      left_inv := fun ⟨k, m⟩ ↦ by ext <;> simp
      right_inv := fun ⟨m, n⟩ ↦ by ext <;> simp }
  have hsum_e : Summable fun km : (d → ℤ) × (d → ℤ) ↦
      (mFourierCoeff u.val (e km).1 * mFourier (e km).1 z) *
        (mFourierCoeff v.val (e km).2 * mFourier (e km).2 z) :=
    (e.summable_iff).2 hprod
  symm
  rw [sobolevRep_apply, sobolevRep_apply, sobolevRep_apply,
    tsum_mul_tsum_of_summable_norm hfn_u hfn_v, ← e.tsum_eq,
    hsum_e.tsum_prod' fun k ↦ hsum_e.comp_injective (Prod.mk_right_injective k)]
  refine tsum_congr fun k ↦ ?_
  rw [mFourierCoeff_sobolevMul, seqConv_apply, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have hadd : mFourier m z * mFourier (k - m) z = mFourier k z := by
    rw [← mFourier_add, add_sub_cancel]
  dsimp only [e, Equiv.coe_fn_mk]
  calc (mFourierCoeff u.val m * mFourier m z) *
        (mFourierCoeff v.val (k - m) * mFourier (k - m) z)
      = mFourierCoeff u.val m * mFourierCoeff v.val (k - m) *
          (mFourier m z * mFourier (k - m) z) := by ring
    _ = mFourierCoeff u.val m * mFourierCoeff v.val (k - m) * mFourier k z := by rw [hadd]

/-- Multiplication in `FracSobolev d s` commutes with `toContinuousMapCLM`. -/
theorem toContinuousMap_sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) :
    toContinuousMapCLM hs (sobolevMul hs u v) =
      toContinuousMapCLM hs u * toContinuousMapCLM hs v := by
  ext z
  simp only [ContinuousMap.mul_apply, toContinuousMapCLM_apply]
  exact sobolevRep_sobolevMul hs u v z

/-- Almost-everywhere equality `(sobolevMul hs u v).val z = u.val z * v.val z`. -/
theorem val_sobolevMul_ae_eq {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) :
    ∀ᵐ z, (sobolevMul hs u v).val z = u.val z * v.val z := by
  filter_upwards [sobolevRep_ae_eq hs (sobolevMul hs u v).mem,
    sobolevRep_ae_eq hs u.mem, sobolevRep_ae_eq hs v.mem] with z huv hu hv
  rw [huv, hu, hv, sobolevRep_sobolevMul]

/-- Associativity of `sobolevMul`. -/
theorem sobolevMul_assoc {d : Type*} [Fintype d] {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u v w : FracSobolev d s) :
    sobolevMul hs (sobolevMul hs u v) w = sobolevMul hs u (sobolevMul hs v w) := by
  apply toContinuousMapCLM_injective hs
  ext z
  simp only [toContinuousMapCLM_apply, sobolevRep_sobolevMul, mul_assoc]

/-- **Tame Sobolev product inequality** in `splitNorm` on product tori
`FracSobolev (ι₁ ⊕ ι₂) s` when `(Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀` and
`s₀ ≤ s`. -/
theorem splitNorm_sobolevMul_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hs₀s : s₀ ≤ s) :
    ∃ C > 0, ∀ u v : FracSobolev (ι₁ ⊕ ι₂) s,
      splitNorm s (sobolevMul (lt_of_lt_of_le (by rw [Fintype.card_sum, Nat.cast_add]; exact hs₀)
          hs₀s) u v) ≤
        C * (splitNorm s₀ (toLower hs₀s u) * splitNorm s v +
          splitNorm s u * splitNorm s₀ (toLower hs₀s v)) := by
  have hs₀_dim : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s₀ := by
    rw [Fintype.card_sum, Nat.cast_add]; exact hs₀
  have hs_dim : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s := lt_of_lt_of_le hs₀_dim hs₀s
  have hs₀_nonneg : 0 ≤ s₀ := le_trans (by positivity) hs₀_dim.le
  have hs_nonneg : 0 ≤ s := hs₀_nonneg.trans hs₀s
  let K : ℝ := 2 * 2 ^ (2 * s) * (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀))
  have hw_sum : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (-2 * s₀) :=
    summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have hK_ge1 : 1 ≤ ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀) := by
    have h0 := hw_sum.le_tsum (0 : ι₁ ⊕ ι₂ → ℤ) fun _ _ ↦ torusSplitBracket_rpow_nonneg _ _
    simpa only [torusSplitBracket_zero, Real.one_rpow] using h0
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK_pos, fun u v ↦ ?_⟩
  have hsu : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 :=
    summable_torusSplitBracket_mul_norm_sq u
  have hsv : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff v.val k‖ ^ 2 :=
    summable_torusSplitBracket_mul_norm_sq v
  have hbd_nn := tsum_weight_mul_nnSeqConv_sq_le (one_le_torusSplitBracket (ι₁ := ι₁) (ι₂ := ι₂))
    (torusSplitBracket_add_le (ι₁ := ι₁) (ι₂ := ι₂)) hs₀_nonneg hs₀s (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) hw_sum hsu hsv
  have hsum_nn := summable_weight_mul_nnSeqConv_sq
    (one_le_torusSplitBracket (ι₁ := ι₁) (ι₂ := ι₂))
    (torusSplitBracket_add_le (ι₁ := ι₁) (ι₂ := ι₂)) hs₀_nonneg hs₀s (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) hw_sum hsu hsv
  have hsum_prod := summable_torusSplitBracket_mul_norm_sq (sobolevMul hs_dim u v)
  have hpt (k : ι₁ ⊕ ι₂ → ℤ) :
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff (sobolevMul hs_dim u v).val k‖ ^ 2 ≤
        torusSplitBracket k ^ (2 * s) *
          nnSeqConv (fun m ↦ ‖mFourierCoeff u.val m‖) (fun n ↦ ‖mFourierCoeff v.val n‖) k ^ 2 := by
    rw [mFourierCoeff_sobolevMul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_seqConv_le (summable_norm_mFourierCoeff_mul_sub hs_dim hs_nonneg u v k)) 2)
      (torusSplitBracket_rpow_nonneg _ k)
  have hts_le : ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) *
        ‖mFourierCoeff (sobolevMul hs_dim u v).val k‖ ^ 2 ≤
      K * (splitNorm s₀ (toLower hs₀s u) * splitNorm s v +
        splitNorm s u * splitNorm s₀ (toLower hs₀s v)) ^ 2 := by
    refine (hsum_prod.tsum_le_tsum hpt hsum_nn).trans (hbd_nn.trans ?_)
    have hs0u : ∑' k, torusSplitBracket k ^ (2 * s₀) * ‖mFourierCoeff u.val k‖ ^ 2 =
        splitNorm s₀ (toLower hs₀s u) ^ 2 := by
      rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
        mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
      exact tsum_congr fun k ↦ by rw [val_toLower]
    have hs0v : ∑' k, torusSplitBracket k ^ (2 * s₀) * ‖mFourierCoeff v.val k‖ ^ 2 =
        splitNorm s₀ (toLower hs₀s v) ^ 2 := by
      rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
        mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
      exact tsum_congr fun k ↦ by rw [val_toLower]
    have hsu_eq : ∑' k, torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 =
        splitNorm s u ^ 2 := by
      rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
        mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
    have hsv_eq : ∑' k, torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff v.val k‖ ^ 2 =
        splitNorm s v ^ 2 := by
      rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
        mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
    rw [hs0u, hs0v, hsu_eq, hsv_eq]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    have hxy : 0 ≤ splitNorm s₀ (toLower hs₀s u) * splitNorm s v :=
      mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _)
    have hyx : 0 ≤ splitNorm s u * splitNorm s₀ (toLower hs₀s v) :=
      mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _)
    rw [add_sq, mul_pow, mul_pow]
    nlinarith [mul_nonneg hxy hyx]
  rw [splitNorm_apply]
  refine (Real.sqrt_le_sqrt hts_le).trans_eq ?_
  rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq (add_nonneg
    (mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _))
    (mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _)))]

end ProductAlgebra

/-! ### 2. `L²`-Level Product `H^{s₀} × H^0 → H^0` -/

section L2Product

private theorem sobolevMulL2_conv_aux {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (u : FracSobolev d s₀) (v : FracSobolev d 0) :
    Summable (fun k : d → ℤ ↦ torusBracketSq k ^ (0 : ℝ) *
        ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2) ∧
      Summable (fun k : d → ℤ ↦ ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2) ∧
      ∑' k : d → ℤ, torusBracketSq k ^ (0 : ℝ) *
          ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
        (∑' k : d → ℤ, torusBracketSq k ^ (-s₀)) * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu_sum : Summable fun m : d → ℤ ↦ euclidWeight m ^ (2 * s₀) * ‖mFourierCoeff u.val m‖ ^ 2 :=
    ((memFracSobolev_iff s₀ u.val).1 u.mem).congr fun m ↦ by rw [euclidWeight_rpow_two_mul]
  obtain ⟨ha_l1, ha_l1_sq⟩ := l1_sq_le_of_weighted_l2_loc (one_le_euclidWeight (d := d))
    (fun _ ↦ norm_nonneg _) (summable_euclidWeight_neg hs₀) hu_sum
  have hb_l2 : Summable fun n : d → ℤ ↦ ‖mFourierCoeff v.val n‖ ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using (memFracSobolev_iff 0 v.val).1 v.mem
  have hsum_nn := summable_nnSeqConv_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha_l1 hb_l2
  have hbd_nn := tsum_nnSeqConv_sq_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha_l1 hb_l2
  have hpt (k : d → ℤ) : torusBracketSq k ^ (0 : ℝ) *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
      nnSeqConv (fun m ↦ ‖mFourierCoeff u.val m‖) (fun n ↦ ‖mFourierCoeff v.val n‖) k ^ 2 := by
    rw [Real.rpow_zero, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_seqConv_le (summable_norm_mFourierCoeff_mul_sub hs₀ le_rfl u v k)) 2
  have hsum_seq : Summable fun k : d → ℤ ↦
      torusBracketSq k ^ (0 : ℝ) * ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ k) (sq_nonneg _))
      hpt hsum_nn
  have hsum_l2 : Summable fun k : d → ℤ ↦
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using hsum_seq
  have hw_eq : ∑' k : d → ℤ, euclidWeight k ^ (-2 * s₀) =
      ∑' k : d → ℤ, torusBracketSq k ^ (-s₀) :=
    tsum_congr fun k ↦ by rw [← euclidWeight_rpow_two_mul (-s₀) k]; ring_nf
  have hu_eq : ∑' k : d → ℤ, euclidWeight k ^ (2 * s₀) * ‖mFourierCoeff u.val k‖ ^ 2 =
      ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun k ↦ by rw [euclidWeight_rpow_two_mul]
  have hv_eq : ∑' n : d → ℤ, ‖mFourierCoeff v.val n‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_tsum]; exact tsum_congr fun n ↦ by rw [Real.rpow_zero, one_mul]
  rw [hw_eq, hu_eq] at ha_l1_sq
  rw [hv_eq] at hbd_nn
  have hts : ∑' k : d → ℤ, torusBracketSq k ^ (0 : ℝ) *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 ≤
      (∑' k : d → ℤ, torusBracketSq k ^ (-s₀)) * ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
    (hsum_seq.tsum_le_tsum hpt hsum_nn).trans
      (hbd_nn.trans (mul_le_mul_of_nonneg_right ha_l1_sq (sq_nonneg _)))
  exact ⟨hsum_seq, hsum_l2, hts⟩

/-- Summability of Fourier coefficients for the `L²`-level product `sobolevMulL2`. -/
theorem summable_torusBracketSq_seqConvL2 {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (u : FracSobolev d s₀) (v : FracSobolev d 0) :
    Summable fun k : d → ℤ ↦ torusBracketSq k ^ (0 : ℝ) *
      ‖seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k‖ ^ 2 :=
  (sobolevMulL2_conv_aux hs₀ u v).1

/-- **`L²`-level Sobolev product** `H^{s₀} × H^0 → H^0` for `(Fintype.card d : ℝ) / 2 < s₀`. -/
def sobolevMulL2 {d : Type*} [Fintype d] {s₀ : ℝ} (hs₀ : (Fintype.card d : ℝ) / 2 < s₀)
    (u : FracSobolev d s₀) (v : FracSobolev d 0) : FracSobolev d 0 :=
  ofCoefficientsOfNonneg le_rfl (seqConv (mFourierCoeff u.val) (mFourierCoeff v.val))
    (summable_torusBracketSq_seqConvL2 hs₀ u v)

/-- Definitional unfolding of `sobolevMulL2`. -/
theorem sobolevMulL2_def {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) :
    sobolevMulL2 hs₀ = fun (u : FracSobolev d s₀) (v : FracSobolev d 0) ↦
      ofCoefficientsOfNonneg le_rfl (seqConv (mFourierCoeff u.val) (mFourierCoeff v.val))
      (summable_torusBracketSq_seqConvL2 hs₀ u v) := by rfl

/-- Fourier coefficients of `sobolevMulL2 hs₀ u v` equal `seqConv`. -/
@[simp, grind =]
theorem mFourierCoeff_sobolevMulL2 {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (u : FracSobolev d s₀) (v : FracSobolev d 0)
    (k : d → ℤ) :
    mFourierCoeff (sobolevMulL2 hs₀ u v).val k =
      seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k := by
  rw [sobolevMulL2_def]; exact mFourierCoeff_ofCoefficientsOfNonneg _ _ _ k

/-- Canonical norm bound for `sobolevMulL2`. -/
theorem norm_sobolevMulL2_le {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) :
    ∃ C > 0, ∀ (u : FracSobolev d s₀) (v : FracSobolev d 0),
      ‖sobolevMulL2 hs₀ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let K : ℝ := ∑' k : d → ℤ, torusBracketSq k ^ (-s₀)
  have hK_ge1 : 1 ≤ K := by
    have h0 := (summable_torusBracketSq_rpow_neg hs₀).le_tsum (0 : d → ℤ)
      fun _ _ ↦ torusBracketSq_rpow_nonneg _ _
    simpa only [torusBracketSq_zero, Real.one_rpow] using h0
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK_pos, fun u v ↦ ?_⟩
  have hbd := (sobolevMulL2_conv_aux hs₀ u v).2.2
  have hsq : ‖sobolevMulL2 hs₀ u v‖ ^ 2 ≤ (Real.sqrt K * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, mul_pow, Real.sq_sqrt hK_pos.le]
    refine (tsum_congr fun k ↦ by rw [mFourierCoeff_sobolevMulL2]).le.trans hbd
  nlinarith [norm_nonneg (sobolevMulL2 hs₀ u v),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg u)) (norm_nonneg v)]

/-- Bilinear continuous linear map realizing `sobolevMulL2`. -/
def sobolevMulL2CLM {d : Type*} [Fintype d] {s₀ : ℝ} (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) :
    FracSobolev d s₀ →L[ℂ] FracSobolev d 0 →L[ℂ] FracSobolev d 0 :=
  let C : ℝ := (norm_sobolevMulL2_le hs₀).choose
  have hC : ∀ (u : FracSobolev d s₀) (v : FracSobolev d 0),
      ‖sobolevMulL2 hs₀ u v‖ ≤ C * ‖u‖ * ‖v‖ :=
    (norm_sobolevMulL2_le hs₀).choose_spec.2
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ sobolevMulL2 hs₀ u v
          map_add' := fun v₁ v₂ ↦ eq_of_mFourierCoeff_eq fun k ↦ by
            have h1 : Summable fun m : d → ℤ ↦
                mFourierCoeff u.val m * mFourierCoeff v₁.val (k - m) :=
              Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs₀ le_rfl u v₁ k).congr
                fun m ↦ (norm_mul _ _).symm)
            have h2 : Summable fun m : d → ℤ ↦
                mFourierCoeff u.val m * mFourierCoeff v₂.val (k - m) :=
              Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs₀ le_rfl u v₂ k).congr
                fun m ↦ (norm_mul _ _).symm)
            rw [mFourierCoeff_sobolevMulL2, mFourierCoeff_add_loc, mFourierCoeff_sobolevMulL2,
              mFourierCoeff_sobolevMulL2]
            simp_rw [seqConv_apply, mFourierCoeff_add_loc, mul_add]
            exact h1.tsum_add h2
          map_smul' := fun c v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
            simp only [RingHom.id_apply, mFourierCoeff_sobolevMulL2, mFourierCoeff_smul_loc]
            exact seqConv_smul_right c u v k }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        have h1 : Summable fun m : d → ℤ ↦
            mFourierCoeff u₁.val m * mFourierCoeff v.val (k - m) :=
          Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs₀ le_rfl u₁ v k).congr
            fun m ↦ (norm_mul _ _).symm)
        have h2 : Summable fun m : d → ℤ ↦
            mFourierCoeff u₂.val m * mFourierCoeff v.val (k - m) :=
          Summable.of_norm ((summable_norm_mFourierCoeff_mul_sub hs₀ le_rfl u₂ v k).congr
            fun m ↦ (norm_mul _ _).symm)
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [mFourierCoeff_sobolevMulL2, mFourierCoeff_add_loc, mFourierCoeff_sobolevMulL2,
          mFourierCoeff_sobolevMulL2]
        simp_rw [seqConv_apply, mFourierCoeff_add_loc, add_mul]
        exact h1.tsum_add h2
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          mFourierCoeff_sobolevMulL2, mFourierCoeff_smul_loc]
        exact seqConv_smul_left c u v k }
    C hC

/-- Definitional unfolding of `sobolevMulL2CLM`. -/
theorem sobolevMulL2CLM_def {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) :
    (fun (u : FracSobolev d s₀) (v : FracSobolev d 0) ↦ sobolevMulL2CLM hs₀ u v) =
      sobolevMulL2 hs₀ := by rfl

/-- Evaluation formula for `sobolevMulL2CLM`. -/
@[simp, grind =]
theorem sobolevMulL2CLM_apply {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (u : FracSobolev d s₀) (v : FracSobolev d 0) :
    sobolevMulL2CLM hs₀ u v = sobolevMulL2 hs₀ u v := by rfl

/-- `splitNorm` bound for `sobolevMulL2` on `FracSobolev (ι₁ ⊕ ι₂)`. -/
theorem splitNorm_sobolevMulL2_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {s₀ : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) :
    ∃ C > 0, ∀ (u : FracSobolev (ι₁ ⊕ ι₂) s₀) (v : FracSobolev (ι₁ ⊕ ι₂) 0),
      splitNorm 0 (sobolevMulL2 (by rw [Fintype.card_sum, Nat.cast_add]; exact hs₀) u v) ≤
        C * splitNorm s₀ u * splitNorm 0 v := by
  have hs₀_dim : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s₀ := by
    rw [Fintype.card_sum, Nat.cast_add]; exact hs₀
  let K : ℝ := ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀)
  have hw_sum : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (-2 * s₀) :=
    summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have hK_ge1 : 1 ≤ K := by
    have h0 := hw_sum.le_tsum (0 : ι₁ ⊕ ι₂ → ℤ) fun _ _ ↦ torusSplitBracket_rpow_nonneg _ _
    simpa only [torusSplitBracket_zero, Real.one_rpow] using h0
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK_pos, fun u v ↦ ?_⟩
  have hsu := summable_torusSplitBracket_mul_norm_sq u
  obtain ⟨ha_l1, ha_l1_sq⟩ := l1_sq_le_of_weighted_l2_loc
    (one_le_torusSplitBracket (ι₁ := ι₁) (ι₂ := ι₂)) (fun _ ↦ norm_nonneg _) hw_sum hsu
  have hb_l2 : Summable fun n : ι₁ ⊕ ι₂ → ℤ ↦ ‖mFourierCoeff v.val n‖ ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using (memFracSobolev_iff 0 v.val).1 v.mem
  have hsum_nn := summable_nnSeqConv_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha_l1 hb_l2
  have hbd_nn := tsum_nnSeqConv_sq_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha_l1 hb_l2
  have hsum_prod := summable_torusSplitBracket_mul_norm_sq (sobolevMulL2 hs₀_dim u v)
  have hpt (k : ι₁ ⊕ ι₂ → ℤ) :
      torusSplitBracket k ^ (2 * (0 : ℝ)) *
          ‖mFourierCoeff (sobolevMulL2 hs₀_dim u v).val k‖ ^ 2 ≤
        nnSeqConv (fun m ↦ ‖mFourierCoeff u.val m‖) (fun n ↦ ‖mFourierCoeff v.val n‖) k ^ 2 := by
    rw [mul_zero, Real.rpow_zero, one_mul, mFourierCoeff_sobolevMulL2]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_seqConv_le (summable_norm_mFourierCoeff_mul_sub hs₀_dim le_rfl u v k)) 2
  have hsu_eq : ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s₀) * ‖mFourierCoeff u.val k‖ ^ 2 =
      splitNorm s₀ u ^ 2 := by
    rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
      mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
  have hsv_eq : ∑' n : ι₁ ⊕ ι₂ → ℤ, ‖mFourierCoeff v.val n‖ ^ 2 = splitNorm 0 v ^ 2 := by
    rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
      mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
    exact tsum_congr fun n ↦ by rw [mul_zero, Real.rpow_zero, one_mul]
  rw [hsu_eq] at ha_l1_sq
  rw [hsv_eq] at hbd_nn
  have hts_le : ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * (0 : ℝ)) *
        ‖mFourierCoeff (sobolevMulL2 hs₀_dim u v).val k‖ ^ 2 ≤
      (Real.sqrt K * splitNorm s₀ u * splitNorm 0 v) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le]
    exact (hsum_prod.tsum_le_tsum hpt hsum_nn).trans
      (hbd_nn.trans (mul_le_mul_of_nonneg_right ha_l1_sq (sq_nonneg _)))
  rw [splitNorm_apply]
  exact (Real.sqrt_le_sqrt hts_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg K) (splitNorm_nonneg _ _))
      (splitNorm_nonneg _ _)))

/-- Compatibility of `sobolevMul` with `sobolevMulL2` under `toLower`. -/
theorem toLower_sobolevMul_eq_sobolevMulL2 {d : Type*} [Fintype d] {s₀ s : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (hs₀s : s₀ ≤ s) (u v : FracSobolev d s) :
    toLower (le_trans (by positivity) (hs₀.le.trans hs₀s))
        (sobolevMul (lt_of_lt_of_le hs₀ hs₀s) u v) =
      sobolevMulL2 hs₀ (toLower hs₀s u)
        (toLower (le_trans (by positivity) (hs₀.le.trans hs₀s)) v) :=
  eq_of_mFourierCoeff_eq fun k ↦ by
    simp only [val_toLower, mFourierCoeff_sobolevMul, mFourierCoeff_sobolevMulL2]

/-- Almost-everywhere pointwise product formula for `sobolevMulL2`. -/
theorem val_sobolevMulL2_ae_eq {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) (u : FracSobolev d s₀) (v : FracSobolev d 0) :
    ∀ᵐ z, (sobolevMulL2 hs₀ u v).val z = u.val z * v.val z := by
  let g : C(UnitAddTorus d, ℂ) := toContinuousMapCLM hs₀ u
  have hmem :
      MemLp (fun z : UnitAddTorus d ↦ g z * v.val z) 2 (volume : Measure (UnitAddTorus d)) :=
    ((Lp.memLp v.val).const_mul (‖g‖ : ℂ)).mono
      (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v.val))
      (Eventually.of_forall fun z ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg g)]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) (norm_nonneg _))
  let w : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := hmem.toLp _
  have hw_ae : (w : UnitAddTorus d → ℂ) =ᵐ[volume] fun z ↦ g z * v.val z := hmem.coeFn_toLp
  have hsum_u : Summable fun m : d → ℤ ↦ ‖mFourierCoeff u.val m‖ :=
    (l1_sq_le_of_weighted_l2_loc (one_le_euclidWeight (d := d)) (fun _ ↦ norm_nonneg _)
      (summable_euclidWeight_neg hs₀)
      (((memFracSobolev_iff s₀ u.val).1 u.mem).congr fun m ↦ by
        rw [euclidWeight_rpow_two_mul])).1
  have hv_int : Integrable (fun z : UnitAddTorus d ↦ ‖v.val z‖) volume :=
    ((Lp.memLp v.val).integrable one_le_two).norm
  have hcoeff (k : d → ℤ) :
      mFourierCoeff w k = seqConv (mFourierCoeff u.val) (mFourierCoeff v.val) k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hint1 : (∫ z : UnitAddTorus d, mFourier (-k) z • w z) =
        ∫ z : UnitAddTorus d, mFourier (-k) z • (g z * v.val z) :=
      integral_congr_ae (hw_ae.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [hint1]
    let F : (d → ℤ) → UnitAddTorus d → ℂ := fun m z ↦
      mFourierCoeff u.val m * (mFourier (-(k - m)) z * v.val z)
    have hF_meas (m : d → ℤ) : AEStronglyMeasurable (F m) volume :=
      (continuous_const.aestronglyMeasurable).mul
        ((mFourier (-(k - m))).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable v.val))
    have hF_int (m : d → ℤ) : Integrable (F m) volume :=
      (hv_int.const_mul ‖mFourierCoeff u.val m‖).mono' (hF_meas m) (Eventually.of_forall fun z ↦ by
        simp only [F, norm_mul, norm_mFourier_apply, one_mul, le_rfl])
    have hF_bound : Summable fun m : d → ℤ ↦ ∫ z : UnitAddTorus d, ‖F m z‖ := by
      have heq (m : d → ℤ) : (∫ z : UnitAddTorus d, ‖F m z‖) =
          ‖mFourierCoeff u.val m‖ * ∫ z : UnitAddTorus d, ‖v.val z‖ := by
        simp only [F, norm_mul, norm_mFourier_apply, one_mul, integral_const_mul]
      simp_rw [heq]
      exact hsum_u.mul_right _
    have hF_sum : ∀ z : UnitAddTorus d,
        mFourier (-k) z • (g z * v.val z) = ∑' m : d → ℤ, F m z := fun z ↦ by
      have hg_sum : g z = ∑' m : d → ℤ, mFourierCoeff u.val m * mFourier m z := by
        dsimp only [g]; rw [toContinuousMapCLM_apply, sobolevRep_apply]
      have hts_u : Summable fun m : d → ℤ ↦ mFourierCoeff u.val m * mFourier m z :=
        Summable.of_norm (hsum_u.congr fun m ↦ by rw [norm_mul, norm_mFourier_apply, mul_one])
      rw [hg_sum, smul_eq_mul, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hmf : mFourier (-k) z * mFourier m z = mFourier (-(k - m)) z := by
        rw [← mFourier_add]; congr 1; abel_nf
      simp only [F]
      calc mFourier (-k) z * (mFourierCoeff u.val m * mFourier m z * v.val z)
          = mFourierCoeff u.val m * ((mFourier (-k) z * mFourier m z) * v.val z) := by ring
        _ = mFourierCoeff u.val m * (mFourier (-(k - m)) z * v.val z) := by rw [hmf]
    simp_rw [hF_sum]
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_bound, seqConv_apply]
    refine tsum_congr fun m ↦ ?_
    simp only [F, integral_const_mul]
    congr 1
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [smul_eq_mul]
  have hval_eq : (sobolevMulL2 hs₀ u v).val = w :=
    UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
      rw [mFourierCoeff_sobolevMulL2, hcoeff]
  filter_upwards [hw_ae, sobolevRep_ae_eq hs₀ u.mem] with z hz hu
  rw [hval_eq, hz, hu]
  simp only [g, toContinuousMapCLM_apply]

end L2Product

/-! ### 3. Constant Functions and Symmetry Preservation -/

section ConstAndSym

/-- Constant function `z ↦ c` viewed in `FracSobolev d s`. -/
def constSobolev {d : Type*} [Fintype d] (s : ℝ) (c : ℂ) : FracSobolev d s :=
  singleMode s 0 c

/-- Definitional unfolding of `constSobolev`. -/
theorem constSobolev_def {d : Type*} [Fintype d] (s : ℝ) (c : ℂ) :
    (constSobolev (d := d) s c) = singleMode s 0 c := by rfl

/-- Fourier coefficients of `constSobolev s c`. -/
@[simp, grind =]
theorem mFourierCoeff_constSobolev {d : Type*} [Fintype d] (s : ℝ) (c : ℂ) (k : d → ℤ) :
    mFourierCoeff (constSobolev s c).val k = if k = 0 then c else 0 :=
  mFourierCoeff_singleMode s 0 k c

/-- `sobolevRep` of `constSobolev s c` is identically `c`. -/
theorem sobolevRep_constSobolev {d : Type*} [Fintype d] (s : ℝ) (c : ℂ) (z : UnitAddTorus d) :
    sobolevRep (constSobolev s c).val z = c := by
  rw [sobolevRep_apply]
  have heq : (fun n : d → ℤ ↦ mFourierCoeff (constSobolev s c).val n * mFourier n z) =
      fun n ↦ if n = 0 then c else 0 := funext fun n ↦ by
    rw [mFourierCoeff_constSobolev]
    by_cases hn : n = 0 <;> simp [hn, mFourier_zero]
  rw [heq, tsum_ite_eq]

/-- `toLower` preserves `constSobolev`. -/
theorem toLower_constSobolev {d : Type*} [Fintype d] {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (c : ℂ) :
    toLower h (constSobolev (d := d) s₂ c) = constSobolev s₁ c :=
  eq_of_mFourierCoeff_eq fun k ↦ by
    simp only [val_toLower, mFourierCoeff_constSobolev]

/-- Exact split norm of `constSobolev s c` equals `‖c‖`. -/
theorem splitNorm_constSobolev {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (s : ℝ) (c : ℂ) :
    splitNorm s (constSobolev (d := ι₁ ⊕ ι₂) s c) = ‖c‖ := by
  rw [splitNorm_apply]
  have heq : (fun k : ι₁ ⊕ ι₂ → ℤ ↦
        torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff (constSobolev s c).val k‖ ^ 2) =
      fun k ↦ if k = 0 then ‖c‖ ^ 2 else 0 := funext fun k ↦ by
    rw [mFourierCoeff_constSobolev]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rw [heq, tsum_ite_eq, Real.sqrt_sq (norm_nonneg c)]

/-- `constSobolev s 1` is a right multiplicative identity for `sobolevMul`. -/
theorem sobolevMul_constSobolev_one {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    sobolevMul hs u (constSobolev s 1) = u := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_sobolevMul, seqConv_apply]
  have heq : (fun m : d → ℤ ↦
        mFourierCoeff u.val m * mFourierCoeff (constSobolev s 1).val (k - m)) =
      fun m ↦ if m = k then mFourierCoeff u.val k else 0 := funext fun m ↦ by
    rw [mFourierCoeff_constSobolev]
    by_cases h : k - m = 0
    · have hmk : m = k := (sub_eq_zero.1 h).symm
      subst hmk; simp
    · have hmk : m ≠ k := fun hm ↦ h (by rw [hm, sub_self])
      simp [h, hmk]
  rw [heq, tsum_ite_eq]

/-- `constSobolev s 1` is a left multiplicative identity for `sobolevMul`. -/
theorem constSobolev_one_sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    sobolevMul hs (constSobolev s 1) u = u := by
  rw [sobolevMul_comm, sobolevMul_constSobolev_one]

/-- Reality symmetry is preserved under `constSobolev` for real constants. -/
theorem IsRealSym.constSobolev {d : Type*} [Fintype d] (s : ℝ) (r : ℝ) :
    IsRealSym (constSobolev (d := d) s (r : ℂ)) :=
  (isRealSym_iff _).2 fun k ↦ by
    simp only [mFourierCoeff_constSobolev, neg_eq_zero]
    split_ifs <;> simp

/-- Even parity holds for every `constSobolev s c`. -/
theorem IsEvenSym.constSobolev {d : Type*} [Fintype d] (s : ℝ) (c : ℂ) :
    IsEvenSym (constSobolev (d := d) s c) :=
  (isEvenSym_iff _).2 fun k ↦ by
    simp only [mFourierCoeff_constSobolev, neg_eq_zero]

/-- Reality symmetry is preserved by `sobolevMul`. -/
theorem IsRealSym.sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) {u v : FracSobolev d s}
    (hu : IsRealSym u) (hv : IsRealSym v) : IsRealSym (FracSobolev.sobolevMul hs u v) :=
  (isRealSym_iff_sobolevRep hs _).2 fun z ↦ by
    rw [sobolevRep_sobolevMul, star_mul, mul_comm,
      (isRealSym_iff_sobolevRep hs u).1 hu z, (isRealSym_iff_sobolevRep hs v).1 hv z]

/-- Reality symmetry is preserved by `sobolevMulL2`. -/
theorem IsRealSym.sobolevMulL2 {d : Type*} [Fintype d] {s₀ : ℝ}
    (hs₀ : (Fintype.card d : ℝ) / 2 < s₀) {u : FracSobolev d s₀} {v : FracSobolev d 0}
    (hu : IsRealSym u) (hv : IsRealSym v) : IsRealSym (sobolevMulL2 hs₀ u v) :=
  (isRealSym_iff _).2 fun k ↦ by
    rw [mFourierCoeff_sobolevMulL2, mFourierCoeff_sobolevMulL2, seqConv_apply, seqConv_apply,
      ← (Equiv.neg (d → ℤ)).tsum_eq,
      show star (∑' m : d → ℤ, mFourierCoeff u.val m * mFourierCoeff v.val (k - m)) =
        Complex.conjCLE (∑' m : d → ℤ, mFourierCoeff u.val m * mFourierCoeff v.val (k - m))
        from rfl,
      Complex.conjCLE.map_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.star_def,
      ← (isRealSym_iff u).1 hu m, ← (isRealSym_iff v).1 hv (k - m)]
    congr 2; abel

/-- Even times even is even under `sobolevMul`. -/
theorem IsEvenSym.sobolevMul {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) {u v : FracSobolev d s}
    (hu : IsEvenSym u) (hv : IsEvenSym v) : IsEvenSym (FracSobolev.sobolevMul hs u v) :=
  (isEvenSym_iff_sobolevRep hs _).2 fun z ↦ by
    rw [sobolevRep_sobolevMul, sobolevRep_sobolevMul, (isEvenSym_iff_sobolevRep hs u).1 hu z,
      (isEvenSym_iff_sobolevRep hs v).1 hv z]

/-- Odd times even is odd under `sobolevMul`. -/
theorem IsOddSym.sobolevMul_even {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) {u v : FracSobolev d s}
    (hu : IsOddSym u) (hv : IsEvenSym v) : IsOddSym (FracSobolev.sobolevMul hs u v) :=
  (isOddSym_iff_sobolevRep hs _).2 fun z ↦ by
    rw [sobolevRep_sobolevMul, sobolevRep_sobolevMul, (isOddSym_iff_sobolevRep hs u).1 hu z,
      (isEvenSym_iff_sobolevRep hs v).1 hv z, neg_mul]

/-- Even times odd is odd under `sobolevMul`. -/
theorem IsEvenSym.sobolevMul_odd {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) {u v : FracSobolev d s}
    (hu : IsEvenSym u) (hv : IsOddSym v) : IsOddSym (FracSobolev.sobolevMul hs u v) :=
  (isOddSym_iff_sobolevRep hs _).2 fun z ↦ by
    rw [sobolevRep_sobolevMul, sobolevRep_sobolevMul, (isEvenSym_iff_sobolevRep hs u).1 hu z,
      (isOddSym_iff_sobolevRep hs v).1 hv z, mul_neg]

/-- Odd times odd is even under `sobolevMul`. -/
theorem IsOddSym.sobolevMul_odd {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) {u v : FracSobolev d s}
    (hu : IsOddSym u) (hv : IsOddSym v) : IsEvenSym (FracSobolev.sobolevMul hs u v) :=
  (isEvenSym_iff_sobolevRep hs _).2 fun z ↦ by
    rw [sobolevRep_sobolevMul, sobolevRep_sobolevMul, (isOddSym_iff_sobolevRep hs u).1 hu z,
      (isOddSym_iff_sobolevRep hs v).1 hv z, neg_mul_neg]

end ConstAndSym

end FracSobolev

end UnitAddTorus
