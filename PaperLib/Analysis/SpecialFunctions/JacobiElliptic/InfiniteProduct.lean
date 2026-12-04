module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaProducts

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi and Greenhill Infinite Product Formulas for Complex Jacobi Elliptic Functions

For a real elliptic modulus `0 < k < 1`, complementary modulus `k' = complementaryModulus k`,
and elliptic nome `q = ellipticNome k = exp(-π K' / K)`, this module establishes two classical
infinite product expansions on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`:

1. `JacobiElliptic.hasProd_complexJacobiDn_add_I_mul_sn` and
   `JacobiElliptic.complexJacobiDn_add_I_mul_sn_eq_tprod`:
   `dn(z, k) + I k sn(z, k)` equals the alternating infinite product
   `∏' m : ℕ, ((1 + (-1)^(m + 1) q^(m + 1/2) v⁻¹) * (1 - (-1)^(m + 1) q^(m + 1/2) v)) /`
   `((1 - (-1)^(m + 1) q^(m + 1/2) v⁻¹) * (1 + (-1)^(m + 1) q^(m + 1/2) v))`,
   where `q^(m + 1/2) = exp(-(2 m + 1) π K' / (2 K))` and `v = exp(I π z / (2 K))`.
2. `JacobiElliptic.hasProd_complexJacobiDn_sub_cn_div` and
   `JacobiElliptic.complexJacobiDn_sub_cn_div_eq_tprod`:
   `(dn(z, k) - k cn(z, k)) / k'` equals the infinite product
   `∏' n : ℕ, ((1 - q^(n + 1/2) v⁻¹) * (1 - q^(n + 1/2) v)) /`
   `((1 + q^(n + 1/2) v⁻¹) * (1 + q^(n + 1/2) v))`
   (Greenhill p. 266 formula (39), instantiated at `complementaryModulus k` to give
   `(dn(z, k') - k' cn(z, k')) / k`).

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.5 (infinite products for `dn(z, k) ± i k sn(z, k)` and half-angle factors).
- A. G. Greenhill, *The Applications of Elliptic Functions* (French ed. *Les fonctions elliptiques
  et leurs applications*, Éditions Jacques Gabay, 1895), p. 266, formula (39).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Real

namespace JacobiElliptic

open TauCeti TauCeti.Real

/-! ### Private nome-square-root and half-angle variable helpers -/

private def halfNomeC (k : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
    (2 * (legendreK k : ℂ)))

private def halfAngleExp (k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))

private lemma halfNomeC_def (k : ℝ) :
    halfNomeC k = Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (2 * (legendreK k : ℂ))) := rfl

private lemma halfAngleExp_def (k : ℝ) (z : ℂ) :
    halfAngleExp k z = Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) := rfl

private lemma halfNomeC_eq_sqrt_ellipticNome (k : ℝ) :
    halfNomeC k = (√(ellipticNome k) : ℂ) := by
  rw [halfNomeC_def, ellipticNome_def, ← Real.exp_half, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma halfNomeC_sq (k : ℝ) : halfNomeC k ^ 2 = (ellipticNome k : ℂ) := by
  rw [halfNomeC_eq_sqrt_ellipticNome, ← Complex.ofReal_pow, Real.sq_sqrt (ellipticNome_pos k).le]

private lemma norm_halfNomeC (k : ℝ) : ‖halfNomeC k‖ = √(ellipticNome k) := by
  rw [halfNomeC_eq_sqrt_ellipticNome, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma halfNomeC_ne_zero (k : ℝ) : halfNomeC k ≠ 0 := by
  rw [halfNomeC_def]; exact Complex.exp_ne_zero _

private lemma halfAngleExp_ne_zero (k : ℝ) (z : ℂ) : halfAngleExp k z ≠ 0 := by
  rw [halfAngleExp_def]; exact Complex.exp_ne_zero _

private lemma halfAngleExp_zero (k : ℝ) : halfAngleExp k 0 = 1 := by
  simp [halfAngleExp_def]

private lemma ellipticNome_rpow_half_add_eq (k : ℝ) (m : ℕ) :
    ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (ellipticNome k : ℂ) ^ m * halfNomeC k := by
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  rw [Real.rpow_add hq0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  push_cast; rw [halfNomeC_eq_sqrt_ellipticNome]

private lemma halfAngleExp_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    halfAngleExp k (z + 2 * (legendreK k : ℂ)) = -halfAngleExp k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  rw [halfAngleExp_def, halfAngleExp_def,
    show Complex.I * (Real.pi : ℂ) * (z + 2 * (legendreK k : ℂ)) / (2 * (legendreK k : ℂ)) =
      Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) + Real.pi * Complex.I by
      rw [mul_add, add_div]; congr 1; field_simp [hK],
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma halfAngleExp_add_four_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    halfAngleExp k (z + 4 * (legendreK k : ℂ)) = halfAngleExp k z := by
  rw [show z + 4 * (legendreK k : ℂ) =
      (z + 2 * (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) by ring,
    halfAngleExp_add_two_mul_legendreK hk0 hk1, halfAngleExp_add_two_mul_legendreK hk0 hk1,
    neg_neg]

private lemma halfAngleExp_add_I_mul_legendreK_compl (k : ℝ) (z : ℂ) :
    halfAngleExp k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      halfNomeC k * halfAngleExp k z := by
  rw [halfAngleExp_def, halfNomeC_def, halfAngleExp_def, ← Complex.exp_add]
  congr 1
  calc Complex.I * (Real.pi : ℂ) *
        (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) / (2 * (legendreK k : ℂ))
      = (Complex.I ^ 2 * (Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) +
          Complex.I * (Real.pi : ℂ) * z) / (2 * (legendreK k : ℂ)) := by ring
    _ = -(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) +
          Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) := by
          rw [Complex.I_sq]; ring

private lemma halfAngleExp_add_two_mul_I_mul_legendreK_compl (k : ℝ) (z : ℂ) :
    halfAngleExp k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (ellipticNome k : ℂ) * halfAngleExp k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    halfAngleExp_add_I_mul_legendreK_compl, halfAngleExp_add_I_mul_legendreK_compl, ← mul_assoc,
    ← sq, halfNomeC_sq]

private lemma exp_neg_I_pi_div_two_mul_K_eq (k : ℝ) (z : ℂ) :
    Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
      (halfAngleExp k z)⁻¹ := by
  rw [halfAngleExp_def, ← Complex.exp_neg]; congr 1; ring

private lemma exp_neg_I_pi_div_K_eq (k : ℝ) (z : ℂ) :
    Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) =
      (halfAngleExp k z ^ 2)⁻¹ := by
  rw [halfAngleExp_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1; push_cast; ring

/-! ### Private `qTheta` product identities and nonvanishing helpers -/

private lemma ofReal_tprod_eq {f : ℕ → ℝ} (hm : Multipliable f) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) :=
  (hm.hasProd.map (algebraMap ℝ ℂ) Complex.continuous_ofReal).tprod_eq.symm

private lemma qTheta_inv_arg {q w : ℂ} (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ mul_comm _ _
  rw [hprod, ← mul_assoc]; congr 1; field_simp [hw]; ring

private lemma multipliable_one_sub_pow_nat_mul {s : ℂ} (hs : ‖s‖ < 1) (a : ℂ) :
    Multipliable fun n : ℕ ↦ 1 - s ^ n * a := by
  refine multipliable_one_sub_of_summable ?_
  simpa [norm_mul, norm_pow] using (summable_geometric_of_lt_one (norm_nonneg s) hs).mul_right ‖a‖

private lemma hasProd_linear_pair_eq_qTheta {s a b v : ℂ} (hs : ‖s‖ < 1)
    (ha : a ≠ 0) (hab : a * b = s) :
    HasProd (fun n : ℕ ↦ (1 - s ^ n * (b * v⁻¹)) * (1 - s ^ n * (a * v)))
      (qTheta s (a * v)) := by
  have hmb : Multipliable fun n : ℕ ↦ 1 - s ^ n * (b * v⁻¹) :=
    multipliable_one_sub_pow_nat_mul hs _
  have hma : Multipliable fun n : ℕ ↦ 1 - s ^ n * (a * v) :=
    multipliable_one_sub_pow_nat_mul hs _
  have hm_pair : Multipliable fun n : ℕ ↦ (1 - s ^ n * (b * v⁻¹)) * (1 - s ^ n * (a * v)) :=
    hmb.mul hma
  have hshift_b : (∏' n : ℕ, (1 - s ^ n * (b * v⁻¹))) =
      ∏' n : ℕ, (1 - s ^ (n + 1) * (a * v)⁻¹) := by
    refine tprod_congr fun n ↦ ?_
    have hb_eq : b = s * a⁻¹ := by rw [← hab]; field_simp [ha]
    rw [pow_succ, hb_eq]
    simp only [mul_inv_rev]
    ring
  have hsplit_a : (∏' n : ℕ, (1 - s ^ n * (a * v))) =
      (1 - a * v) * ∏' n : ℕ, (1 - s ^ (n + 1) * (a * v)) := by
    simpa [pow_zero, one_mul] using
      _root_.tprod_eq_zero_mul' (f := fun n ↦ 1 - s ^ n * (a * v))
        (multipliable_one_sub_pow_mul hs (a * v))
  have htprod : (∏' n : ℕ, (1 - s ^ n * (b * v⁻¹)) * (1 - s ^ n * (a * v))) =
      qTheta s (a * v) := by
    rw [hmb.tprod_mul hma, hshift_b, hsplit_a, qTheta_eq_mul_tprod_mul_tprod hs (a * v)]
    ring
  rw [← htprod]
  exact hm_pair.hasProd

private lemma qTheta_mul_neg_eq_qTheta_sq {s w : ℂ} (hs : ‖s‖ < 1) :
    qTheta s w * qTheta s (-w) = qTheta (s ^ 2) (w ^ 2) := by
  have hs2 : ‖s ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs two_ne_zero
  rw [qTheta_eq_mul_tprod_mul_tprod hs w, qTheta_eq_mul_tprod_mul_tprod hs (-w),
    qTheta_eq_mul_tprod_mul_tprod hs2 (w ^ 2)]
  have h1 : (∏' n : ℕ, (1 - s ^ (n + 1) * w)) * ∏' n : ℕ, (1 - s ^ (n + 1) * (-w)) =
      ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * w ^ 2) := by
    rw [← (multipliable_one_sub_pow_mul hs w).tprod_mul (multipliable_one_sub_pow_mul hs (-w))]
    refine tprod_congr fun n ↦ ?_
    rw [← pow_mul, mul_comm 2 (n + 1), pow_mul]; ring
  have h2 : (∏' n : ℕ, (1 - s ^ (n + 1) * w⁻¹)) * ∏' n : ℕ, (1 - s ^ (n + 1) * (-w)⁻¹) =
      ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (w ^ 2)⁻¹) := by
    rw [← (multipliable_one_sub_pow_mul hs w⁻¹).tprod_mul
      (multipliable_one_sub_pow_mul hs (-w)⁻¹)]
    refine tprod_congr fun n ↦ ?_
    rw [inv_neg, ← pow_mul, mul_comm 2 (n + 1), pow_mul, ← inv_pow]; ring
  calc (1 - w) * ((∏' n : ℕ, (1 - s ^ (n + 1) * w)) *
          ∏' n : ℕ, (1 - s ^ (n + 1) * w⁻¹)) *
        ((1 - -w) * ((∏' n : ℕ, (1 - s ^ (n + 1) * -w)) *
          ∏' n : ℕ, (1 - s ^ (n + 1) * (-w)⁻¹)))
      = ((1 - w) * (1 - -w)) *
          (((∏' n : ℕ, (1 - s ^ (n + 1) * w)) * ∏' n : ℕ, (1 - s ^ (n + 1) * -w)) *
          ((∏' n : ℕ, (1 - s ^ (n + 1) * w⁻¹)) * ∏' n : ℕ, (1 - s ^ (n + 1) * (-w)⁻¹))) := by
        ring
    _ = (1 - w ^ 2) * ((∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * w ^ 2)) *
          ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (w ^ 2)⁻¹)) := by
        rw [h1, h2]; ring

private lemma jacobiQTheta4_eq_mul_qTheta {s : ℂ} (k : ℝ) (hs : ‖s‖ < 1)
    (hsq : s ^ 2 = (ellipticNome k : ℂ) ^ 2) (z : ℂ) :
    qTheta s (halfNomeC k * halfAngleExp k z) * qTheta s (-halfNomeC k * halfAngleExp k z) =
      jacobiQTheta4 k z := by
  have heq : qTheta s (halfNomeC k * halfAngleExp k z) *
        qTheta s (-halfNomeC k * halfAngleExp k z) =
      qTheta (s ^ 2) ((halfNomeC k * halfAngleExp k z) ^ 2) := by
    rw [show -halfNomeC k * halfAngleExp k z = -(halfNomeC k * halfAngleExp k z) by ring]
    exact qTheta_mul_neg_eq_qTheta_sq hs
  rw [heq, hsq, mul_pow, halfNomeC_sq, jacobiQTheta4_def]; dsimp only
  congr 2; rw [halfAngleExp_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma norm_halfAngleExp_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    √(ellipticNome k) < ‖halfAngleExp k z‖ ∧ ‖halfAngleExp k z‖ < (√(ellipticNome k))⁻¹ := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk
  have hre : (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))).re =
      -Real.pi * z.im / (2 * legendreK k) := by
    have h1 : Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) =
        ((Real.pi / (2 * legendreK k) : ℝ) : ℂ) * (Complex.I * z) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]; simp; ring
  have hv_norm : ‖halfAngleExp k z‖ = Real.exp (-Real.pi * z.im / (2 * legendreK k)) := by
    rw [halfAngleExp_def, Complex.norm_exp, hre]
  have harg_bounds : -Real.pi * legendreK (complementaryModulus k) / (2 * legendreK k) <
      -Real.pi * z.im / (2 * legendreK k) ∧
      -Real.pi * z.im / (2 * legendreK k) <
      Real.pi * legendreK (complementaryModulus k) / (2 * legendreK k) := by
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    exact ⟨div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity),
      div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)⟩
  have hsqrt_eq : √(ellipticNome k) =
      Real.exp (-Real.pi * legendreK (complementaryModulus k) / (2 * legendreK k)) := by
    rw [ellipticNome_def, ← Real.exp_half]; congr 1; ring
  have hsqrt_inv : (√(ellipticNome k))⁻¹ =
      Real.exp (Real.pi * legendreK (complementaryModulus k) / (2 * legendreK k)) := by
    rw [hsqrt_eq, ← Real.exp_neg]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hv_norm, hsqrt_eq]; exact Real.exp_lt_exp.2 harg_bounds.1
  · rw [hv_norm, hsqrt_inv]; exact Real.exp_lt_exp.2 harg_bounds.2

private lemma qTheta_halfNome_ne_zero_of_abs {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {s : ℂ} (hs_norm : ‖s‖ = ellipticNome k)
    (ε : ℂ) (hε : ‖ε‖ = 1) {z : ℂ} (hz : |z.im| < legendreK (complementaryModulus k)) :
    qTheta s (ε * halfNomeC k * halfAngleExp k z) ≠ 0 := by
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hs_lt : ‖s‖ < 1 := hs_norm.symm ▸ hq1
  obtain ⟨hv_gt, hv_lt⟩ := norm_halfAngleExp_bounds hk0 hk1 hz
  have hprod_norm : ‖ε * halfNomeC k * halfAngleExp k z‖ =
      √(ellipticNome k) * ‖halfAngleExp k z‖ := by
    rw [norm_mul, norm_mul, hε, one_mul, norm_halfNomeC]
  have hsqrt_pos : 0 < √(ellipticNome k) := Real.sqrt_pos.2 hq0
  have hprod_gt : ellipticNome k < ‖ε * halfNomeC k * halfAngleExp k z‖ := by
    rw [hprod_norm]
    calc ellipticNome k = √(ellipticNome k) * √(ellipticNome k) :=
          (Real.mul_self_sqrt hq0.le).symm
      _ < √(ellipticNome k) * ‖halfAngleExp k z‖ := mul_lt_mul_of_pos_left hv_gt hsqrt_pos
  have hprod_lt : ‖ε * halfNomeC k * halfAngleExp k z‖ < 1 := by
    rw [hprod_norm]
    calc √(ellipticNome k) * ‖halfAngleExp k z‖ < √(ellipticNome k) * (√(ellipticNome k))⁻¹ :=
          mul_lt_mul_of_pos_left hv_lt hsqrt_pos
      _ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  refine qTheta_ne_zero hs_lt fun n hn ↦ ?_
  have hnorm_eq := congr_arg norm hn
  rw [norm_zpow, hs_norm] at hnorm_eq
  rcases le_total n 0 with hn0 | hn1
  · rcases eq_or_lt_of_le hn0 with rfl | hneg
    · simp only [zpow_zero] at hnorm_eq; linarith
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (by omega : n ≤ 0)
      have hm1 : 1 ≤ m := by omega
      rw [zpow_neg, zpow_natCast] at hnorm_eq
      have hpow : ellipticNome k ^ m ≤ ellipticNome k :=
        (pow_le_pow_of_le_one hq0.le hq1.le hm1).trans_eq (pow_one _)
      have hinv : (ellipticNome k)⁻¹ ≤ (ellipticNome k ^ m)⁻¹ :=
        inv_anti₀ (pow_pos hq0 m) hpow
      have h1 : 1 < (ellipticNome k)⁻¹ := (one_lt_inv₀ hq0).2 hq1
      linarith
  · rcases eq_or_lt_of_le hn1 with rfl | hpos
    · simp only [zpow_zero] at hnorm_eq; linarith
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      have hm1 : 1 ≤ m := by omega
      rw [zpow_natCast] at hnorm_eq
      have hpow : ellipticNome k ^ m ≤ ellipticNome k :=
        (pow_le_pow_of_le_one hq0.le hq1.le hm1).trans_eq (pow_one _)
      linarith

private lemma deriv_qTheta_halfNome_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {s ε : ℂ} (hs_lt : ‖s‖ < 1) (hs_ne : s ≠ 0) (hεs : ε * (ellipticNome k : ℂ) = s)
    (hD_diff : Differentiable ℂ fun w ↦ qTheta s (ε * halfNomeC k * halfAngleExp k w)) :
    let u₀ := Complex.I * (legendreK (complementaryModulus k) : ℂ)
    let D := fun w ↦ qTheta s (ε * halfNomeC k * halfAngleExp k w)
    D u₀ = 0 ∧ deriv D u₀ ≠ 0 := by
  intro u₀ D
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hu₀_zero : D u₀ = 0 := by
    have hr2 : ε * halfNomeC k * halfAngleExp k u₀ = s * 1 := by
      have h0 : u₀ = 0 + Complex.I * (legendreK (complementaryModulus k) : ℂ) := by simp [u₀]
      rw [h0, halfAngleExp_add_I_mul_legendreK_compl, halfAngleExp_zero, mul_one]
      calc ε * halfNomeC k * halfNomeC k = ε * halfNomeC k ^ 2 := by ring
        _ = s * 1 := by rw [halfNomeC_sq, hεs, mul_one]
    dsimp only [D]
    rw [hr2, qTheta_mul_left hs_lt hs_ne one_ne_zero, qTheta_one, mul_zero]
  refine ⟨hu₀_zero, ?_⟩
  let g : ℂ → ℂ := fun w ↦ D (u₀ + w)
  have hg_eq : g = fun w ↦ -(halfAngleExp k w)⁻¹ * qTheta s
      (Complex.exp (2 * Real.pi * Complex.I * (w / (4 * (legendreK k : ℂ))))) := funext fun w ↦ by
    have hrw : ε * halfNomeC k * halfAngleExp k (u₀ + w) = s * halfAngleExp k w := by
      rw [show u₀ + w = w + Complex.I * (legendreK (complementaryModulus k) : ℂ) by
          simp only [u₀]; ring, halfAngleExp_add_I_mul_legendreK_compl]
      calc ε * halfNomeC k * (halfNomeC k * halfAngleExp k w)
          = (ε * halfNomeC k ^ 2) * halfAngleExp k w := by ring
        _ = s * halfAngleExp k w := by rw [halfNomeC_sq, hεs]
    have hexp : halfAngleExp k w =
        Complex.exp (2 * Real.pi * Complex.I * (w / (4 * (legendreK k : ℂ)))) := by
      rw [halfAngleExp_def]; congr 1; field_simp [hK]; ring
    dsimp only [g, D]
    rw [hrw, qTheta_mul_left hs_lt hs_ne (halfAngleExp_ne_zero k w), ← hexp]
  have hq_exp : HasDerivAt (fun w : ℂ ↦ qTheta s
      (Complex.exp (2 * Real.pi * Complex.I * (w / (4 * (legendreK k : ℂ))))))
      (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - s ^ (n + 1))) ^ 2 *
        (1 / (4 * (legendreK k : ℂ)))) 0 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w / (4 * (legendreK k : ℂ)))
        (1 / (4 * (legendreK k : ℂ))) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const (4 * (legendreK k : ℂ))
    simpa [Function.comp_def] using
      (hasDerivAt_qTheta_exp_zero hs_lt).comp_of_eq (0 : ℂ) hlin (zero_div _).symm
  have hpre_diff : DifferentiableAt ℂ (fun w : ℂ ↦ -(halfAngleExp k w)⁻¹) 0 := by
    have heq : (fun w : ℂ ↦ -(halfAngleExp k w)⁻¹) =
        fun w ↦ -Complex.exp (-(Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ)))) :=
      funext fun w ↦ by rw [halfAngleExp_def, Complex.exp_neg]
    rw [heq]; fun_prop
  have hm := hpre_diff.hasDerivAt.fun_mul hq_exp
  have hm0 : qTheta s
      (Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) / (4 * (legendreK k : ℂ))))) = 0 := by
    simp [qTheta_one]
  rw [hm0, mul_zero, zero_add] at hm
  have hmg : HasDerivAt g (-(halfAngleExp k 0)⁻¹ *
      (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - s ^ (n + 1))) ^ 2 *
        (1 / (4 * (legendreK k : ℂ))))) 0 := by
    rw [hg_eq]; exact hm
  have hg_comp : HasDerivAt g (deriv D u₀) 0 := by
    have hshift : HasDerivAt (fun w : ℂ ↦ u₀ + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add u₀
    have hD_at : HasDerivAt D (deriv D u₀) (u₀ + 0) := by
      simpa only [add_zero] using (hD_diff u₀).hasDerivAt
    simpa [g, Function.comp_def] using hD_at.comp (0 : ℂ) hshift
  rw [hg_comp.unique hmg, halfAngleExp_zero, inv_one]
  exact mul_ne_zero (neg_ne_zero.2 one_ne_zero)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.2
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero))
      (pow_ne_zero 2 (tprod_one_sub_pow_ne_zero hs_lt)))
      (one_div_ne_zero (mul_ne_zero (by norm_num) hK)))

/-! ### Double-zero Liouville constant-quotient helper -/

private lemma deriv_eq_zero_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ w : ℂ, f (-w) = f w) : deriv f 0 = 0 := by
  have hd_pos : HasDerivAt f (deriv f 0) 0 := (hf 0).hasDerivAt
  have hd_neg : HasDerivAt (fun w : ℂ ↦ f (-w)) (-deriv f 0) 0 := by
    have hcomp := hd_pos.comp_of_eq (0 : ℂ) (hasDerivAt_id (0 : ℂ)).neg neg_zero.symm
    simpa [Function.comp_def] using hcomp
  rw [show (fun w : ℂ ↦ f (-w)) = f from funext heven] at hd_neg
  linear_combination (hd_pos.unique hd_neg) / 2

private lemma shift_eq_zero_and_deriv_zero {N B F : ℂ → ℂ} {u₀ : ℂ}
    (hN_diff : Differentiable ℂ N) (hB_diff : Differentiable ℂ B)
    (hB0 : B 0 = 0) (hB_even : ∀ w : ℂ, B (-w) = B w)
    (hF_diff : DifferentiableAt ℂ F 0)
    (hN_shift : ∀ w : ℂ, N (u₀ + w) = F w * B w) :
    N u₀ = 0 ∧ deriv N u₀ = 0 := by
  have hB_deriv : deriv B 0 = 0 := deriv_eq_zero_of_even hB_diff hB_even
  have hN0 : N u₀ = 0 := by
    have h := hN_shift 0; rw [add_zero, hB0, mul_zero] at h; exact h
  have hdN_at : HasDerivAt (fun w : ℂ ↦ N (u₀ + w)) (deriv N u₀) 0 := by
    have hs : HasDerivAt (fun w : ℂ ↦ u₀ + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add u₀
    have hNat : HasDerivAt N (deriv N u₀) (u₀ + 0) := by
      simpa only [add_zero] using (hN_diff u₀).hasDerivAt
    simpa [Function.comp_def] using hNat.comp (0 : ℂ) hs
  have hd_prod : HasDerivAt (fun w : ℂ ↦ F w * B w) 0 0 := by
    have hd_B : HasDerivAt B 0 0 := (hB_diff 0).hasDerivAt.congr_deriv hB_deriv
    simpa [hB0] using hF_diff.hasDerivAt.fun_mul hd_B
  rw [show (fun w : ℂ ↦ N (u₀ + w)) = fun w ↦ F w * B w from funext hN_shift] at hdN_at
  exact ⟨hN0, hdN_at.unique hd_prod⟩

private lemma dense_ne_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne0 : ∃ z₀ : ℂ, f z₀ ≠ 0) : Dense {w : ℂ | f w ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨w₀, hw₀⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  rcases (hf.analyticAt w₀).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · obtain ⟨z₀, hz₀⟩ := hne0
    have h0_all : AnalyticOnNhd ℂ f univ := fun x _ ↦ hf.analyticAt x
    exact hz₀ (h0_all.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_univ (mem_univ w₀)
      (h0.filter_mono nhdsWithin_le_nhds).frequently (mem_univ z₀))
  · obtain ⟨w₁, hw₁_ne, hw₁_U⟩ := (hne.and (nhdsWithin_le_nhds (hU.mem_nhds hw₀))).exists
    have hmem : w₁ ∈ U ∩ {w : ℂ | f w ≠ 0} := ⟨hw₁_U, hw₁_ne⟩
    rw [hdisj] at hmem; exact Set.notMem_empty w₁ hmem

private lemma fun_add_int_mul {α : Type*} {G : ℂ → α} {P : ℂ} (hp : ∀ x, G (x + P) = G x) :
    ∀ (k : ℤ) (x : ℂ), G (x + (k : ℂ) * P) = G x := by
  have hsub : ∀ y, G (y - P) = G y := fun y ↦ by simpa [sub_add_cancel] using (hp (y - P)).symm
  have hnat : ∀ (m : ℕ) (x : ℂ), G (x + (m : ℂ) * P) = G x := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [show x + ((m + 1 : ℕ) : ℂ) * P = (x + (m : ℂ) * P) + P by push_cast; ring, hp, ih]
  have hneg : ∀ (m : ℕ) (x : ℂ), G (x - (m : ℂ) * P) = G x := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [show x - ((m + 1 : ℕ) : ℂ) * P = (x - (m : ℂ) * P) - P by push_cast; ring, hsub, ih]
  intro k x
  cases k with
  | ofNat m => simpa using hnat m x
  | negSucc m =>
    rw [Int.negSucc_eq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    simpa [Nat.cast_add] using hneg (m + 1) x

private lemma fun_eq_zero_iff_add_int_mul {D : ℂ → ℂ} {P : ℂ}
    (hp : ∀ x, D (x + P) = 0 ↔ D x = 0) :
    ∀ (k : ℤ) (x : ℂ), D (x + (k : ℂ) * P) = 0 ↔ D x = 0 := by
  have hsub : ∀ y, D (y - P) = 0 ↔ D y = 0 := fun y ↦ by
    simpa [sub_add_cancel] using (hp (y - P)).symm
  have hnat : ∀ (m : ℕ) (x : ℂ), D (x + (m : ℂ) * P) = 0 ↔ D x = 0 := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [show x + ((m + 1 : ℕ) : ℂ) * P = (x + (m : ℂ) * P) + P by push_cast; ring, hp, ih]
  have hneg : ∀ (m : ℕ) (x : ℂ), D (x - (m : ℂ) * P) = 0 ↔ D x = 0 := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [show x - ((m + 1 : ℕ) : ℂ) * P = (x - (m : ℂ) * P) - P by push_cast; ring, hsub, ih]
  intro k x
  cases k with
  | ofNat m => simpa using hnat m x
  | negSucc m =>
    rw [Int.negSucc_eq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    simpa [Nat.cast_add] using hneg (m + 1) x

private lemma isBounded_of_two_periods_gen {G : ℂ → ℂ} {P₁ P₂ : ℂ}
    (hP₁_re : 0 < P₁.re) (hP₁_im : P₁.im = 0) (hP₂_im : 0 < P₂.im)
    (hG_cont : Continuous G)
    (hper₁ : ∀ w : ℂ, G (w + P₁) = G w)
    (hper₂ : ∀ w : ℂ, G (w + P₂) = G w) :
    Bornology.IsBounded (range G) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (P₁.re + P₂.im)).exists_bound_of_continuousOn
    hG_cont.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨w, rfl⟩
  set m : ℤ := ⌊w.im / P₂.im⌋
  set w' : ℂ := w - (m : ℂ) * P₂
  set n : ℤ := ⌊w'.re / P₁.re⌋
  set u : ℂ := w' - (n : ℂ) * P₁
  have hm_ge : 0 ≤ w'.im := by
    have h : (m : ℝ) * P₂.im ≤ w.im := (le_div_iff₀ hP₂_im).1 (Int.floor_le (w.im / P₂.im))
    have him : w'.im = w.im - (m : ℝ) * P₂.im := by simp [w']
    linarith
  have hm_le : w'.im ≤ P₂.im := by
    have h : w.im < ((m : ℝ) + 1) * P₂.im :=
      (div_lt_iff₀ hP₂_im).1 (Int.lt_floor_add_one (w.im / P₂.im))
    have him : w'.im = w.im - (m : ℝ) * P₂.im := by simp [w']
    linarith
  have hn_ge : 0 ≤ u.re := by
    have h : (n : ℝ) * P₁.re ≤ w'.re := (le_div_iff₀ hP₁_re).1 (Int.floor_le (w'.re / P₁.re))
    have hre : u.re = w'.re - (n : ℝ) * P₁.re := by simp [u, hP₁_im]
    linarith
  have hn_le : u.re ≤ P₁.re := by
    have h : w'.re < ((n : ℝ) + 1) * P₁.re :=
      (div_lt_iff₀ hP₁_re).1 (Int.lt_floor_add_one (w'.re / P₁.re))
    have hre : u.re = w'.re - (n : ℝ) * P₁.re := by simp [u, hP₁_im]
    linarith
  have hu_im : u.im = w'.im := by simp [u, hP₁_im]
  have hu_ball : u ∈ closedBall (0 : ℂ) (P₁.re + P₂.im) := by
    rw [mem_closedBall, dist_zero_right]
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ = u.re + u.im := by rw [abs_of_nonneg hn_ge, abs_of_nonneg (hu_im ▸ hm_ge)]
      _ ≤ P₁.re + P₂.im := by rw [hu_im]; exact add_le_add hn_le hm_le
  have hw_eq : w = (u + (n : ℂ) * P₁) + (m : ℂ) * P₂ := by dsimp only [u, w']; ring
  rw [hw_eq, fun_add_int_mul hper₂ m, fun_add_int_mul hper₁ n]
  exact hC u hu_ball

private lemma quot_sq_eq_const_of_periods {N D : ℂ → ℂ} {u₀ P₁ P₂ : ℂ}
    (hN_diff : Differentiable ℂ N) (hD_diff : Differentiable ℂ D)
    (hD0 : D 0 ≠ 0)
    (hP₁_re : 0 < P₁.re) (hP₁_im : P₁.im = 0) (hP₂_im : 0 < P₂.im)
    (hu₀ : D u₀ = 0) (hDu₀ : deriv D u₀ ≠ 0)
    (hNu₀ : N u₀ = 0) (hDNu₀ : deriv N u₀ = 0)
    (hD_zeros : ∀ w : ℂ, D w = 0 → ∃ n m : ℤ, w = u₀ + (n : ℂ) * P₁ + (m : ℂ) * P₂)
    (hper₁ : ∀ w : ℂ, D w ≠ 0 → N (w + P₁) / D (w + P₁) ^ 2 = N w / D w ^ 2)
    (hper₂ : ∀ w : ℂ, D w ≠ 0 → N (w + P₂) / D (w + P₂) ^ 2 = N w / D w ^ 2)
    (hD_per₁ : ∀ w : ℂ, D (w + P₁) = 0 ↔ D w = 0)
    (hD_per₂ : ∀ w : ℂ, D (w + P₂) = 0 ↔ D w = 0) :
    ∀ z : ℂ, D z ≠ 0 → N z / D z ^ 2 = N 0 / D 0 ^ 2 := by
  let F : ℂ → ℂ := fun w ↦ N w / D w ^ 2
  let G : ℂ → ℂ := fun w ↦
    if D w = 0 then dslope (dslope N u₀) u₀ u₀ / dslope D u₀ u₀ ^ 2 else F w
  have hD_iter := fun P hDp ↦ fun_eq_zero_iff_add_int_mul (D := D) (P := P) hDp
  have hF_iter : ∀ (P : ℂ), (∀ x, D (x + P) = 0 ↔ D x = 0) →
      (∀ x, D x ≠ 0 → F (x + P) = F x) →
      ∀ (k : ℤ) (x : ℂ), D x ≠ 0 → F (x + (k : ℂ) * P) = F x := by
    intro P hDp hFp k
    have hsub : ∀ y, D y ≠ 0 → F (y - P) = F y := fun y hy ↦ by
      have hy' : D (y - P) ≠ 0 := fun h0 ↦ hy (by simpa [sub_add_cancel] using (hDp (y - P)).2 h0)
      simpa [sub_add_cancel] using (hFp (y - P) hy').symm
    have hnat : ∀ (m : ℕ) (x : ℂ), D x ≠ 0 → F (x + (m : ℂ) * P) = F x := fun m ↦ by
      induction m with
      | zero => intro x _; simp
      | succ m ih =>
        intro x hx
        have hxm : D (x + (m : ℂ) * P) ≠ 0 := by
          have h := hD_iter P hDp m x
          simp only [Int.cast_natCast] at h
          rwa [ne_eq, h]
        rw [show x + ((m + 1 : ℕ) : ℂ) * P = (x + (m : ℂ) * P) + P by push_cast; ring,
          hFp _ hxm, ih x hx]
    have hneg : ∀ (m : ℕ) (x : ℂ), D x ≠ 0 → F (x - (m : ℂ) * P) = F x := fun m ↦ by
      induction m with
      | zero => intro x _; simp
      | succ m ih =>
        intro x hx
        have hxm : D (x - (m : ℂ) * P) ≠ 0 := by
          have h := hD_iter P hDp (-m) x
          rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg] at h
          rwa [ne_eq, h]
        rw [show x - ((m + 1 : ℕ) : ℂ) * P = (x - (m : ℂ) * P) - P by push_cast; ring,
          hsub _ hxm, ih x hx]
    intro x hx
    cases k with
    | ofNat m => simpa using hnat m x hx
    | negSucc m =>
      rw [Int.negSucc_eq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
      simpa [Nat.cast_add] using hneg (m + 1) x hx
  have hG_diff : Differentiable ℂ G := by
    intro w₀
    by_cases hDw₀ : D w₀ = 0
    · obtain ⟨n, m, hw₀⟩ := hD_zeros w₀ hDw₀
      let shift : ℂ := (n : ℂ) * P₁ + (m : ℂ) * P₂
      have hw₀_sub : w₀ - shift = u₀ := by rw [hw₀]; simp only [shift]; ring
      let Q : ℂ → ℂ := fun w ↦
        dslope (dslope N u₀) u₀ (w - shift) / dslope D u₀ (w - shift) ^ 2
      have hdN1 : Differentiable ℂ (dslope N u₀) :=
        differentiableOn_univ.1
          ((Complex.differentiableOn_dslope univ_mem).2 hN_diff.differentiableOn)
      have hdN2 : Differentiable ℂ (dslope (dslope N u₀) u₀) :=
        differentiableOn_univ.1
          ((Complex.differentiableOn_dslope univ_mem).2 hdN1.differentiableOn)
      have hdD1 : Differentiable ℂ (dslope D u₀) :=
        differentiableOn_univ.1
          ((Complex.differentiableOn_dslope univ_mem).2 hD_diff.differentiableOn)
      have hQ_diff : DifferentiableAt ℂ Q w₀ := by
        have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - shift) w₀ :=
          differentiableAt_id.sub (differentiableAt_const _)
        refine (hdN2.differentiableAt.comp w₀ hsub).div
          ((hdD1.differentiableAt.comp w₀ hsub).pow 2) ?_
        rw [hw₀_sub, dslope_same]
        exact pow_ne_zero 2 hDu₀
      have hDu_punc : ∀ᶠ u in 𝓝[≠] u₀, D u ≠ 0 := by
        rcases (hD_diff.analyticAt u₀).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
        · exfalso
          have h0_all : AnalyticOnNhd ℂ D univ := fun x _ ↦ hD_diff.analyticAt x
          exact hD0 (h0_all.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
            isPreconnected_univ (mem_univ u₀)
            (h0.filter_mono nhdsWithin_le_nhds).frequently (mem_univ 0))
        · exact hne
      have hsub_tendsto : Tendsto (fun w : ℂ ↦ w - shift) (𝓝[≠] w₀) (𝓝[≠] u₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun w : ℂ ↦ w - shift) := continuous_id.sub continuous_const
          simpa only [hw₀_sub] using (hc.tendsto w₀).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          rw [mem_compl_singleton_iff] at hw ⊢
          intro h0; rw [← hw₀_sub] at h0; exact hw (sub_left_inj.1 h0)
      have hGQ : G =ᶠ[𝓝 w₀] Q := by
        filter_upwards [eventually_nhdsWithin_iff.1 (hsub_tendsto.eventually hDu_punc)] with w hw
        by_cases hweq : w = w₀
        · subst hweq; simp [G, Q, hDw₀, hw₀_sub]
        · have hDu : D (w - shift) ≠ 0 := hw hweq
          have hw_eq : w = ((w - shift) + (n : ℂ) * P₁) + (m : ℂ) * P₂ := by
            dsimp only [shift]; ring
          have hDw_ne : D w ≠ 0 := by
            intro h0
            apply hDu
            rw [hw_eq, hD_iter P₂ hD_per₂ m, hD_iter P₁ hD_per₁ n] at h0
            exact h0
          have hFw : F w = F (w - shift) := by
            have h1 := hF_iter P₂ hD_per₂ hper₂ m ((w - shift) + (n : ℂ) * P₁)
              (by rwa [ne_eq, hD_iter P₁ hD_per₁ n])
            have h2 := hF_iter P₁ hD_per₁ hper₁ n (w - shift) hDu
            rw [← hw_eq] at h1
            exact h1.trans h2
          have hu_ne : w - shift ≠ u₀ := fun h0 ↦ by
            rw [← hw₀_sub] at h0; exact hweq (sub_left_inj.1 h0)
          have hsub_ne : (w - shift) - u₀ ≠ 0 := sub_ne_zero.2 hu_ne
          have hdD_ne : dslope D u₀ (w - shift) ≠ 0 := by
            rw [dslope_of_ne _ hu_ne, slope_def_field, hu₀, sub_zero]
            exact div_ne_zero hDu hsub_ne
          have hN_eq : N (w - shift) =
              ((w - shift) - u₀) ^ 2 * dslope (dslope N u₀) u₀ (w - shift) := by
            rw [dslope_of_ne _ hu_ne, slope_def_field, dslope_same, hDNu₀,
              dslope_of_ne _ hu_ne, slope_def_field, hNu₀, sub_zero, sub_zero]
            field_simp [hsub_ne]
          have hD_eq : D (w - shift) = ((w - shift) - u₀) * dslope D u₀ (w - shift) := by
            rw [dslope_of_ne _ hu_ne, slope_def_field, hu₀, sub_zero]
            field_simp [hsub_ne]
          simp only [G, hDw_ne, ↓reduceIte, Q]
          rw [hFw]
          dsimp only [F]
          rw [hN_eq, hD_eq, mul_pow]
          field_simp [hsub_ne, hdD_ne]
      exact hQ_diff.congr_of_eventuallyEq hGQ
    · have hD_nhd : ∀ᶠ w in 𝓝 w₀, D w ≠ 0 := hD_diff.continuous.continuousAt.eventually_ne hDw₀
      have hF_diff : DifferentiableAt ℂ F w₀ :=
        (hN_diff w₀).div ((hD_diff w₀).pow 2) (pow_ne_zero 2 hDw₀)
      exact hF_diff.congr_of_eventuallyEq (by filter_upwards [hD_nhd] with w hw; simp [G, hw])
  have hdense : Dense {w : ℂ | D w ≠ 0} := dense_ne_zero_of_differentiable hD_diff ⟨0, hD0⟩
  have hG_per₁ : ∀ w : ℂ, G (w + P₁) = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous fun u hu ↦ by
        have hu' : D u ≠ 0 := hu
        have huP : D (u + P₁) ≠ 0 := by rwa [ne_eq, hD_per₁]
        change G (u + P₁) = G u
        simp only [G, hu', huP, ↓reduceIte, F, hper₁ u hu']) w
  have hG_per₂ : ∀ w : ℂ, G (w + P₂) = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous fun u hu ↦ by
        have hu' : D u ≠ 0 := hu
        have huP : D (u + P₂) ≠ 0 := by rwa [ne_eq, hD_per₂]
        change G (u + P₂) = G u
        simp only [G, hu', huP, ↓reduceIte, F, hper₂ u hu']) w
  have hG_bound :=
    isBounded_of_two_periods_gen hP₁_re hP₁_im hP₂_im hG_diff.continuous hG_per₁ hG_per₂
  intro z hz
  have hconst := hG_diff.apply_eq_apply_of_bounded hG_bound z 0
  simpa only [G, hz, hD0, ↓reduceIte, F] using hconst

/-! ### Proofs of Jacobi's and Greenhill's infinite product formulas -/

private lemma qTheta_neg_q_r_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    qTheta (-(ellipticNome k : ℂ)) (halfNomeC k) =
      qTheta (-(ellipticNome k : ℂ)) (-halfNomeC k) := by
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hqn : ‖-(ellipticNome k : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne : -(ellipticNome k : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq0.ne')
  have hr_ne : halfNomeC k ≠ 0 := halfNomeC_ne_zero k
  have harg : -halfNomeC k = -(ellipticNome k : ℂ) * (halfNomeC k)⁻¹ := by
    rw [← halfNomeC_sq k]; field_simp [hr_ne]
  rw [harg, qTheta_mul_left hqn hq_ne (inv_ne_zero hr_ne), qTheta_inv_arg hr_ne, inv_inv]
  field_simp [hr_ne]

/-- **Jacobi's infinite product** (`HasProd` form) for `dn(z, k) + i k sn(z, k)` on the open
horizontal strip `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` (`0 < k < 1`). -/
theorem hasProd_complexJacobiDn_add_I_mul_sn {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasProd (fun m : ℕ ↦
      let qpow : ℂ := ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ)
      let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))
      ((1 + (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 - (-1 : ℂ) ^ (m + 1) * qpow * v)) /
      ((1 - (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 + (-1 : ℂ) ^ (m + 1) * qpow * v)))
      (complexJacobiDn k z + Complex.I * (k : ℂ) * complexJacobiSn k z) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk
  have hK'_pos : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK_pos.ne'
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hnegq_norm : ‖-(ellipticNome k : ℂ)‖ = ellipticNome k := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hnegq_lt : ‖-(ellipticNome k : ℂ)‖ < 1 := by rw [hnegq_norm]; exact hq1
  have hnegq_ne : -(ellipticNome k : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq0.ne')
  let N : ℂ → ℂ := fun w ↦
    (jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * jacobiQTheta3 k w +
      Complex.I * (k : ℂ) * (jacobiQTheta3 k 0 / jacobiQTheta2 k 0) * jacobiQTheta1 k w
  let D : ℂ → ℂ := fun w ↦ qTheta (-(ellipticNome k : ℂ)) (-halfNomeC k * halfAngleExp k w)
  let u₀ : ℂ := Complex.I * (legendreK (complementaryModulus k) : ℂ)
  let P₁ : ℂ := 4 * (legendreK k : ℂ)
  let P₂ : ℂ := 2 * (legendreK k : ℂ) +
    2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)
  have hN_diff : Differentiable ℂ N :=
    ((differentiable_jacobiQTheta3 hk0 hk1).const_mul _).add
      ((differentiable_jacobiQTheta1 hk0 hk1).const_mul _)
  have hD_diff : Differentiable ℂ D := by
    have heq : D = fun w : ℂ ↦ qTheta (-(ellipticNome k : ℂ))
        (Complex.exp (2 * Real.pi * Complex.I *
          ((w + 2 * (legendreK k : ℂ) + u₀) / (4 * (legendreK k : ℂ))))) := funext fun w ↦ by
      dsimp only [D, u₀]
      have harg : -halfNomeC k * halfAngleExp k w =
          Complex.exp (2 * Real.pi * Complex.I *
            ((w + 2 * (legendreK k : ℂ) + Complex.I * (legendreK (complementaryModulus k) : ℂ)) /
              (4 * (legendreK k : ℂ)))) := by
        have h1 : 2 * Real.pi * Complex.I *
            ((w + 2 * (legendreK k : ℂ) + Complex.I * (legendreK (complementaryModulus k) : ℂ)) /
              (4 * (legendreK k : ℂ))) =
            Real.pi * Complex.I +
              (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) +
                Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) := by
          field_simp [hK]; ring_nf; rw [Complex.I_sq]; ring
        rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add, ← halfNomeC_def,
          ← halfAngleExp_def]
        ring
      exact congrArg (qTheta _) harg
    rw [heq]
    exact (differentiable_qTheta_exp hnegq_lt).comp
      (((differentiable_id.add_const _).add_const _).div_const _)
  have hD0 : D 0 ≠ 0 := by
    have hz0 : |(0 : ℂ).im| < legendreK (complementaryModulus k) := by simpa using hK'_pos
    simpa [D, halfAngleExp_zero] using
      qTheta_halfNome_ne_zero_of_abs hk0 hk1 hnegq_norm (-1) (by simp) hz0
  obtain ⟨hu₀_zero, hDu₀_ne⟩ :=
    deriv_qTheta_halfNome_ne_zero hk0 hk1 hnegq_lt hnegq_ne (neg_one_mul _)
      (by simpa only [neg_one_mul] using hD_diff)
  simp only [neg_one_mul] at hu₀_zero hDu₀_ne
  have hNu₀_zero_and_deriv : N u₀ = 0 ∧ deriv N u₀ = 0 := by
    let B : ℂ → ℂ := fun w ↦
      (jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * jacobiQTheta2 k w -
        (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) * jacobiQTheta4 k w
    have hB_diff : Differentiable ℂ B :=
      ((differentiable_jacobiQTheta2 hk0 hk1).const_mul _).sub
        ((differentiable_jacobiQTheta4 hk0 hk1).const_mul _)
    have hB0 : B 0 = 0 := by
      simp only [B]; field_simp [jacobiQTheta3_zero_ne_zero hk0 hk1]; ring
    have hB_even : ∀ w : ℂ, B (-w) = B w := fun w ↦ by
      simp only [B, jacobiQTheta2_neg, jacobiQTheta4_neg hk0 hk1]
    have hF_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ)))) 0 := by
      fun_prop
    refine shift_eq_zero_and_deriv_zero hN_diff hB_diff hB0 hB_even hF_diff fun w ↦ ?_
    have hrew : u₀ + w = w + Complex.I * (legendreK (complementaryModulus k) : ℂ) := by
      simp only [u₀]; ring
    dsimp only [N, B]
    rw [hrew, jacobiQTheta3_add_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta1_add_I_mul_legendreK_compl hk0 hk1,
      ellipticModulus_eq_sqrt_nome_mul_qTheta_sq hk0 hk1]
    have hr2_ne := jacobiQTheta2_zero_ne_zero hk0 hk1
    have hr3_ne := jacobiQTheta3_zero_ne_zero hk0 hk1
    have hr_ne : (√(ellipticNome k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
    have hI2 : Complex.I * ((√(ellipticNome k) : ℂ) *
          (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2) *
          (jacobiQTheta3 k 0 / jacobiQTheta2 k 0) *
          (Complex.I * (√(ellipticNome k) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) *
            jacobiQTheta4 k w) =
        Complex.I ^ 2 * ((√(ellipticNome k) : ℂ) * (√(ellipticNome k) : ℂ)⁻¹) *
          ((jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2 *
            (jacobiQTheta3 k 0 / jacobiQTheta2 k 0)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) *
          jacobiQTheta4 k w := by ring
    rw [hI2, Complex.I_sq, mul_inv_cancel₀ hr_ne]
    field_simp [hr2_ne, hr3_ne]; ring
  have hD_zeros : ∀ w : ℂ, D w = 0 → ∃ n m : ℤ, w = u₀ + (n : ℂ) * P₁ + (m : ℂ) * P₂ := by
    intro w hw
    by_contra hnot
    refine qTheta_ne_zero hnegq_lt (fun n hn ↦ ?_) hw
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hq_exp : (ellipticNome k : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
          (legendreK k : ℂ)) := by rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
    have hrw_exp : -halfNomeC k * halfAngleExp k w =
        Complex.exp (Real.pi * Complex.I +
          (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) +
            Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ)))) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add, ← halfNomeC_def,
        ← halfAngleExp_def]
      ring
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : (-(ellipticNome k : ℂ)) ^ (m + m) =
          Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
            (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
        rw [show (m + m : ℤ) = (2 : ℤ) * m by ring, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two,
          hq_exp, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      rw [hrw_exp, hpow] at hn
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hn
      have hmul := congr_arg (fun x : ℂ ↦ x * (2 * (legendreK k : ℂ)) / Real.pi) hj
      field_simp [hK, hpi] at hmul
      have hmulI := congr_arg (Complex.I * ·) hmul
      ring_nf at hmulI
      simp only [Complex.I_sq] at hmulI
      have hw_eq : w = u₀ + ((j - m : ℤ) : ℂ) * P₁ + ((2 * m - 1 : ℤ) : ℂ) * P₂ := by
        dsimp only [u₀, P₁, P₂]; push_cast
        linear_combination -hmulI
      exact hnot ⟨j - m, 2 * m - 1, hw_eq⟩
    · have hpow : (-(ellipticNome k : ℂ)) ^ (2 * m + 1) =
          Complex.exp (Real.pi * Complex.I +
            (-(2 * (m : ℂ) + 1) * (Real.pi : ℂ) *
              (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ))) := by
        rw [zpow_add₀ hnegq_ne, zpow_one, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two,
          Complex.exp_add, Complex.exp_pi_mul_I, hq_exp, ← Complex.exp_int_mul,
          ← Complex.exp_int_mul]
        have harg : -(2 * (m : ℂ) + 1) * (Real.pi : ℂ) *
              (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ) =
            (2 : ℤ) * (m : ℂ) * (-(Real.pi : ℂ) *
                (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) +
              (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
          push_cast; ring
        rw [harg, Complex.exp_add]
        push_cast; ring_nf
      rw [hrw_exp, hpow] at hn
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hn
      have hmul := congr_arg (fun x : ℂ ↦ x * (2 * (legendreK k : ℂ)) / Real.pi) hj
      field_simp [hK, hpi] at hmul
      have hmulI := congr_arg (Complex.I * ·) hmul
      ring_nf at hmulI
      simp only [Complex.I_sq] at hmulI
      have hw_eq : w = u₀ + ((j - m : ℤ) : ℂ) * P₁ + ((2 * m : ℤ) : ℂ) * P₂ := by
        dsimp only [u₀, P₁, P₂]; push_cast
        linear_combination -hmulI
      exact hnot ⟨j - m, 2 * m, hw_eq⟩
  have hD_per₁_val : ∀ w : ℂ, D (w + P₁) = D w := fun w ↦ by
    dsimp only [D, P₁]; rw [halfAngleExp_add_four_mul_legendreK hk0 hk1]
  have hN_per₁_val : ∀ w : ℂ, N (w + P₁) = N w := fun w ↦ by
    dsimp only [N, P₁]
    rw [show w + 4 * (legendreK k : ℂ) =
        (w + 2 * (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) by ring,
      jacobiQTheta3_add_two_mul_legendreK hk0 hk1, jacobiQTheta3_add_two_mul_legendreK hk0 hk1,
      jacobiQTheta1_add_two_mul_legendreK hk0 hk1, jacobiQTheta1_add_two_mul_legendreK hk0 hk1]
    ring
  have hD_per₂_val : ∀ w : ℂ, D (w + P₂) = (halfNomeC k * halfAngleExp k w)⁻¹ * D w := fun w ↦ by
    dsimp only [D, P₂]
    have hv : -halfNomeC k * halfAngleExp k
          (w + (2 * (legendreK k : ℂ) + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ))) =
        -(ellipticNome k : ℂ) * (-halfNomeC k * halfAngleExp k w) := by
      rw [show w + (2 * (legendreK k : ℂ) +
            2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
          (w + 2 * (legendreK k : ℂ)) +
            2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
        halfAngleExp_add_two_mul_I_mul_legendreK_compl,
        halfAngleExp_add_two_mul_legendreK hk0 hk1]
      ring
    rw [hv, qTheta_mul_left hnegq_lt hnegq_ne
      (mul_ne_zero (neg_ne_zero.2 (halfNomeC_ne_zero k)) (halfAngleExp_ne_zero k w))]
    simp [inv_neg]
  have hN_per₂_val : ∀ w : ℂ,
      N (w + P₂) = ((ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹) * N w := fun w ↦ by
    dsimp only [N, P₂]
    rw [show w + (2 * (legendreK k : ℂ) +
          2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
        (w + 2 * (legendreK k : ℂ)) +
          2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
      jacobiQTheta3_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta1_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      exp_neg_I_pi_div_K_eq, halfAngleExp_add_two_mul_legendreK hk0 hk1,
      jacobiQTheta3_add_two_mul_legendreK hk0 hk1, jacobiQTheta1_add_two_mul_legendreK hk0 hk1]
    simp only [neg_sq]; ring
  have hconst := quot_sq_eq_const_of_periods hN_diff hD_diff hD0
    (P₁ := P₁) (P₂ := P₂)
    (by dsimp only [P₁]; norm_cast; positivity)
    (by dsimp only [P₁]; norm_cast)
    (by
      dsimp only [P₂]
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        add_zero, mul_one]
      positivity)
    hu₀_zero hDu₀_ne hNu₀_zero_and_deriv.1 hNu₀_zero_and_deriv.2
    hD_zeros
    (fun w _ ↦ by rw [hN_per₁_val, hD_per₁_val])
    (fun w _ ↦ by
      have hμ_ne : (ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne'))
          (inv_ne_zero (pow_ne_zero 2 (halfAngleExp_ne_zero k w)))
      have hD2 : ((halfNomeC k * halfAngleExp k w)⁻¹) ^ 2 =
          (ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹ := by
        rw [inv_pow, mul_pow, halfNomeC_sq, mul_inv_rev, mul_comm]
      rw [hN_per₂_val, hD_per₂_val, mul_pow, hD2, mul_div_mul_left _ _ hμ_ne])
    (fun w ↦ by rw [hD_per₁_val])
    (fun w ↦ by
      rw [hD_per₂_val, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left (inv_ne_zero (mul_ne_zero (halfNomeC_ne_zero k)
        (halfAngleExp_ne_zero k w))), fun h ↦ Or.inr h⟩)
  have hDz_ne : D z ≠ 0 := by
    simpa [D] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hnegq_norm (-1) (by simp) hz
  have hDp_ne : qTheta (-(ellipticNome k : ℂ)) (halfNomeC k * halfAngleExp k z) ≠ 0 := by
    simpa [D] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hnegq_norm 1 (by simp) hz
  have h0_eq : N 0 / D 0 ^ 2 = 1 := by
    have h4_0 : jacobiQTheta4 k 0 = D 0 ^ 2 := by
      have hneg := jacobiQTheta4_eq_mul_qTheta k hnegq_lt (neg_sq _) 0
      rw [halfAngleExp_zero, mul_one, mul_one, qTheta_neg_q_r_eq hk0 hk1] at hneg
      rw [← hneg]; dsimp only [D]; rw [halfAngleExp_zero, mul_one, sq]
    have hN0_eq : N 0 = jacobiQTheta4 k 0 := by
      simp [N, jacobiQTheta1_zero, div_mul_cancel₀ _ (jacobiQTheta3_zero_ne_zero hk0 hk1)]
    rw [hN0_eq, h4_0, div_self (pow_ne_zero 2 hD0)]
  have hz_eq := hconst z hDz_ne
  rw [h0_eq, div_eq_one_iff_eq (pow_ne_zero 2 hDz_ne)] at hz_eq
  have h4_z : jacobiQTheta4 k z =
      qTheta (-(ellipticNome k : ℂ)) (halfNomeC k * halfAngleExp k z) * D z := by
    have h := jacobiQTheta4_eq_mul_qTheta k hnegq_lt (neg_sq _) z
    simpa [D, neg_mul] using h.symm
  have hF_eq : complexJacobiDn k z + Complex.I * (k : ℂ) * complexJacobiSn k z =
      D z / qTheta (-(ellipticNome k : ℂ)) (halfNomeC k * halfAngleExp k z) := by
    rw [complexJacobiDn_eq_jacobiQTheta hk0 hk1, complexJacobiSn_eq_jacobiQTheta hk0 hk1]
    have hlhs : (jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * (jacobiQTheta3 k z / jacobiQTheta4 k z) +
        Complex.I * (k : ℂ) *
          ((jacobiQTheta3 k 0 / jacobiQTheta2 k 0) * (jacobiQTheta1 k z / jacobiQTheta4 k z)) =
        N z / jacobiQTheta4 k z := by dsimp only [N]; ring
    rw [hlhs, hz_eq, h4_z]
    field_simp [hDp_ne, hDz_ne]
  have hrew1 : (fun m : ℕ ↦
      (1 + (-1 : ℂ) ^ (m + 1) * ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
        (halfAngleExp k z)⁻¹) *
      (1 - (-1 : ℂ) ^ (m + 1) * ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
        halfAngleExp k z)) =
      fun m : ℕ ↦ (1 - (-(ellipticNome k : ℂ)) ^ m * (halfNomeC k * (halfAngleExp k z)⁻¹)) *
        (1 - (-(ellipticNome k : ℂ)) ^ m * (-halfNomeC k * halfAngleExp k z)) := by
    ext m
    rw [ellipticNome_rpow_half_add_eq, pow_succ, ← neg_one_mul (ellipticNome k : ℂ), mul_pow]
    ring
  have hrew2 : (fun m : ℕ ↦
      (1 - (-1 : ℂ) ^ (m + 1) * ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
        (halfAngleExp k z)⁻¹) *
      (1 + (-1 : ℂ) ^ (m + 1) * ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
        halfAngleExp k z)) =
      fun m : ℕ ↦ (1 - (-(ellipticNome k : ℂ)) ^ m * (-halfNomeC k * (halfAngleExp k z)⁻¹)) *
        (1 - (-(ellipticNome k : ℂ)) ^ m * (halfNomeC k * halfAngleExp k z)) := by
    ext m
    rw [ellipticNome_rpow_half_add_eq, pow_succ, ← neg_one_mul (ellipticNome k : ℂ), mul_pow]
    ring
  have hprod_num := hasProd_linear_pair_eq_qTheta (a := -halfNomeC k) (b := halfNomeC k)
    (v := halfAngleExp k z) hnegq_lt (neg_ne_zero.2 (halfNomeC_ne_zero k))
    (by rw [neg_mul, ← sq, halfNomeC_sq])
  have hprod_den := hasProd_linear_pair_eq_qTheta (a := halfNomeC k) (b := -halfNomeC k)
    (v := halfAngleExp k z) hnegq_lt (halfNomeC_ne_zero k)
    (by rw [mul_neg, ← sq, halfNomeC_sq])
  rw [← hrew1] at hprod_num
  rw [← hrew2] at hprod_den
  have hprod := hprod_num.div₀ hprod_den hDp_ne
  dsimp only [D] at hF_eq
  rw [halfAngleExp_def] at hF_eq hprod
  rwa [hF_eq]

/-- **Jacobi's infinite product** for `dn(z, k) + i k sn(z, k)` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` (`0 < k < 1`). -/
theorem complexJacobiDn_add_I_mul_sn_eq_tprod {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k z + Complex.I * (k : ℂ) * complexJacobiSn k z =
      ∏' m : ℕ,
        let qpow : ℂ := ((ellipticNome k ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ)
        let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))
        ((1 + (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 - (-1 : ℂ) ^ (m + 1) * qpow * v)) /
        ((1 - (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 + (-1 : ℂ) ^ (m + 1) * qpow * v)) :=
  (hasProd_complexJacobiDn_add_I_mul_sn hk0 hk1 hz).tprod_eq.symm

/-- **Greenhill's infinite product** (`HasProd` form) for `(dn(z, k) - k cn(z, k)) / k'` on the
open horizontal strip `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` (`0 < k < 1`). -/
theorem hasProd_complexJacobiDn_sub_cn_div {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasProd (fun n : ℕ ↦
      let qpow : ℂ := ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ)
      let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))
      ((1 - qpow * v⁻¹) * (1 - qpow * v)) / ((1 + qpow * v⁻¹) * (1 + qpow * v)))
      ((complexJacobiDn k z - (k : ℂ) * complexJacobiCn k z) / (complementaryModulus k : ℂ)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'_pos : 0 < complementaryModulus k := complementaryModulus_pos hk
  have hk'_ne : (complementaryModulus k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk'_pos.ne'
  have hK_pos : 0 < legendreK k := legendreK_pos hk
  have hK'_pos : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK_pos.ne'
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hq_norm : ‖(ellipticNome k : ℂ)‖ = ellipticNome k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hq_lt : ‖(ellipticNome k : ℂ)‖ < 1 := by rw [hq_norm]; exact hq1
  have hq_ne : (ellipticNome k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
  let N : ℂ → ℂ := fun w ↦
    ((jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * jacobiQTheta3 k w -
      (k : ℂ) * (jacobiQTheta4 k 0 / jacobiQTheta2 k 0) * jacobiQTheta2 k w) /
      (complementaryModulus k : ℂ)
  let D : ℂ → ℂ := fun w ↦ qTheta (ellipticNome k : ℂ) (halfNomeC k * halfAngleExp k w)
  let u₀ : ℂ := Complex.I * (legendreK (complementaryModulus k) : ℂ)
  let P₁ : ℂ := 4 * (legendreK k : ℂ)
  let P₂ : ℂ := 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)
  have hN_diff : Differentiable ℂ N :=
    (((differentiable_jacobiQTheta3 hk0 hk1).const_mul _).sub
      ((differentiable_jacobiQTheta2 hk0 hk1).const_mul _)).div_const _
  have hD_diff : Differentiable ℂ D := by
    have heq : D = fun w : ℂ ↦ qTheta (ellipticNome k : ℂ) (Complex.exp (2 * Real.pi * Complex.I *
        ((w + u₀) / (4 * (legendreK k : ℂ))))) := funext fun w ↦ by
      dsimp only [D, u₀]
      have harg : halfNomeC k * halfAngleExp k w = Complex.exp (2 * Real.pi * Complex.I *
          ((w + Complex.I * (legendreK (complementaryModulus k) : ℂ)) /
            (4 * (legendreK k : ℂ)))) := by
        rw [halfNomeC_def, halfAngleExp_def, ← Complex.exp_add]
        congr 1; field_simp [hK]; ring_nf; rw [Complex.I_sq]; ring
      exact congrArg (qTheta _) harg
    rw [heq]
    exact (differentiable_qTheta_exp hq_lt).comp ((differentiable_id.add_const _).div_const _)
  have hD0 : D 0 ≠ 0 := by
    have hz0 : |(0 : ℂ).im| < legendreK (complementaryModulus k) := by simpa using hK'_pos
    simpa [D, halfAngleExp_zero] using
      qTheta_halfNome_ne_zero_of_abs hk0 hk1 hq_norm 1 (by simp) hz0
  obtain ⟨hu₀_zero, hDu₀_ne⟩ :=
    deriv_qTheta_halfNome_ne_zero hk0 hk1 hq_lt hq_ne (one_mul _)
      (by simpa only [one_mul] using hD_diff)
  simp only [one_mul] at hu₀_zero hDu₀_ne
  have hNu₀_zero_and_deriv : N u₀ = 0 ∧ deriv N u₀ = 0 := by
    let B : ℂ → ℂ := fun w ↦
      (jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * jacobiQTheta2 k w -
        (jacobiQTheta4 k 0 * jacobiQTheta2 k 0 / jacobiQTheta3 k 0 ^ 2) * jacobiQTheta3 k w
    have hB_diff : Differentiable ℂ B :=
      ((differentiable_jacobiQTheta2 hk0 hk1).const_mul _).sub
        ((differentiable_jacobiQTheta3 hk0 hk1).const_mul _)
    have hB0 : B 0 = 0 := by
      simp only [B]; field_simp [jacobiQTheta3_zero_ne_zero hk0 hk1]; ring
    have hB_even : ∀ w : ℂ, B (-w) = B w := fun w ↦ by
      simp only [B, jacobiQTheta2_neg, jacobiQTheta3_neg hk0 hk1]
    have hF_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) /
          (complementaryModulus k : ℂ)) 0 := by fun_prop
    refine shift_eq_zero_and_deriv_zero hN_diff hB_diff hB0 hB_even hF_diff fun w ↦ ?_
    have hrew : u₀ + w = w + Complex.I * (legendreK (complementaryModulus k) : ℂ) := by
      simp only [u₀]; ring
    dsimp only [N, B]
    rw [hrew, jacobiQTheta3_add_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta2_add_I_mul_legendreK_compl hk0 hk1,
      ellipticModulus_eq_sqrt_nome_mul_qTheta_sq hk0 hk1]
    have hr2_ne := jacobiQTheta2_zero_ne_zero hk0 hk1
    have hr3_ne := jacobiQTheta3_zero_ne_zero hk0 hk1
    have hr_ne : (√(ellipticNome k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
    have hterm : (√(ellipticNome k) : ℂ) * (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2 *
          (jacobiQTheta4 k 0 / jacobiQTheta2 k 0) *
          ((√(ellipticNome k) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) *
            jacobiQTheta3 k w) =
        ((√(ellipticNome k) : ℂ) * (√(ellipticNome k) : ℂ)⁻¹) *
          ((jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2 *
            (jacobiQTheta4 k 0 / jacobiQTheta2 k 0)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) *
          jacobiQTheta3 k w := by ring
    rw [hterm, mul_inv_cancel₀ hr_ne]
    field_simp [hr2_ne, hr3_ne, hk'_ne]
  have hD_zeros : ∀ w : ℂ, D w = 0 → ∃ n m : ℤ, w = u₀ + (n : ℂ) * P₁ + (m : ℂ) * P₂ := by
    intro w hw
    by_contra hnot
    refine qTheta_ne_zero hq_lt (fun n hn ↦ ?_) hw
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hq_exp : (ellipticNome k : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
          (legendreK k : ℂ)) := by rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
    have hrw_exp : halfNomeC k * halfAngleExp k w =
        Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
            (2 * (legendreK k : ℂ)) +
          Complex.I * (Real.pi : ℂ) * w / (2 * (legendreK k : ℂ))) := by
      rw [Complex.exp_add, ← halfNomeC_def, ← halfAngleExp_def]
    have hpow : (ellipticNome k : ℂ) ^ n =
        Complex.exp (-((n : ℂ) * (Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
          (legendreK k : ℂ))) := by
      rw [hq_exp, ← Complex.exp_int_mul]; congr 1; ring
    rw [hrw_exp, hpow] at hn
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hn
    have hmul := congr_arg (fun x : ℂ ↦ x * (2 * (legendreK k : ℂ)) / Real.pi) hj
    field_simp [hK, hpi] at hmul
    have hmulI := congr_arg (Complex.I * ·) hmul
    ring_nf at hmulI
    simp only [Complex.I_sq] at hmulI
    have hw_eq : w = u₀ + (j : ℂ) * P₁ + ((n - 1 : ℤ) : ℂ) * P₂ := by
      dsimp only [u₀, P₁, P₂]; push_cast
      linear_combination -hmulI
    exact hnot ⟨j, n - 1, hw_eq⟩
  have hD_per₁_val : ∀ w : ℂ, D (w + P₁) = D w := fun w ↦ by
    dsimp only [D, P₁]; rw [halfAngleExp_add_four_mul_legendreK hk0 hk1]
  have hN_per₁_val : ∀ w : ℂ, N (w + P₁) = N w := fun w ↦ by
    dsimp only [N, P₁]
    rw [show w + 4 * (legendreK k : ℂ) =
        (w + 2 * (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) by ring,
      jacobiQTheta3_add_two_mul_legendreK hk0 hk1, jacobiQTheta3_add_two_mul_legendreK hk0 hk1,
      jacobiQTheta2_add_two_mul_legendreK hk0 hk1, jacobiQTheta2_add_two_mul_legendreK hk0 hk1]
    ring
  have hD_per₂_val : ∀ w : ℂ, D (w + P₂) = -(halfNomeC k * halfAngleExp k w)⁻¹ * D w := fun w ↦ by
    dsimp only [D, P₂]
    rw [halfAngleExp_add_two_mul_I_mul_legendreK_compl, ← mul_assoc,
      mul_comm (halfNomeC k) (ellipticNome k : ℂ), mul_assoc,
      qTheta_mul_left hq_lt hq_ne
        (mul_ne_zero (halfNomeC_ne_zero k) (halfAngleExp_ne_zero k w))]
  have hN_per₂_val : ∀ w : ℂ,
      N (w + P₂) = ((ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹) * N w := fun w ↦ by
    dsimp only [N, P₂]
    rw [jacobiQTheta3_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta2_add_two_mul_I_mul_legendreK_compl hk0 hk1, exp_neg_I_pi_div_K_eq]
    ring
  have hconst := quot_sq_eq_const_of_periods hN_diff hD_diff hD0
    (P₁ := P₁) (P₂ := P₂)
    (by dsimp only [P₁]; norm_cast; positivity)
    (by dsimp only [P₁]; norm_cast)
    (by
      dsimp only [P₂]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      positivity)
    hu₀_zero hDu₀_ne hNu₀_zero_and_deriv.1 hNu₀_zero_and_deriv.2
    hD_zeros
    (fun w _ ↦ by rw [hN_per₁_val, hD_per₁_val])
    (fun w _ ↦ by
      have hμ_ne : (ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne'))
          (inv_ne_zero (pow_ne_zero 2 (halfAngleExp_ne_zero k w)))
      have hD2 : (-(halfNomeC k * halfAngleExp k w)⁻¹) ^ 2 =
          (ellipticNome k : ℂ)⁻¹ * (halfAngleExp k w ^ 2)⁻¹ := by
        rw [neg_sq, inv_pow, mul_pow, halfNomeC_sq, mul_inv_rev, mul_comm]
      rw [hN_per₂_val, hD_per₂_val, mul_pow, hD2, mul_div_mul_left _ _ hμ_ne])
    (fun w ↦ by rw [hD_per₁_val])
    (fun w ↦ by
      rw [hD_per₂_val, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (halfNomeC_ne_zero k)
        (halfAngleExp_ne_zero k w)))), fun h ↦ Or.inr h⟩)
  have hDz_ne : D z ≠ 0 := by
    simpa [D] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hq_norm 1 (by simp) hz
  have hDm_ne : qTheta (ellipticNome k : ℂ) (-halfNomeC k * halfAngleExp k z) ≠ 0 := by
    simpa [D] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hq_norm (-1) (by simp) hz
  have hDz_2K_ne : D (2 * (legendreK k : ℂ)) ≠ 0 := by
    have hz2K : |(2 * (legendreK k : ℂ)).im| < legendreK (complementaryModulus k) := by
      simpa using hK'_pos
    simpa [D] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hq_norm 1 (by simp) hz2K
  have hF_rel : ∀ w : ℂ, jacobiQTheta4 k w ≠ 0 → D w ≠ 0 →
      (complexJacobiDn k w - (k : ℂ) * complexJacobiCn k w) / (complementaryModulus k : ℂ) =
        N w / jacobiQTheta4 k w := fun w _ _ ↦ by
    rw [complexJacobiDn_eq_jacobiQTheta hk0 hk1, complexJacobiCn_eq_jacobiQTheta hk0 hk1]
    dsimp only [N]; ring
  have hC_sq : (N 0 / D 0 ^ 2) ^ 2 = 1 := by
    have h4_0 : jacobiQTheta4 k 0 = D 0 * qTheta (ellipticNome k : ℂ) (-halfNomeC k) := by
      have h := jacobiQTheta4_eq_mul_qTheta k hq_lt rfl 0
      simpa [D, halfAngleExp_zero, neg_mul] using h.symm
    have h4_2K : jacobiQTheta4 k (2 * (legendreK k : ℂ)) =
        D (2 * (legendreK k : ℂ)) * qTheta (ellipticNome k : ℂ) (halfNomeC k) := by
      have h := jacobiQTheta4_eq_mul_qTheta k hq_lt rfl (2 * (legendreK k : ℂ))
      have hexp : halfAngleExp k (2 * (legendreK k : ℂ)) = -1 := by
        rw [show (2 * (legendreK k : ℂ)) = 0 + 2 * (legendreK k : ℂ) by ring,
          halfAngleExp_add_two_mul_legendreK hk0 hk1, halfAngleExp_zero]
      simp only [D, hexp, mul_neg_one, neg_neg] at h ⊢
      exact h.symm
    have hD_2K_eq : D (2 * (legendreK k : ℂ)) = qTheta (ellipticNome k : ℂ) (-halfNomeC k) := by
      have hexp : halfAngleExp k (2 * (legendreK k : ℂ)) = -1 := by
        rw [show (2 * (legendreK k : ℂ)) = 0 + 2 * (legendreK k : ℂ) by ring,
          halfAngleExp_add_two_mul_legendreK hk0 hk1, halfAngleExp_zero]
      simp [D, hexp]
    have hD0_eq : D 0 = qTheta (ellipticNome k : ℂ) (halfNomeC k) := by
      simp [D, halfAngleExp_zero]
    have h0_prod : (N 0 / jacobiQTheta4 k 0) * (N (2 * (legendreK k : ℂ)) /
        jacobiQTheta4 k (2 * (legendreK k : ℂ))) = 1 := by
      have h4_0_ne : jacobiQTheta4 k 0 ≠ 0 := jacobiQTheta4_zero_ne_zero hk0 hk1
      have h4_2K_ne : jacobiQTheta4 k (2 * (legendreK k : ℂ)) ≠ 0 := by
        refine jacobiQTheta4_ne_zero_of_abs_im_lt hk0 hk1 ?_; simpa using hK'_pos
      rw [← hF_rel 0 h4_0_ne hD0, ← hF_rel (2 * (legendreK k : ℂ)) h4_2K_ne hDz_2K_ne,
        show (2 * (legendreK k : ℂ)) = 0 + 2 * (legendreK k : ℂ) by ring,
        complexJacobiDn_add_two_mul_legendreK, complexJacobiCn_add_two_mul_legendreK hk]
      simp only [complexJacobiDn_zero, complexJacobiCn_zero]
      have hk'2 : (complementaryModulus k : ℂ) ^ 2 = 1 - (k : ℂ) ^ 2 := by
        norm_cast; exact complementaryModulus_sq hk.le
      field_simp [hk'_ne]; linear_combination -hk'2
    have h2K_const := hconst (2 * (legendreK k : ℂ)) hDz_2K_ne
    have hD0m_ne : qTheta (ellipticNome k : ℂ) (-halfNomeC k) ≠ 0 := by rwa [← hD_2K_eq]
    have hN0_eq : N 0 = (N 0 / D 0 ^ 2) * D 0 ^ 2 := by field_simp [hD0]
    have hN2K_eq : N (2 * (legendreK k : ℂ)) = (N 0 / D 0 ^ 2) * D (2 * (legendreK k : ℂ)) ^ 2 := by
      rw [← h2K_const]; field_simp [hDz_2K_ne]
    rw [hN0_eq, hN2K_eq, h4_0, h4_2K, hD_2K_eq, ← hD0_eq] at h0_prod
    have hsimp : ((N 0 / D 0 ^ 2) * D 0 ^ 2 / (D 0 * qTheta (ellipticNome k : ℂ) (-halfNomeC k))) *
        ((N 0 / D 0 ^ 2) * qTheta (ellipticNome k : ℂ) (-halfNomeC k) ^ 2 /
          (qTheta (ellipticNome k : ℂ) (-halfNomeC k) * D 0)) = (N 0 / D 0 ^ 2) ^ 2 := by
      field_simp [hD0, hD0m_ne]
    rwa [hsimp] at h0_prod
  have hC_pos : 0 < (N 0 / D 0 ^ 2).re ∧ (N 0 / D 0 ^ 2).im = 0 := by
    have h4_0 : jacobiQTheta4 k 0 = D 0 * qTheta (ellipticNome k : ℂ) (-halfNomeC k) := by
      have h := jacobiQTheta4_eq_mul_qTheta k hq_lt rfl 0
      simpa [D, halfAngleExp_zero, neg_mul] using h.symm
    have hC_rew : N 0 / D 0 ^ 2 =
        ((1 - (k : ℂ)) / (complementaryModulus k : ℂ)) *
          (qTheta (ellipticNome k : ℂ) (-halfNomeC k) / D 0) := by
      have h4_0_ne : jacobiQTheta4 k 0 ≠ 0 := jacobiQTheta4_zero_ne_zero hk0 hk1
      have hF0 := hF_rel 0 h4_0_ne hD0
      simp only [complexJacobiDn_zero, complexJacobiCn_zero, mul_one] at hF0
      have hN0_eq : N 0 =
          ((1 - (k : ℂ)) / (complementaryModulus k : ℂ)) * jacobiQTheta4 k 0 := by
        rw [hF0]; field_simp [h4_0_ne]
      rw [hN0_eq, h4_0]
      field_simp [hD0]
    have hq_real_lt : ‖ellipticNome k‖ < 1 := by
      rw [Real.norm_of_nonneg hq0.le]; exact hq1
    have hr_real : √(ellipticNome k) ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
    have hsqrt_inv : ellipticNome k * (√(ellipticNome k))⁻¹ = √(ellipticNome k) := by
      calc ellipticNome k * (√(ellipticNome k))⁻¹
          = √(ellipticNome k) * √(ellipticNome k) * (√(ellipticNome k))⁻¹ := by
            rw [Real.mul_self_sqrt hq0.le]
        _ = √(ellipticNome k) := by field_simp [hr_real]
    have hprod_pos : ∀ s_sign : ℝ, s_sign = 1 ∨ s_sign = -1 →
        ∃ r : ℝ, 0 < r ∧ qTheta (ellipticNome k : ℂ) ((s_sign : ℂ) * halfNomeC k) = (r : ℂ) := by
      intro s_sign hs
      have hqR : qTheta (ellipticNome k) (s_sign * √(ellipticNome k)) =
          (∏' n : ℕ, (1 - (ellipticNome k) ^ n * (s_sign * √(ellipticNome k)))) ^ 2 := by
        have hshift : (∏' n : ℕ, (1 - (ellipticNome k) ^ n * (s_sign * √(ellipticNome k)))) =
            ∏' n : ℕ, (1 - (ellipticNome k) ^ (n + 1) * (s_sign * √(ellipticNome k))⁻¹) := by
          refine tprod_congr fun n ↦ ?_
          rw [pow_succ, mul_assoc]
          rcases hs with rfl | rfl
          · simp only [one_mul, hsqrt_inv]
          · simp only [one_mul, neg_mul, inv_neg, mul_neg, hsqrt_inv]
        have hsplit : (∏' n : ℕ, (1 - (ellipticNome k) ^ n * (s_sign * √(ellipticNome k)))) =
            (1 - s_sign * √(ellipticNome k)) *
              ∏' n : ℕ, (1 - (ellipticNome k) ^ (n + 1) * (s_sign * √(ellipticNome k))) := by
          simpa [pow_zero, one_mul] using
            _root_.tprod_eq_zero_mul'
              (f := fun n ↦ 1 - (ellipticNome k) ^ n * (s_sign * √(ellipticNome k)))
              (multipliable_one_sub_pow_mul hq_real_lt _)
        rw [qTheta_eq_mul_tprod_mul_tprod hq_real_lt, sq, hsplit, ← hshift, hsplit]
        ring
      have hc_eq : qTheta (ellipticNome k : ℂ) ((s_sign : ℂ) * halfNomeC k) =
          ((qTheta (ellipticNome k) (s_sign * √(ellipticNome k)) : ℝ) : ℂ) := by
        have hmR : Multipliable fun n : ℕ ↦
            (1 - (ellipticNome k) ^ (n + 1) * (s_sign * √(ellipticNome k))) *
            (1 - (ellipticNome k) ^ (n + 1) * (s_sign * √(ellipticNome k))⁻¹) :=
          multipliable_qTheta hq_real_lt _
        rw [qTheta_def, qTheta_def, Complex.ofReal_mul, ofReal_tprod_eq hmR,
          halfNomeC_eq_sqrt_ellipticNome]
        congr 1
        · push_cast; rfl
        · refine tprod_congr fun n ↦ ?_; push_cast; rfl
      have hne_c : qTheta (ellipticNome k : ℂ) ((s_sign : ℂ) * halfNomeC k) ≠ 0 := by
        have hz0 : |(0 : ℂ).im| < legendreK (complementaryModulus k) := by simpa using hK'_pos
        have hs_norm : ‖(s_sign : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
        simpa [halfAngleExp_zero] using qTheta_halfNome_ne_zero_of_abs hk0 hk1 hq_norm
          (s_sign : ℂ) hs_norm hz0
      have hr_ne : qTheta (ellipticNome k) (s_sign * √(ellipticNome k)) ≠ 0 := by
        intro h0; rw [h0, Complex.ofReal_zero] at hc_eq; exact hne_c hc_eq
      have hr_pos : 0 < qTheta (ellipticNome k) (s_sign * √(ellipticNome k)) := by
        rw [hqR] at hr_ne ⊢
        exact sq_pos_of_ne_zero (fun h0 ↦ hr_ne (by simp [h0]))
      exact ⟨_, hr_pos, hc_eq⟩
    obtain ⟨rp, hrp_pos, hrp⟩ := hprod_pos 1 (Or.inl rfl)
    obtain ⟨rm, hrm_pos, hrm⟩ := hprod_pos (-1) (Or.inr rfl)
    have hD0_eq' : D 0 = (rp : ℂ) := by simpa [D, halfAngleExp_zero] using hrp
    have hDm0_eq' : qTheta (ellipticNome k : ℂ) (-halfNomeC k) = (rm : ℂ) := by simpa using hrm
    rw [hC_rew, hD0_eq', hDm0_eq']
    norm_cast
    exact ⟨mul_pos (div_pos (by linarith) hk'_pos) (div_pos hrm_pos hrp_pos), rfl⟩
  have hC_one : N 0 / D 0 ^ 2 = 1 := by
    have hfac : (N 0 / D 0 ^ 2 - 1) * (N 0 / D 0 ^ 2 + 1) = 0 := by linear_combination hC_sq
    have hplus : N 0 / D 0 ^ 2 + 1 ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [hC_pos.1]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hplus)
  have hz_eq := hconst z hDz_ne
  rw [hC_one, div_eq_one_iff_eq (pow_ne_zero 2 hDz_ne)] at hz_eq
  have h4_z : jacobiQTheta4 k z =
      D z * qTheta (ellipticNome k : ℂ) (-halfNomeC k * halfAngleExp k z) := by
    have h := jacobiQTheta4_eq_mul_qTheta k hq_lt rfl z
    simpa [D, neg_mul] using h.symm
  have h4z_ne : jacobiQTheta4 k z ≠ 0 := jacobiQTheta4_ne_zero_of_abs_im_lt hk0 hk1 hz
  have hF_eq : (complexJacobiDn k z - (k : ℂ) * complexJacobiCn k z) /
        (complementaryModulus k : ℂ) =
      D z / qTheta (ellipticNome k : ℂ) (-halfNomeC k * halfAngleExp k z) := by
    rw [hF_rel z h4z_ne hDz_ne, hz_eq, h4_z]
    field_simp [hDz_ne, hDm_ne]
  have hrew1 : (fun n : ℕ ↦
      (1 - ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * (halfAngleExp k z)⁻¹) *
      (1 - ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * halfAngleExp k z)) =
      fun n : ℕ ↦ (1 - (ellipticNome k : ℂ) ^ n * (halfNomeC k * (halfAngleExp k z)⁻¹)) *
        (1 - (ellipticNome k : ℂ) ^ n * (halfNomeC k * halfAngleExp k z)) := by
    ext n; rw [ellipticNome_rpow_half_add_eq]; ring
  have hrew2 : (fun n : ℕ ↦
      (1 + ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * (halfAngleExp k z)⁻¹) *
      (1 + ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * halfAngleExp k z)) =
      fun n : ℕ ↦ (1 - (ellipticNome k : ℂ) ^ n * (-halfNomeC k * (halfAngleExp k z)⁻¹)) *
        (1 - (ellipticNome k : ℂ) ^ n * (-halfNomeC k * halfAngleExp k z)) := by
    ext n; rw [ellipticNome_rpow_half_add_eq]; ring
  have hprod_num := hasProd_linear_pair_eq_qTheta (a := halfNomeC k) (b := halfNomeC k)
    (v := halfAngleExp k z) hq_lt (halfNomeC_ne_zero k) (by rw [← sq, halfNomeC_sq])
  have hprod_den := hasProd_linear_pair_eq_qTheta (a := -halfNomeC k) (b := -halfNomeC k)
    (v := halfAngleExp k z) hq_lt (neg_ne_zero.2 (halfNomeC_ne_zero k))
    (by rw [neg_mul_neg, ← sq, halfNomeC_sq])
  rw [← hrew1] at hprod_num
  rw [← hrew2] at hprod_den
  have hprod := hprod_num.div₀ hprod_den hDm_ne
  dsimp only [D] at hF_eq
  rw [halfAngleExp_def] at hF_eq hprod
  rwa [hF_eq]

/-- **Greenhill's infinite product** for `(dn(z, k) - k cn(z, k)) / k'` on the open horizontal
strip `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` (`0 < k < 1`). -/
theorem complexJacobiDn_sub_cn_div_eq_tprod {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    (complexJacobiDn k z - (k : ℂ) * complexJacobiCn k z) / (complementaryModulus k : ℂ) =
      ∏' n : ℕ,
        let qpow : ℂ := ((ellipticNome k ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ)
        let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))
        ((1 - qpow * v⁻¹) * (1 - qpow * v)) / ((1 + qpow * v⁻¹) * (1 + qpow * v)) :=
  (hasProd_complexJacobiDn_sub_cn_div hk0 hk1 hz).tprod_eq.symm

end JacobiElliptic

end
