module

public import PaperLib.NumberTheory.ClassNumberOne.OrderClassification

import PaperLib.NumberTheory.ClassFieldHecke.SingularModuli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Bounds

/-!
# Numerical Certification of the Thirteen Rational CM `j`-Invariants

This module defines the finite set `WeierstrassCurve.cmJInvariantsRat` of the thirteen rational
singular moduli of imaginary quadratic orders of Picard number one and certifies, under standard
Lean axioms, the exact value of `TauCeti.ModularForm.j (principalRoot n hn)` at all thirteen
discriminants `n ∈ TauCeti.heegnerOrderDiscriminants = {3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43,
67, 163}`.

The values at `n = 3` (`j = 0`) and `n = 4` (`j = 1728`) are already established by the elliptic
points `ρ` and `i` (`j_principalRoot_three` and `j_principalRoot_four`). For the remaining eleven
discriminants `n ≥ 7`:

1. Rationality and integrality `∃ m : ℤ, j(τ_{-n}) = m` follow from complex multiplication
   (`TauCeti.BinaryQuadraticForm.complexMultiplication_ringClassField_corollaries`).
2. Since `τ_{-n} = (-(n % 2) + i √n) / 2`, the nome `q = exp(2π i τ_{-n}) = (-1)^(n % 2) e^{-π√n}`
   is real, as is Weber's twelfth power
   `x = g_{(0, 1/2)}(τ_{-n})^{12} = 4096 q ∏_{k ≥ 1} (1 + q^k)^{24}`.
3. Factoring out `k = 1, 2` from the Euler product, bounding the remaining tail via
   `TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le`, enclosing `π` and `e` to 20 digits via
   `Real.pi_gt_d20`, `Real.pi_lt_d20`, and `Real.exp_one_near_20`, and applying Weber's cubic
   `(x + 16)^3 = j x` pins `j(τ_{-n})` strictly inside `(m₀ - 1/2, m₀ + 1/2)`, forcing `m = m₀`.

## Main declarations

- `WeierstrassCurve.cmJInvariantsRat`, `WeierstrassCurve.cmJInvariantsRat_def`,
  `WeierstrassCurve.mem_cmJInvariantsRat`, `WeierstrassCurve.card_cmJInvariantsRat`,
  `WeierstrassCurve.zero_mem_cmJInvariantsRat`, `WeierstrassCurve.ofNat_1728_mem_cmJInvariantsRat`.
- `TauCeti.BinaryQuadraticForm.j_principalRoot_seven`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_eight`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_eleven`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_twelve`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_sixteen`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_nineteen`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_twenty_seven`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_twenty_eight`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_forty_three`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_sixty_seven`,
  `TauCeti.BinaryQuadraticForm.j_principalRoot_one_hundred_sixty_three`.
- `TauCeti.BinaryQuadraticForm.j_principalRoot_mem_cmJInvariantsRat`,
  `TauCeti.BinaryQuadraticForm.exists_mem_heegnerOrderDiscriminants_j_principalRoot_eq`,
  `TauCeti.BinaryQuadraticForm.injective_j_principalRoot_heegnerOrderDiscriminants`,
  `TauCeti.BinaryQuadraticForm.image_j_principalRoot_heegnerOrderDiscriminants`,
  `TauCeti.BinaryQuadraticForm.bijective_j_principalRoot_heegnerOrderDiscriminants`.
-/

public section

open Complex Finset UpperHalfPlane
open scoped Real

namespace WeierstrassCurve

/-- The thirteen rational CM `j`-invariants, namely the singular moduli of the thirteen imaginary
quadratic orders of Picard number one. -/
@[expose] def cmJInvariantsRat : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000,
    16581375, -884736, -884736000, -147197952000, -262537412640768000}

/-- Definitional formula for `WeierstrassCurve.cmJInvariantsRat`. -/
theorem cmJInvariantsRat_def :
    cmJInvariantsRat =
      {0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000,
        16581375, -884736, -884736000, -147197952000, -262537412640768000} :=
  rfl

/-- Membership characterization of `WeierstrassCurve.cmJInvariantsRat`. -/
@[simp, grind =]
theorem mem_cmJInvariantsRat {j : ℚ} :
    j ∈ cmJInvariantsRat ↔
      j = 0 ∨ j = 1728 ∨ j = -3375 ∨ j = 8000 ∨ j = -32768 ∨ j = 54000 ∨ j = 287496 ∨
        j = -12288000 ∨ j = 16581375 ∨ j = -884736 ∨ j = -884736000 ∨ j = -147197952000 ∨
        j = -262537412640768000 := by
  simp [cmJInvariantsRat]

/-- `WeierstrassCurve.cmJInvariantsRat` has cardinality `13`. -/
@[simp]
theorem card_cmJInvariantsRat : cmJInvariantsRat.card = 13 := by decide

/-- `0` belongs to `WeierstrassCurve.cmJInvariantsRat`. -/
theorem zero_mem_cmJInvariantsRat : (0 : ℚ) ∈ cmJInvariantsRat := by
  simp

/-- `1728` belongs to `WeierstrassCurve.cmJInvariantsRat`. -/
theorem ofNat_1728_mem_cmJInvariantsRat : (1728 : ℚ) ∈ cmJInvariantsRat := by
  simp

end WeierstrassCurve

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Real `q`-Expansion Enclosure and Certification Helpers -/

private noncomputable def expTaylor14 (r : ℝ) : ℝ :=
  1 + r * (1 + r / 2 * (1 + r / 3 * (1 + r / 4 * (1 + r / 5 * (1 + r / 6 * (1 + r / 7 *
    (1 + r / 8 * (1 + r / 9 * (1 + r / 10 * (1 + r / 11 * (1 + r / 12 *
      (1 + r / 13))))))))))))

private noncomputable def expTaylorUpper14 (r : ℝ) : ℝ :=
  expTaylor14 r + r ^ 14 * 15 / (87178291200 * 14)

private lemma expTaylor14_eq_sum (r : ℝ) :
    expTaylor14 r = ∑ i ∈ Finset.range 14, r ^ i / i.factorial := by
  simp only [expTaylor14, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  ring

private lemma expTaylor14_le_exp {r : ℝ} (hr : 0 ≤ r) : expTaylor14 r ≤ Real.exp r := by
  rw [expTaylor14_eq_sum]
  exact Real.sum_le_exp_of_nonneg hr 14

private lemma exp_le_expTaylorUpper14 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ expTaylorUpper14 r := by
  have h := Real.exp_bound' hr0 hr1 (n := 14) (by norm_num)
  rw [← expTaylor14_eq_sum] at h
  have hfac : Nat.factorial 14 = 87178291200 := by decide
  calc Real.exp r
      ≤ expTaylor14 r + r ^ 14 * ((14 : ℕ) + 1) / (((Nat.factorial 14 : ℕ) : ℝ) * (14 : ℕ)) := h
    _ = expTaylorUpper14 r := by rw [hfac]; simp only [expTaylorUpper14]; norm_num

private lemma one_add_mul_le_pow24 {x : ℝ} (hx : 0 ≤ x) :
    1 + 24 * (x - 1) ≤ x ^ 24 := by
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x - 1) 24
  simpa using h

private lemma pow24_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : 24 * (x - 1) < 1) :
    x ^ 24 ≤ (1 - 24 * (x - 1))⁻¹ := by
  have h1 : x ≤ Real.exp (x - 1) := by
    simpa [add_sub_cancel] using Real.add_one_le_exp (x - 1)
  have h2 : x ^ 24 ≤ Real.exp (24 * (x - 1)) := by
    calc x ^ 24 ≤ (Real.exp (x - 1)) ^ 24 := pow_le_pow_left₀ hx0 h1 24
      _ = Real.exp (24 * (x - 1)) := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : 1 - 24 * (x - 1) ≤ Real.exp (-(24 * (x - 1))) := by
    have h := Real.add_one_le_exp (-(24 * (x - 1)))
    linarith
  have hpos : 0 < 1 - 24 * (x - 1) := by linarith
  calc x ^ 24 ≤ Real.exp (24 * (x - 1)) := h2
    _ = (Real.exp (-(24 * (x - 1))))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - 24 * (x - 1))⁻¹ := inv_anti₀ hpos h3

private lemma real_j_cubic_div {x m : ℝ} (hx : x ≠ 0) (hcub : (x + 16) ^ 3 = m * x) :
    m = 4096 / x + 768 + 48 * x + x ^ 2 := by
  field_simp [hx] at hcub ⊢
  linear_combination -hcub

private lemma tprod_tail_bound_arith {A β P₃ : ℝ} (hA0 : 0 ≤ A) (hA_le : A ≤ β)
    (hβ1000 : β ≤ 1 / 1000) (hnorm : |P₃ - 1| ≤ Real.exp (A * A ^ 2 / (1 - A)) - 1) :
    |P₃ - 1| ≤ 4 * β ^ 3 := by
  have hA1000 : A ≤ 1 / 1000 := hA_le.trans hβ1000
  have hβ0 : 0 ≤ β := hA0.trans hA_le
  set y := A * A ^ 2 / (1 - A)
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hA0 (sq_nonneg A)) (by linarith)
  have hy_le : y ≤ 2 * β ^ 3 := by
    have h1 : A * A ^ 2 ≤ β ^ 3 := by
      calc A * A ^ 2 = A ^ 3 := by ring
        _ ≤ β ^ 3 := pow_le_pow_left₀ hA0 hA_le 3
    have h2 : (1 / 2 : ℝ) ≤ 1 - A := by linarith
    calc A * A ^ 2 / (1 - A) ≤ β ^ 3 / (1 / 2) :=
          div_le_div₀ (pow_nonneg hβ0 3) h1 (by norm_num) h2
      _ = 2 * β ^ 3 := by ring
  have hy_half : y ≤ 1 / 2 := by
    have hβ3 : β ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (hA0.trans hA_le) hβ1000 3
    linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hy0 (by linarith : y < 1)
  have hsub : Real.exp y - 1 ≤ 2 * y := by
    have h1 : 1 / (1 - y) - 1 = y / (1 - y) := by
      field_simp [show 1 - y ≠ 0 by linarith]
      ring
    have h2 : y / (1 - y) ≤ y / (1 / 2) :=
      div_le_div_of_nonneg_left hy0 (by norm_num) (by linarith)
    linarith
  linarith

private lemma exp_two_pi_I_principalRoot {n : ℕ} [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    Complex.exp (2 * Real.pi * Complex.I * (principalRoot n hn : ℂ)) =
      (((-1 : ℝ) ^ (n % 2) * Real.exp (-(Real.pi * √(n : ℝ))) : ℝ) : ℂ) := by
  set τ := principalRoot n hn
  have hmod : (-n : ℤ) % 2 = ((n % 2 : ℕ) : ℤ) := by omega
  have hre : (τ : ℂ).re = -((n % 2 : ℕ) : ℝ) / 2 := by
    rw [UpperHalfPlane.coe_re, re_principalRoot, hmod]
    norm_cast
  have him : (τ : ℂ).im = √(n : ℝ) / 2 := by
    rw [UpperHalfPlane.coe_im, im_principalRoot]
  have hτ : (τ : ℂ) = (-((n % 2 : ℕ) : ℝ) / 2 : ℝ) + ((√(n : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (τ : ℂ), hre, him]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) =
      (-(Real.pi * √(n : ℝ)) : ℝ) + ((n % 2 : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by
    rw [hτ]
    push_cast
    linear_combination (Real.pi : ℂ) * (√(n : ℝ) : ℂ) * Complex.I_sq
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I, ← Complex.ofReal_exp,
    mul_comm]
  push_cast
  rfl

private lemma real_j_eq_and_tprod_split {n : ℕ} [NeZero n]
    (hmem : n ∈ TauCeti.heegnerOrderDiscriminants)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {β : ℝ} (hβ : Real.exp (-(Real.pi * √(n : ℝ))) ≤ β) (hβ1000 : β ≤ 1 / 1000) :
    ∃ (m : ℤ) (P₃ : ℝ),
      let q : ℝ := (-1 : ℝ) ^ (n % 2) * Real.exp (-(Real.pi * √(n : ℝ)))
      let P : ℝ := (1 + q) * (1 + q ^ 2) * P₃
      let xR : ℝ := 4096 * q * P ^ 24
      ModularForm.j (principalRoot n hn) = (m : ℂ) ∧
      (m : ℝ) = 4096 / xR + 768 + 48 * xR + xR ^ 2 ∧
      |P₃ - 1| ≤ 4 * β ^ 3 := by
  set τ := principalRoot n hn
  set A := Real.exp (-(Real.pi * √(n : ℝ)))
  set q : ℝ := (-1 : ℝ) ^ (n % 2) * A
  set P₃ : ℝ := ∏' k : ℕ, (1 + q ^ (k + 3))
  set P : ℝ := (1 + q) * (1 + q ^ 2) * P₃
  set xR : ℝ := 4096 * q * P ^ 24
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hq_norm : |q| = A := by
    simp only [q, A, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _)]
  have hq_lt_one : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, hq_norm, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hm : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 1) :=
    TauCeti.multipliable_one_add_pow hq_lt_one
  have hm₁ : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 2) :=
    (TauCeti.multipliable_one_sub_pow_mul hq_lt_one (-q)).congr fun k ↦ by ring
  have hm₂ : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 3) :=
    (TauCeti.multipliable_one_sub_pow_mul hq_lt_one (-q ^ 2)).congr fun k ↦ by ring
  have htprod_eq : (∏' k : ℕ, (1 + q ^ (k + 1))) = P := by
    have h1 : (∏' k : ℕ, (1 + q ^ (k + 1))) = (1 + q) * ∏' k : ℕ, (1 + q ^ (k + 2)) := by
      rw [tprod_eq_zero_mul' (f := fun k ↦ 1 + q ^ (k + 1)) (by simpa [add_assoc] using hm₁)]
      simp [add_assoc]
    have h2 : (∏' k : ℕ, (1 + q ^ (k + 2))) = (1 + q ^ 2) * P₃ := by
      simpa only [zero_add, P₃] using
        tprod_eq_zero_mul' (f := fun k ↦ 1 + q ^ (k + 2)) (by simpa [add_assoc] using hm₂)
    rw [h1, h2, ← mul_assoc]
  have htprod_C : ∏' k : ℕ, (1 + (q : ℂ) ^ (k + 1)) = (P : ℂ) := by
    rw [← htprod_eq]
    have hmap := (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    calc ∏' k : ℕ, (1 + (q : ℂ) ^ (k + 1))
        = ∏' k : ℕ, (Complex.ofRealHom ∘ fun k : ℕ ↦ 1 + q ^ (k + 1)) k :=
          tprod_congr fun k ↦ by simp
      _ = Complex.ofRealHom (∏' k : ℕ, (1 + q ^ (k + 1))) := hmap
      _ = ((∏' k : ℕ, (1 + q ^ (k + 1)) : ℝ) : ℂ) := rfl
  have hxC : ModularForm.siegelFunction ![0, 1 / 2] τ ^ 12 = (xR : ℂ) := by
    rw [ModularForm.siegelFunction_zero_half_pow_twelve τ.im_pos,
      exp_two_pi_I_principalRoot hn, show (-1 : ℝ) ^ (n % 2) * A = q from rfl, htprod_C]
    push_cast [xR]
    rfl
  have hx_ne : xR ≠ 0 := by
    have hne : ModularForm.siegelFunction ![0, 1 / 2] τ ≠ 0 := by
      refine ModularForm.siegelFunction_ne_zero (fun s h ↦ ?_) τ.im_pos
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have h2 : (1 : ℤ) = 2 * s 1 := by
        exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 1 : ℝ))
      omega
    intro h0
    rw [h0, Complex.ofReal_zero] at hxC
    exact hne (eq_zero_of_pow_eq_zero hxC)
  let q₀ : PosDefProperClass n :=
    Quotient.mk _ ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn⟩
  obtain ⟨m, hm_eq⟩ := complexMultiplication_ringClassField_corollaries.2 hmem q₀
  have hj_eq : ModularForm.j τ = (m : ℂ) := by
    change ModularForm.j (principalRoot n hn) = (m : ℂ)
    rw [principalRoot_def, ← hm_eq, singularModulus_mk]
  have hcub := ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ
  rw [hxC, hj_eq] at hcub
  have hcubR : (xR + 16) ^ 3 = (m : ℝ) * xR := by exact_mod_cast hcub
  have hm_real : (m : ℝ) = 4096 / xR + 768 + 48 * xR + xR ^ 2 :=
    real_j_cubic_div hx_ne hcubR
  have htail : |P₃ - 1| ≤ 4 * β ^ 3 := by
    have hnorm := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq_lt_one (-q ^ 2)
    have hP₃_eq : (∏' k : ℕ, (1 - q ^ (k + 1) * (-q ^ 2))) = P₃ := by
      refine tprod_congr fun k ↦ ?_
      ring
    rw [hP₃_eq, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_pow,
      hq_norm] at hnorm
    exact tprod_tail_bound_arith (Real.exp_pos _).le hβ hβ1000 hnorm
  exact ⟨m, P₃, hj_eq, hm_real, htail⟩

private lemma exp_neg_pi_mul_sqrt_bounds {n k : ℕ} {s_lo s_hi : ℝ}
    (hs_lo : 0 ≤ s_lo) (hs_hi : 0 ≤ s_hi)
    (hs_lo_sq : s_lo ^ 2 ≤ (n : ℝ)) (hs_hi_sq : (n : ℝ) ≤ s_hi ^ 2)
    {r_lo r_hi : ℝ} (hr_lo0 : 0 ≤ r_lo) (hr_hi1 : r_hi ≤ 1)
    (hx_lo : (k : ℝ) + r_lo ≤ 3.14159265358979323846 * s_lo)
    (hx_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + r_hi)
    {α_lo α_hi : ℝ}
    (hα_lo : α_lo * (((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k *
      expTaylorUpper14 r_hi) ≤ 1)
    (hα_hi : 1 ≤ α_hi * (((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k *
      expTaylor14 r_lo)) :
    α_lo ≤ Real.exp (-(Real.pi * √(n : ℝ))) ∧ Real.exp (-(Real.pi * √(n : ℝ))) ≤ α_hi := by
  have hsqrt_lo : s_lo ≤ √(n : ℝ) := by
    simpa [Real.sqrt_sq hs_lo] using Real.sqrt_le_sqrt hs_lo_sq
  have hsqrt_hi : √(n : ℝ) ≤ s_hi := by
    simpa [Real.sqrt_sq hs_hi] using Real.sqrt_le_sqrt hs_hi_sq
  have hpi_lo : (3.14159265358979323846 : ℝ) ≤ Real.pi := Real.pi_gt_d20.le
  have hpi_hi : Real.pi ≤ (3.14159265358979323847 : ℝ) := Real.pi_lt_d20.le
  have hkr_lo : (k : ℝ) + r_lo ≤ Real.pi * √(n : ℝ) := by
    calc (k : ℝ) + r_lo ≤ 3.14159265358979323846 * s_lo := hx_lo
      _ ≤ Real.pi * √(n : ℝ) := mul_le_mul hpi_lo hsqrt_lo hs_lo Real.pi_pos.le
  have hkr_hi : Real.pi * √(n : ℝ) ≤ (k : ℝ) + r_hi := by
    calc Real.pi * √(n : ℝ) ≤ 3.14159265358979323847 * s_hi :=
        mul_le_mul hpi_hi hsqrt_hi (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ (k : ℝ) + r_hi := hx_hi
  have he_lo : (363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20 ≤ Real.exp 1 :=
    sub_le_comm.mp (abs_sub_le_iff.mp Real.exp_one_near_20).2
  have he_hi : Real.exp 1 ≤ (363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20 :=
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp Real.exp_one_near_20).1
  have he_lo_pos : 0 < (363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20 := by norm_num
  have hT_lo_pos : 0 < expTaylor14 r_lo := by
    have hsum : 1 ≤ expTaylor14 r_lo := by
      rw [expTaylor14_eq_sum, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range 13, r_lo ^ (i + 1) / ((i + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      linarith
    linarith
  have hT_hi_pos : 0 < expTaylorUpper14 r_hi := by
    have h2 := exp_le_expTaylorUpper14 (by linarith : 0 ≤ r_hi) hr_hi1
    exact lt_of_lt_of_le (Real.exp_pos r_hi) h2
  have h1 : α_lo ≤ Real.exp (-(Real.pi * √(n : ℝ))) := by
    have hexp_le : Real.exp (Real.pi * √(n : ℝ)) ≤
        ((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k * expTaylorUpper14 r_hi := by
      calc Real.exp (Real.pi * √(n : ℝ))
          ≤ Real.exp ((k : ℝ) + r_hi) := Real.exp_le_exp.mpr hkr_hi
        _ = Real.exp 1 ^ k * Real.exp r_hi := by
            rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
        _ ≤ ((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k * expTaylorUpper14 r_hi :=
            mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he_hi k)
              (exp_le_expTaylorUpper14 (by linarith) hr_hi1) (Real.exp_pos _).le (by positivity)
    rw [Real.exp_neg]
    have hdenom_pos : 0 < ((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k *
        expTaylorUpper14 r_hi := mul_pos (pow_pos (by norm_num) k) hT_hi_pos
    have hinv : α_lo ≤ (((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k *
        expTaylorUpper14 r_hi)⁻¹ := by
      rw [← one_div, le_div_iff₀ hdenom_pos]
      exact hα_lo
    exact hinv.trans (inv_anti₀ (Real.exp_pos _) hexp_le)
  have h2 : Real.exp (-(Real.pi * √(n : ℝ))) ≤ α_hi := by
    have hle_exp : ((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k * expTaylor14 r_lo ≤
        Real.exp (Real.pi * √(n : ℝ)) := by
      calc ((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k * expTaylor14 r_lo
          ≤ Real.exp 1 ^ k * Real.exp r_lo :=
            mul_le_mul (pow_le_pow_left₀ he_lo_pos.le he_lo k)
              (expTaylor14_le_exp hr_lo0) hT_lo_pos.le (by positivity)
        _ = Real.exp ((k : ℝ) + r_lo) := by
            rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (Real.pi * √(n : ℝ)) := Real.exp_le_exp.mpr hkr_lo
    rw [Real.exp_neg]
    have hdenom_pos : 0 < ((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k *
        expTaylor14 r_lo := mul_pos (pow_pos he_lo_pos k) hT_lo_pos
    have hinv : (((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k *
        expTaylor14 r_lo)⁻¹ ≤ α_hi := by
      rw [← one_div, div_le_iff₀ hdenom_pos]
      exact hα_hi
    exact (inv_anti₀ hdenom_pos hle_exp).trans hinv
  exact ⟨h1, h2⟩

private lemma intCast_eq_of_bounds {m m₀ : ℤ}
    (hlo : (m₀ : ℝ) - 1 / 2 < (m : ℝ)) (hhi : (m : ℝ) < (m₀ : ℝ) + 1 / 2) : m = m₀ := by
  have h1 : (2 * m₀ - 1 : ℤ) < 2 * m := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  have h2 : 2 * m < (2 * m₀ + 1 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  omega

private lemma certify_j_even_arith {m m₀ : ℤ} {A P₃ α_lo α_hi β_lo β_hi : ℝ}
    (hA_lo : α_lo ≤ A) (hA_hi : A ≤ α_hi) (hα_lo0 : 0 < α_lo)
    (hβ_lo0 : 0 ≤ β_lo) (hβ_lo : β_lo ≤ α_lo) (hβ_hi : α_hi ≤ β_hi) (hβ1000 : β_hi ≤ 1 / 1000)
    (htail : |P₃ - 1| ≤ 4 * β_hi ^ 3)
    (hm_R : let P := (1 + A) * (1 + A ^ 2) * P₃; let xR := 4096 * A * P ^ 24;
      (m : ℝ) = 4096 / xR + 768 + 48 * xR + xR ^ 2)
    (hP24_lo_pos : 0 < 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1))
    (hP24_hi_lt : 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) < 1)
    (hcert_lo :
      let P24_lo := 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      (m₀ : ℝ) - 1 / 2 <
        4096 / (4096 * α_hi * P24_hi) + 768 + 48 * (4096 * α_lo * P24_lo) +
          (4096 * α_lo * P24_lo) ^ 2)
    (hcert_hi :
      let P24_lo := 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      4096 / (4096 * α_lo * P24_lo) + 768 + 48 * (4096 * α_hi * P24_hi) +
          (4096 * α_hi * P24_hi) ^ 2 < (m₀ : ℝ) + 1 / 2) :
    m = m₀ := by
  dsimp only at hm_R hcert_lo hcert_hi
  have hA_lo' : β_lo ≤ A := hβ_lo.trans hA_lo
  have hA_hi' : A ≤ β_hi := hA_hi.trans hβ_hi
  have hA_pos : 0 < A := lt_of_lt_of_le hα_lo0 hA_lo
  have hβ_hi0 : 0 ≤ β_hi := by linarith
  have hP₃_bounds := abs_le.mp htail
  have hP₃_lo : 1 - 4 * β_hi ^ 3 ≤ P₃ := by linarith
  have hP₃_hi : P₃ ≤ 1 + 4 * β_hi ^ 3 := by linarith
  have hP₃_lo_pos : 0 ≤ 1 - 4 * β_hi ^ 3 := by
    have h1 : β_hi ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hβ_hi0 hβ1000 3
    linarith
  set P : ℝ := (1 + A) * (1 + A ^ 2) * P₃
  have h1A_lo : 0 ≤ 1 + β_lo := by linarith
  have h1A_hi : 0 ≤ 1 + β_hi := by linarith
  have hP_lo : (1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) ≤ P := by
    have h1A : 0 ≤ 1 + β_lo := by linarith
    have h1A2 : 0 ≤ 1 + β_lo ^ 2 := by positivity
    dsimp only [P]
    gcongr
  have hP_hi : P ≤ (1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) := by
    have h1A : 0 ≤ 1 + A := by linarith
    have h1A2 : 0 ≤ 1 + A ^ 2 := by positivity
    have hP3_pos : 0 ≤ P₃ := hP₃_lo_pos.trans hP₃_lo
    dsimp only [P]
    gcongr
  have hP_nonneg : 0 ≤ P :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (hP₃_lo_pos.trans hP₃_lo)
  set P24_lo := 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1)
  set P24_hi := (1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹
  have hP24_lo : P24_lo ≤ P ^ 24 :=
    (by linarith : P24_lo ≤ 1 + 24 * (P - 1)).trans (one_add_mul_le_pow24 hP_nonneg)
  have hP24_hi : P ^ 24 ≤ P24_hi := by
    have hx1 : 24 * (P - 1) < 1 := by linarith
    have hpos : 0 < 1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) := by
      linarith
    exact (pow24_le_inv_one_sub hP_nonneg hx1).trans (inv_anti₀ hpos (by linarith))
  set xR : ℝ := 4096 * A * P ^ 24
  have hxR_lo : 4096 * α_lo * P24_lo ≤ xR :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA_lo (by norm_num)) hP24_lo
      hP24_lo_pos.le (by positivity)
  have hxR_hi : xR ≤ 4096 * α_hi * P24_hi :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA_hi (by norm_num)) hP24_hi (pow_nonneg hP_nonneg 24)
      (mul_nonneg (by norm_num) (hA_pos.le.trans hA_hi))
  have hxR_pos : 0 < 4096 * α_lo * P24_lo := by positivity
  have hm_lo : 4096 / (4096 * α_hi * P24_hi) + 768 + 48 * (4096 * α_lo * P24_lo) +
      (4096 * α_lo * P24_lo) ^ 2 ≤ (m : ℝ) := by
    rw [hm_R]
    have hdiv : 4096 / (4096 * α_hi * P24_hi) ≤ 4096 / xR :=
      div_le_div_of_nonneg_left (by norm_num) (hxR_pos.trans_le hxR_lo) hxR_hi
    have hsq : (4096 * α_lo * P24_lo) ^ 2 ≤ xR ^ 2 :=
      pow_le_pow_left₀ hxR_pos.le hxR_lo 2
    linarith
  have hm_hi : (m : ℝ) ≤ 4096 / (4096 * α_lo * P24_lo) + 768 + 48 * (4096 * α_hi * P24_hi) +
      (4096 * α_hi * P24_hi) ^ 2 := by
    rw [hm_R]
    have hdiv : 4096 / xR ≤ 4096 / (4096 * α_lo * P24_lo) :=
      div_le_div_of_nonneg_left (by norm_num) hxR_pos hxR_lo
    have hsq : xR ^ 2 ≤ (4096 * α_hi * P24_hi) ^ 2 :=
      pow_le_pow_left₀ (hxR_pos.le.trans hxR_lo) hxR_hi 2
    linarith
  exact intCast_eq_of_bounds (lt_of_lt_of_le hcert_lo hm_lo) (lt_of_le_of_lt hm_hi hcert_hi)

private lemma certify_j_odd_arith {m m₀ : ℤ} {A P₃ α_lo α_hi β_lo β_hi : ℝ}
    (hA_lo : α_lo ≤ A) (hA_hi : A ≤ α_hi) (hα_lo0 : 0 < α_lo)
    (hβ_lo0 : 0 ≤ β_lo) (hβ_lo : β_lo ≤ α_lo) (hβ_hi : α_hi ≤ β_hi) (hβ1000 : β_hi ≤ 1 / 1000)
    (htail : |P₃ - 1| ≤ 4 * β_hi ^ 3)
    (hm_R : let P := (1 - A) * (1 + A ^ 2) * P₃; let xR := -(4096 * A * P ^ 24);
      (m : ℝ) = 4096 / xR + 768 + 48 * xR + xR ^ 2)
    (hP24_lo_pos : 0 < 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1))
    (hP24_hi_lt : 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) < 1)
    (hcert_lo :
      let P24_lo := 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      (m₀ : ℝ) - 1 / 2 <
        -(4096 / (4096 * α_lo * P24_lo)) + 768 - 48 * (4096 * α_hi * P24_hi) +
          (4096 * α_lo * P24_lo) ^ 2)
    (hcert_hi :
      let P24_lo := 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      -(4096 / (4096 * α_hi * P24_hi)) + 768 - 48 * (4096 * α_lo * P24_lo) +
          (4096 * α_hi * P24_hi) ^ 2 < (m₀ : ℝ) + 1 / 2) :
    m = m₀ := by
  dsimp only at hm_R hcert_lo hcert_hi
  have hA_lo' : β_lo ≤ A := hβ_lo.trans hA_lo
  have hA_hi' : A ≤ β_hi := hA_hi.trans hβ_hi
  have hA_pos : 0 < A := lt_of_lt_of_le hα_lo0 hA_lo
  have hβ_hi0 : 0 ≤ β_hi := by linarith
  have hP₃_bounds := abs_le.mp htail
  have hP₃_lo : 1 - 4 * β_hi ^ 3 ≤ P₃ := by linarith
  have hP₃_hi : P₃ ≤ 1 + 4 * β_hi ^ 3 := by linarith
  have hP₃_lo_pos : 0 ≤ 1 - 4 * β_hi ^ 3 := by
    have h1 : β_hi ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hβ_hi0 hβ1000 3
    linarith
  have h1q_nonneg : 0 ≤ 1 - β_hi := by linarith
  set P : ℝ := (1 - A) * (1 + A ^ 2) * P₃
  have hP_lo : (1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) ≤ P := by
    have h1A_pos : 0 ≤ 1 - A := by linarith
    have h12_lo : (1 - β_hi) * (1 + β_lo ^ 2) ≤ (1 - A) * (1 + A ^ 2) :=
      mul_le_mul (by linarith) (by gcongr) (by positivity) h1A_pos
    exact mul_le_mul h12_lo hP₃_lo hP₃_lo_pos (mul_nonneg h1A_pos (by positivity))
  have hP_hi : P ≤ (1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) := by
    have h1β_lo : 0 ≤ 1 - β_lo := by linarith
    have h12_hi : (1 - A) * (1 + A ^ 2) ≤ (1 - β_lo) * (1 + β_hi ^ 2) :=
      mul_le_mul (by linarith) (by gcongr) (by positivity) h1β_lo
    exact mul_le_mul h12_hi hP₃_hi (hP₃_lo_pos.trans hP₃_lo)
      (mul_nonneg h1β_lo (by positivity))
  have hP_nonneg : 0 ≤ P :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (hP₃_lo_pos.trans hP₃_lo)
  set P24_lo := 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1)
  set P24_hi := (1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹
  have hP24_lo : P24_lo ≤ P ^ 24 :=
    (by linarith : P24_lo ≤ 1 + 24 * (P - 1)).trans (one_add_mul_le_pow24 hP_nonneg)
  have hP24_hi : P ^ 24 ≤ P24_hi := by
    have hx1 : 24 * (P - 1) < 1 := by linarith
    have hpos : 0 < 1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) := by
      linarith
    exact (pow24_le_inv_one_sub hP_nonneg hx1).trans (inv_anti₀ hpos (by linarith))
  set uR : ℝ := 4096 * A * P ^ 24
  have huR_lo : 4096 * α_lo * P24_lo ≤ uR :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA_lo (by norm_num)) hP24_lo
      hP24_lo_pos.le (by positivity)
  have huR_hi : uR ≤ 4096 * α_hi * P24_hi :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA_hi (by norm_num)) hP24_hi (pow_nonneg hP_nonneg 24)
      (mul_nonneg (by norm_num) (hA_pos.le.trans hA_hi))
  have huR_pos : 0 < 4096 * α_lo * P24_lo := by positivity
  have hm_R' : (m : ℝ) = -(4096 / uR) + 768 - 48 * uR + uR ^ 2 := by
    have hneg_alg : ∀ t : ℝ,
        4096 / -t + 768 + 48 * -t + (-t) ^ 2 = -(4096 / t) + 768 - 48 * t + t ^ 2 := fun t ↦ by
      ring
    exact hm_R.trans (hneg_alg uR)
  have hm_lo : -(4096 / (4096 * α_lo * P24_lo)) + 768 - 48 * (4096 * α_hi * P24_hi) +
      (4096 * α_lo * P24_lo) ^ 2 ≤ (m : ℝ) := by
    rw [hm_R']
    have hdiv : 4096 / uR ≤ 4096 / (4096 * α_lo * P24_lo) :=
      div_le_div_of_nonneg_left (by norm_num) huR_pos huR_lo
    have hsq : (4096 * α_lo * P24_lo) ^ 2 ≤ uR ^ 2 :=
      pow_le_pow_left₀ huR_pos.le huR_lo 2
    linarith
  have hm_hi : (m : ℝ) ≤ -(4096 / (4096 * α_hi * P24_hi)) + 768 - 48 * (4096 * α_lo * P24_lo) +
      (4096 * α_hi * P24_hi) ^ 2 := by
    rw [hm_R']
    have hdiv : 4096 / (4096 * α_hi * P24_hi) ≤ 4096 / uR :=
      div_le_div_of_nonneg_left (by norm_num) (huR_pos.trans_le huR_lo) huR_hi
    have hsq : uR ^ 2 ≤ (4096 * α_hi * P24_hi) ^ 2 :=
      pow_le_pow_left₀ (huR_pos.le.trans huR_lo) huR_hi 2
    linarith
  exact intCast_eq_of_bounds (lt_of_lt_of_le hcert_lo hm_lo) (lt_of_le_of_lt hm_hi hcert_hi)

private lemma certify_j_even (n : ℕ) [NeZero n]
    (hmem : n ∈ TauCeti.heegnerOrderDiscriminants)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (hn_even : n % 2 = 0) (m₀ : ℤ)
    {s_lo s_hi : ℝ} (k : ℕ) {r_lo r_hi α_lo α_hi β_lo β_hi : ℝ}
    (hs_lo0 : 0 ≤ s_lo) (hs_hi0 : 0 ≤ s_hi)
    (hs_lo : s_lo ^ 2 ≤ (n : ℝ)) (hs_hi : (n : ℝ) ≤ s_hi ^ 2)
    (hr_lo0 : 0 ≤ r_lo) (hr_hi1 : r_hi ≤ 1)
    (hx_lo : (k : ℝ) + r_lo ≤ 3.14159265358979323846 * s_lo)
    (hx_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + r_hi)
    (hα_lo0 : 0 < α_lo)
    (hα_lo : α_lo * (((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k *
      expTaylorUpper14 r_hi) ≤ 1)
    (hα_hi : 1 ≤ α_hi * (((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k *
      expTaylor14 r_lo))
    (hβ_lo0 : 0 ≤ β_lo) (hβ_lo : β_lo ≤ α_lo) (hβ_hi : α_hi ≤ β_hi) (hβ1000 : β_hi ≤ 1 / 1000)
    (hP24_lo_pos : 0 < 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1))
    (hP24_hi_lt : 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) < 1)
    (hcert_lo :
      let P24_lo := 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      (m₀ : ℝ) - 1 / 2 <
        4096 / (4096 * α_hi * P24_hi) + 768 + 48 * (4096 * α_lo * P24_lo) +
          (4096 * α_lo * P24_lo) ^ 2)
    (hcert_hi :
      let P24_lo := 1 + 24 * ((1 + β_lo) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 + β_hi) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      4096 / (4096 * α_lo * P24_lo) + 768 + 48 * (4096 * α_hi * P24_hi) +
          (4096 * α_hi * P24_hi) ^ 2 < (m₀ : ℝ) + 1 / 2) :
    ModularForm.j (principalRoot n hn) = (m₀ : ℂ) := by
  obtain ⟨hA_lo, hA_hi⟩ := exp_neg_pi_mul_sqrt_bounds hs_lo0 hs_hi0 hs_lo hs_hi hr_lo0 hr_hi1
    hx_lo hx_hi hα_lo hα_hi
  obtain ⟨m, P₃, hm_C, hm_R, htail⟩ :=
    real_j_eq_and_tprod_split hmem hn (hA_hi.trans hβ_hi) hβ1000
  have hq : (-1 : ℝ) ^ (n % 2) * Real.exp (-(Real.pi * √(n : ℝ))) =
      Real.exp (-(Real.pi * √(n : ℝ))) := by simp [hn_even]
  rw [hq] at hm_R
  have hm_eq := certify_j_even_arith hA_lo hA_hi hα_lo0 hβ_lo0 hβ_lo hβ_hi hβ1000 htail hm_R
    hP24_lo_pos hP24_hi_lt hcert_lo hcert_hi
  rwa [hm_eq] at hm_C

private lemma certify_j_odd (n : ℕ) [NeZero n]
    (hmem : n ∈ TauCeti.heegnerOrderDiscriminants)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (hn_odd : n % 2 = 1) (m₀ : ℤ)
    {s_lo s_hi : ℝ} (k : ℕ) {r_lo r_hi α_lo α_hi β_lo β_hi : ℝ}
    (hs_lo0 : 0 ≤ s_lo) (hs_hi0 : 0 ≤ s_hi)
    (hs_lo : s_lo ^ 2 ≤ (n : ℝ)) (hs_hi : (n : ℝ) ≤ s_hi ^ 2)
    (hr_lo0 : 0 ≤ r_lo) (hr_hi1 : r_hi ≤ 1)
    (hx_lo : (k : ℝ) + r_lo ≤ 3.14159265358979323846 * s_lo)
    (hx_hi : 3.14159265358979323847 * s_hi ≤ (k : ℝ) + r_hi)
    (hα_lo0 : 0 < α_lo)
    (hα_lo : α_lo * (((363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20) ^ k *
      expTaylorUpper14 r_hi) ≤ 1)
    (hα_hi : 1 ≤ α_hi * (((363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20) ^ k *
      expTaylor14 r_lo))
    (hβ_lo0 : 0 ≤ β_lo) (hβ_lo : β_lo ≤ α_lo) (hβ_hi : α_hi ≤ β_hi) (hβ1000 : β_hi ≤ 1 / 1000)
    (hP24_lo_pos : 0 < 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1))
    (hP24_hi_lt : 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1) < 1)
    (hcert_lo :
      let P24_lo := 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      (m₀ : ℝ) - 1 / 2 <
        -(4096 / (4096 * α_lo * P24_lo)) + 768 - 48 * (4096 * α_hi * P24_hi) +
          (4096 * α_lo * P24_lo) ^ 2)
    (hcert_hi :
      let P24_lo := 1 + 24 * ((1 - β_hi) * (1 + β_lo ^ 2) * (1 - 4 * β_hi ^ 3) - 1);
      let P24_hi := (1 - 24 * ((1 - β_lo) * (1 + β_hi ^ 2) * (1 + 4 * β_hi ^ 3) - 1))⁻¹;
      -(4096 / (4096 * α_hi * P24_hi)) + 768 - 48 * (4096 * α_lo * P24_lo) +
          (4096 * α_hi * P24_hi) ^ 2 < (m₀ : ℝ) + 1 / 2) :
    ModularForm.j (principalRoot n hn) = (m₀ : ℂ) := by
  obtain ⟨hA_lo, hA_hi⟩ := exp_neg_pi_mul_sqrt_bounds hs_lo0 hs_hi0 hs_lo hs_hi hr_lo0 hr_hi1
    hx_lo hx_hi hα_lo hα_hi
  obtain ⟨m, P₃, hm_C, hm_R, htail⟩ :=
    real_j_eq_and_tprod_split hmem hn (hA_hi.trans hβ_hi) hβ1000
  have hm_R' :
      let P := (1 - Real.exp (-(Real.pi * √(n : ℝ)))) *
        (1 + Real.exp (-(Real.pi * √(n : ℝ))) ^ 2) * P₃;
      let xR := -(4096 * Real.exp (-(Real.pi * √(n : ℝ))) * P ^ 24);
      (m : ℝ) = 4096 / xR + 768 + 48 * xR + xR ^ 2 := by
    have hq : (-1 : ℝ) ^ (n % 2) * Real.exp (-(Real.pi * √(n : ℝ))) =
        -Real.exp (-(Real.pi * √(n : ℝ))) := by simp [hn_odd]
    dsimp only at hm_R ⊢
    rw [hq] at hm_R
    have hsub : 1 + -Real.exp (-(Real.pi * √(n : ℝ))) = 1 - Real.exp (-(Real.pi * √(n : ℝ))) :=
      by ring
    have hsq : (-Real.exp (-(Real.pi * √(n : ℝ)))) ^ 2 = Real.exp (-(Real.pi * √(n : ℝ))) ^ 2 :=
      by ring
    have hneg : 4096 * -Real.exp (-(Real.pi * √(n : ℝ))) *
        ((1 - Real.exp (-(Real.pi * √(n : ℝ)))) *
          (1 + Real.exp (-(Real.pi * √(n : ℝ))) ^ 2) * P₃) ^ 24 =
        -(4096 * Real.exp (-(Real.pi * √(n : ℝ))) *
          ((1 - Real.exp (-(Real.pi * √(n : ℝ)))) *
            (1 + Real.exp (-(Real.pi * √(n : ℝ))) ^ 2) * P₃) ^ 24) := by
      rw [mul_neg, neg_mul]
    rw [hsub, hsq, hneg] at hm_R
    exact hm_R
  have hm_eq := certify_j_odd_arith hA_lo hA_hi hα_lo0 hβ_lo0 hβ_lo hβ_hi hβ1000 htail hm_R'
    hP24_lo_pos hP24_hi_lt hcert_lo hcert_hi
  rwa [hm_eq] at hm_C

/-! ### 2. Certified Singular Moduli for the Eleven Discriminants `n ≥ 7` -/

/-- Exact rational singular modulus at discriminant `-7`: `j(τ_{-7}) = -3375`. -/
theorem j_principalRoot_seven :
    ModularForm.j (principalRoot 7 (by decide)) = -3375 := by
  rw [show (-3375 : ℂ) = ((-3375 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 7 (by decide) (by decide) rfl (-3375)
    (s_lo := 2645751311064590590501 / 10 ^ 21) (s_hi := 2645751311064590590502 / 10 ^ 21) 8
    (r_lo := 3118728820660816414834 / 10 ^ 22) (r_hi := 3118728820660816415131 / 10 ^ 22)
    (α_lo := 2455836631393234356453 / 10 ^ 25) (α_hi := 2455836631393234358491 / 10 ^ 25)
    (β_lo := 245583 / 10 ^ 9) (β_hi := 245584 / 10 ^ 9)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-8`: `j(τ_{-8}) = 8000`. -/
theorem j_principalRoot_eight :
    ModularForm.j (principalRoot 8 (by decide)) = 8000 := by
  rw [show (8000 : ℂ) = ((8000 : ℤ) : ℂ) by norm_num]
  refine certify_j_even 8 (by decide) (by decide) rfl 8000
    (s_lo := 2828427124746190097603 / 10 ^ 21) (s_hi := 2828427124746190097604 / 10 ^ 21) 8
    (r_lo := 8857658763167324940230 / 10 ^ 22) (r_hi := 8857658763167324940546 / 10 ^ 22)
    (α_lo := 1383441860207756559902 / 10 ^ 25) (α_hi := 1383441860209039770177 / 10 ^ 25)
    (β_lo := 138344 / 10 ^ 9) (β_hi := 138345 / 10 ^ 9)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-11`: `j(τ_{-11}) = -32768`. -/
theorem j_principalRoot_eleven :
    ModularForm.j (principalRoot 11 (by decide)) = -32768 := by
  rw [show (-32768 : ℂ) = ((-32768 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 11 (by decide) (by decide) rfl (-32768)
    (s_lo := 3316624790355399849114 / 10 ^ 21) (s_hi := 3316624790355399849115 / 10 ^ 21) 10
    (r_lo := 4194840760943123007142 / 10 ^ 22) (r_hi := 4194840760943123007506 / 10 ^ 22)
    (α_lo := 2984527338889396284844 / 10 ^ 26) (α_hi := 2984527338889396411143 / 10 ^ 26)
    (β_lo := 298452 / 10 ^ 10) (β_hi := 298453 / 10 ^ 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-12`: `j(τ_{-12}) = 54000`. -/
theorem j_principalRoot_twelve :
    ModularForm.j (principalRoot 12 (by decide)) = 54000 := by
  rw [show (54000 : ℂ) = ((54000 : ℤ) : ℂ) by norm_num]
  refine certify_j_even 12 (by decide) (by decide) rfl 54000
    (s_lo := 3464101615137754587054 / 10 ^ 21) (s_hi := 3464101615137754587055 / 10 ^ 21) 10
    (r_lo := 8827961854053071035525 / 10 ^ 22) (r_hi := 8827961854053071035903 / 10 ^ 22)
    (α_lo := 1877853331634230136875 / 10 ^ 26) (α_hi := 1877853331635896882614 / 10 ^ 26)
    (β_lo := 187785 / 10 ^ 10) (β_hi := 187786 / 10 ^ 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-16`: `j(τ_{-16}) = 287496`. -/
theorem j_principalRoot_sixteen :
    ModularForm.j (principalRoot 16 (by decide)) = 287496 := by
  rw [show (287496 : ℂ) = ((287496 : ℤ) : ℂ) by norm_num]
  refine certify_j_even 16 (by decide) (by decide) rfl 287496
    (s_lo := 4) (s_hi := 4) 12
    (r_lo := 5663706143591729538400 / 10 ^ 22) (r_hi := 5663706143591729538800 / 10 ^ 22)
    (α_lo := 3487342356208995235395 / 10 ^ 27) (α_hi := 3487342356209003737191 / 10 ^ 27)
    (β_lo := 348734 / 10 ^ 11) (β_hi := 348735 / 10 ^ 11)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-19`: `j(τ_{-19}) = -884736`. -/
theorem j_principalRoot_nineteen :
    ModularForm.j (principalRoot 19 (by decide)) = -884736 := by
  rw [show (-884736 : ℂ) = ((-884736 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 19 (by decide) (by decide) rfl (-884736)
    (s_lo := 4358898943540673552236 / 10 ^ 21) (s_hi := 4358898943540673552237 / 10 ^ 21) 13
    (r_lo := 6938848987676909624067 / 10 ^ 22) (r_hi := 6938848987676909624535 / 10 ^ 22)
    (α_lo := 1129331267869124544218 / 10 ^ 27) (α_hi := 1129331267869166140224 / 10 ^ 27)
    (β_lo := 112933 / 10 ^ 11) (β_hi := 112934 / 10 ^ 11)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-27`: `j(τ_{-27}) = -12288000`. -/
theorem j_principalRoot_twenty_seven :
    ModularForm.j (principalRoot 27 (by decide)) = -12288000 := by
  rw [show (-12288000 : ℂ) = ((-12288000 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 27 (by decide) (by decide) rfl (-12288000)
    (s_lo := 5196152422706631880582 / 10 ^ 21) (s_hi := 5196152422706631880583 / 10 ^ 21) 16
    (r_lo := 3241942781079606553319 / 10 ^ 22) (r_hi := 3241942781079606553871 / 10 ^ 22)
    (α_lo := 8137528142043985529233 / 10 ^ 29) (α_hi := 8137528142043985540887 / 10 ^ 29)
    (β_lo := 813752 / 10 ^ 13) (β_hi := 813753 / 10 ^ 13)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-28`: `j(τ_{-28}) = 16581375`. -/
theorem j_principalRoot_twenty_eight :
    ModularForm.j (principalRoot 28 (by decide)) = 16581375 := by
  rw [show (16581375 : ℂ) = ((16581375 : ℤ) : ℂ) by norm_num]
  refine certify_j_even 28 (by decide) (by decide) rfl 16581375
    (s_lo := 5291502622129181181003 / 10 ^ 21) (s_hi := 5291502622129181181004 / 10 ^ 21) 16
    (r_lo := 6237457641321632829700 / 10 ^ 22) (r_hi := 6237457641321632830261 / 10 ^ 22)
    (α_lo := 6031133560092867426951 / 10 ^ 29) (α_hi := 6031133560092921028767 / 10 ^ 29)
    (β_lo := 603113 / 10 ^ 13) (β_hi := 603114 / 10 ^ 13)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-43`: `j(τ_{-43}) = -884736000`. -/
theorem j_principalRoot_forty_three :
    ModularForm.j (principalRoot 43 (by decide)) = -884736000 := by
  rw [show (-884736000 : ℂ) = ((-884736000 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 43 (by decide) (by decide) rfl (-884736000)
    (s_lo := 6557438524302000652344 / 10 ^ 21) (s_hi := 6557438524302000652345 / 10 ^ 21) 20
    (r_lo := 6008006943138601058555 / 10 ^ 22) (r_hi := 6008006943138601059243 / 10 ^ 22)
    (α_lo := 1130279720811789157242 / 10 ^ 30) (α_hi := 1130279720811795239430 / 10 ^ 30)
    (β_lo := 113027 / 10 ^ 14) (β_hi := 113028 / 10 ^ 14)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-67`: `j(τ_{-67}) = -147197952000`. -/
theorem j_principalRoot_sixty_seven :
    ModularForm.j (principalRoot 67 (by decide)) = -147197952000 := by
  rw [show (-147197952000 : ℂ) = ((-147197952000 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 67 (by decide) (by decide) rfl (-147197952000)
    (s_lo := 8185352771872449969953 / 10 ^ 21) (s_hi := 8185352771872449969954 / 10 ^ 21) 25
    (r_lo := 7150441351553395979746 / 10 ^ 22) (r_hi := 7150441351553395980597 / 10 ^ 22)
    (α_lo := 6793572745805463260562 / 10 ^ 33) (α_hi := 6793572745805836317733 / 10 ^ 33)
    (β_lo := 679357 / 10 ^ 17) (β_hi := 679358 / 10 ^ 17)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-- Exact rational singular modulus at discriminant `-163`:
`j(τ_{-163}) = -262537412640768000`. -/
theorem j_principalRoot_one_hundred_sixty_three :
    ModularForm.j (principalRoot 163 (by decide)) = -262537412640768000 := by
  rw [show (-262537412640768000 : ℂ) = ((-262537412640768000 : ℤ) : ℂ) by norm_num]
  refine certify_j_odd 163 (by decide) (by decide) rfl (-262537412640768000)
    (s_lo := 12767145334803704661710 / 10 ^ 21) (s_hi := 12767145334803704661711 / 10 ^ 21) 40
    (r_lo := 1091699911325197553133 / 10 ^ 22) (r_hi := 1091699911325197554442 / 10 ^ 22)
    (α_lo := 3808980937007652337557 / 10 ^ 39) (α_hi := 3808980937007652339177 / 10 ^ 39)
    (β_lo := 380898 / 10 ^ 23) (β_hi := 380899 / 10 ^ 23)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [expTaylorUpper14, expTaylor14]

/-! ### 3. Bijection Between `heegnerOrderDiscriminants` and `cmJInvariantsRat` -/

/-- For every discriminant `n ∈ TauCeti.heegnerOrderDiscriminants`, the singular modulus
`j(principalRoot n hn)` equals the cast to `ℂ` of an element of `WeierstrassCurve.cmJInvariantsRat`.
-/
theorem j_principalRoot_mem_cmJInvariantsRat {n : ℕ} [NeZero n]
    (hmem : n ∈ TauCeti.heegnerOrderDiscriminants)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    ModularForm.j (principalRoot n hn) ∈
      ((Rat.cast : ℚ → ℂ) '' (WeierstrassCurve.cmJInvariantsRat : Set ℚ)) := by
  rw [TauCeti.mem_heegnerOrderDiscriminants] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, by rw [j_principalRoot_three]; norm_num⟩
  · exact ⟨1728, by simp, by rw [j_principalRoot_four]; norm_num⟩
  · exact ⟨-3375, by simp, by rw [j_principalRoot_seven]; norm_num⟩
  · exact ⟨8000, by simp, by rw [j_principalRoot_eight]; norm_num⟩
  · exact ⟨-32768, by simp, by rw [j_principalRoot_eleven]; norm_num⟩
  · exact ⟨54000, by simp, by rw [j_principalRoot_twelve]; norm_num⟩
  · exact ⟨287496, by simp, by rw [j_principalRoot_sixteen]; norm_num⟩
  · exact ⟨-884736, by simp, by rw [j_principalRoot_nineteen]; norm_num⟩
  · exact ⟨-12288000, by simp, by rw [j_principalRoot_twenty_seven]; norm_num⟩
  · exact ⟨16581375, by simp, by rw [j_principalRoot_twenty_eight]; norm_num⟩
  · exact ⟨-884736000, by simp, by rw [j_principalRoot_forty_three]; norm_num⟩
  · exact ⟨-147197952000, by simp, by rw [j_principalRoot_sixty_seven]; norm_num⟩
  · exact ⟨-262537412640768000, by simp,
      by rw [j_principalRoot_one_hundred_sixty_three]; norm_num⟩

/-- Every rational CM `j`-invariant in `WeierstrassCurve.cmJInvariantsRat` is the singular
modulus `j(principalRoot n hn)` for some `n ∈ TauCeti.heegnerOrderDiscriminants`. -/
theorem exists_mem_heegnerOrderDiscriminants_j_principalRoot_eq {r : ℚ}
    (hr : r ∈ WeierstrassCurve.cmJInvariantsRat) :
    ∃ (n : ℕ) (_ : NeZero n) (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1),
      n ∈ TauCeti.heegnerOrderDiscriminants ∧
      ModularForm.j (principalRoot n hn) = (r : ℂ) := by
  rw [WeierstrassCurve.mem_cmJInvariantsRat] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_three]; norm_num⟩
  · exact ⟨4, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_four]; norm_num⟩
  · exact ⟨7, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_seven]; norm_num⟩
  · exact ⟨8, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_eight]; norm_num⟩
  · exact ⟨11, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_eleven]; norm_num⟩
  · exact ⟨12, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_twelve]; norm_num⟩
  · exact ⟨16, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_sixteen]; norm_num⟩
  · exact ⟨27, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_twenty_seven]; norm_num⟩
  · exact ⟨28, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_twenty_eight]; norm_num⟩
  · exact ⟨19, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_nineteen]; norm_num⟩
  · exact ⟨43, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_forty_three]; norm_num⟩
  · exact ⟨67, ⟨by decide⟩, by decide, by simp, by rw [j_principalRoot_sixty_seven]; norm_num⟩
  · exact ⟨163, ⟨by decide⟩, by decide, by simp,
      by rw [j_principalRoot_one_hundred_sixty_three]; norm_num⟩

private lemma pair_mem_cmJPairs {n : ℕ} [NeZero n]
    (hmem : n ∈ TauCeti.heegnerOrderDiscriminants)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    ∃ v : ℤ, (n, v) ∈ ({(3, 0), (4, 1728), (7, -3375), (8, 8000), (11, -32768),
      (12, 54000), (16, 287496), (19, -884736), (27, -12288000), (28, 16581375),
      (43, -884736000), (67, -147197952000),
      (163, -262537412640768000)} : Finset (ℕ × ℤ)) ∧
      ModularForm.j (principalRoot n hn) = (v : ℂ) := by
  rw [TauCeti.mem_heegnerOrderDiscriminants] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, by rw [j_principalRoot_three]; norm_num⟩
  · exact ⟨1728, by simp, by rw [j_principalRoot_four]; norm_num⟩
  · exact ⟨-3375, by simp, by rw [j_principalRoot_seven]; norm_num⟩
  · exact ⟨8000, by simp, by rw [j_principalRoot_eight]; norm_num⟩
  · exact ⟨-32768, by simp, by rw [j_principalRoot_eleven]; norm_num⟩
  · exact ⟨54000, by simp, by rw [j_principalRoot_twelve]; norm_num⟩
  · exact ⟨287496, by simp, by rw [j_principalRoot_sixteen]; norm_num⟩
  · exact ⟨-884736, by simp, by rw [j_principalRoot_nineteen]; norm_num⟩
  · exact ⟨-12288000, by simp, by rw [j_principalRoot_twenty_seven]; norm_num⟩
  · exact ⟨16581375, by simp, by rw [j_principalRoot_twenty_eight]; norm_num⟩
  · exact ⟨-884736000, by simp, by rw [j_principalRoot_forty_three]; norm_num⟩
  · exact ⟨-147197952000, by simp, by rw [j_principalRoot_sixty_seven]; norm_num⟩
  · exact ⟨-262537412640768000, by simp,
      by rw [j_principalRoot_one_hundred_sixty_three]; norm_num⟩

/-- The singular modulus map `n ↦ j(principalRoot n hn)` is injective on
`TauCeti.heegnerOrderDiscriminants`. -/
theorem injective_j_principalRoot_heegnerOrderDiscriminants :
    Function.Injective fun n : TauCeti.heegnerOrderDiscriminants ↦
      ModularForm.j (@principalRoot n.1
        ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp n.2; omega⟩
        (TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants n.2)) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have : NeZero a := ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp ha; omega⟩
  have : NeZero b := ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp hb; omega⟩
  obtain ⟨va, hva_mem, hva_eq⟩ := pair_mem_cmJPairs ha
    (TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants ha)
  obtain ⟨vb, hvb_mem, hvb_eq⟩ := pair_mem_cmJPairs hb
    (TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants hb)
  have hj_eq : (va : ℂ) = (vb : ℂ) := hva_eq.symm.trans (hab.trans hvb_eq)
  have hv_eq : va = vb := Int.cast_injective hj_eq
  subst hv_eq
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hva_mem hvb_mem
  have hab_eq : a = b := by omega
  exact Subtype.ext hab_eq

/-- The image of `TauCeti.heegnerOrderDiscriminants` under `n ↦ j(principalRoot n hn)` is
precisely the complex cast of `WeierstrassCurve.cmJInvariantsRat`. -/
theorem image_j_principalRoot_heegnerOrderDiscriminants :
    (Set.range fun n : TauCeti.heegnerOrderDiscriminants ↦
      ModularForm.j (@principalRoot n.1
        ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp n.2; omega⟩
        (TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants n.2))) =
      ((Rat.cast : ℚ → ℂ) '' (WeierstrassCurve.cmJInvariantsRat : Set ℚ)) := by
  ext z
  constructor
  · rintro ⟨⟨n, hn_mem⟩, rfl⟩
    have : NeZero n := ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp hn_mem; omega⟩
    exact j_principalRoot_mem_cmJInvariantsRat hn_mem _
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨n, hne, hn, hn_mem, hjn⟩ := exists_mem_heegnerOrderDiscriminants_j_principalRoot_eq hr
    refine ⟨⟨n, hn_mem⟩, ?_⟩
    simp [hjn]

/-- The singular modulus map `n ↦ j(principalRoot n hn)` restricts to a bijection between the
thirteen discriminants `TauCeti.heegnerOrderDiscriminants` and the complex image of
`WeierstrassCurve.cmJInvariantsRat`. -/
theorem bijective_j_principalRoot_heegnerOrderDiscriminants :
    Function.Bijective fun n : TauCeti.heegnerOrderDiscriminants ↦
      (⟨ModularForm.j (@principalRoot n.1
          ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp n.2; omega⟩
          (TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants n.2)),
        have : NeZero n.1 := ⟨by have := TauCeti.mem_heegnerOrderDiscriminants.mp n.2; omega⟩
        j_principalRoot_mem_cmJInvariantsRat n.2 _⟩ :
          ((Rat.cast : ℚ → ℂ) '' (WeierstrassCurve.cmJInvariantsRat : Set ℚ))) := by
  refine ⟨fun a b h ↦ injective_j_principalRoot_heegnerOrderDiscriminants (congrArg Subtype.val h),
    fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨n, hne, hn, hn_mem, hjn⟩ := exists_mem_heegnerOrderDiscriminants_j_principalRoot_eq hr
  exact ⟨⟨n, hn_mem⟩, Subtype.ext (by simp [hjn])⟩

end TauCeti.BinaryQuadraticForm
