module

public import PaperLib.Combinatorics.Additive.AlmostPeriodicity.Basic

import PaperLib.Analysis.BanachLocalTheory.Khintchine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Croot–Sisask $L^p$ and Schoen–Sisask $L^\infty$ Almost-Periodicity Theorems

This module develops the Minkowski $L^p$ triangle inequality for expectation-normalized norms on
finite abelian groups and establishes the unconditional Croot–Sisask $L^p$ and Schoen–Sisask
$L^\infty$ almost-periodicity theorems with iterated translation convolutions.

## Main declarations

* `AddChar.lpNorm_add_le`, `AddChar.lpNorm_sub_le`, `AddChar.lpNorm_sum_le`: Minkowski $L^p$
  triangle inequalities for `AddChar.lpNorm` when `1 ≤ p`.
* `AddChar.lpNorm_indReal`, `AddChar.lpNorm_normInd`: exact $L^p$ norms of indicators and
  probability-normalized indicators.
* `AddChar.crootSisask_lp`, `AddChar.crootSisask_lp_exp`: the Croot–Sisask $L^p$ almost-periodicity
  theorem (both exact doubling-power form and exponential-density form) for convolutions
  `expectConv (normInd A) f` when `A + B` has relative doubling at most `K`.
* `AddChar.supNorm_expectConv_normInd_sub_le`, `AddChar.supNorm_expectConv_iterConv_sub_le`:
  $L^\infty$ stability under single and $k$-fold iterated convolution with `normInd X`.
* `AddChar.schoenSisask_linfty`, `AddChar.schoenSisask_linfty_exp`,
  `AddChar.schoenSisask_linfty_univ`: the Schoen–Sisask $L^\infty$ almost-periodicity theorem with
  iterated translation convolution `iterConv (normInd X) k`, together with its exponential-density
  and full-group specializations.
* `AddChar.crootSisask_lp_zmodFour_witness`, `AddChar.schoenSisask_linfty_zmodFour_witness`,
  `AddChar.schoenSisask_linfty_zmodEight_witness`: explicit non-vacuity witnesses on `ZMod 4` and
  `ZMod 8`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Minkowski $L^p$ Triangle Inequality and Normalized Indicator Norms -/

section LpMinkowski

/-- The expectation $L^p$ norm of the zero function vanishes for `0 < p`. -/
@[simp]
theorem lpNorm_zero {G : Type*} [Fintype G] {p : ℝ} (hp : 0 < p) :
    lpNorm p (0 : G → ℝ) = 0 := by
  simp [lpNorm_def, hp.ne']

/-- Negation invariance of `AddChar.lpNorm`. -/
@[simp]
theorem lpNorm_neg {G : Type*} [Fintype G] (p : ℝ) (f : G → ℝ) :
    lpNorm p (-f) = lpNorm p f := by
  simp [lpNorm_def]

/-- Exact $p$-th power identity `lpNorm p f ^ p = 𝔼 x, |f x| ^ p` for `0 < p`. -/
theorem rpow_lpNorm_eq {G : Type*} [Fintype G] {p : ℝ} (hp : 0 < p) (f : G → ℝ) :
    lpNorm p f ^ p = 𝔼 x : G, |f x| ^ p := by
  rw [← lpNormRel_one_eq_lpNorm, rpow_lpNormRel_eq (fun _ ↦ zero_le_one) hp]
  simp

/-- **Minkowski $L^p$ triangle inequality** for `AddChar.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le {G : Type*} [Fintype G] {p : ℝ} (hp : 1 ≤ p) (f g : G → ℝ) :
    lpNorm p (f + g) ≤ lpNorm p f + lpNorm p g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty G with hG | hG
  · simp [lpNorm_def, hp_pos.ne']
  · have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hGrpow : 0 < (Fintype.card G : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hGpos _
    have hmink := Real.Lp_add_le (Finset.univ : Finset G) f g hp
    have hdiv := div_le_div_of_nonneg_right hmink hGrpow.le
    rw [add_div] at hdiv
    have hnorm : ∀ h : G → ℝ,
        lpNorm p h = (∑ x : G, |h x| ^ p) ^ (1 / p) / (Fintype.card G : ℝ) ^ (1 / p) := by
      intro h
      rw [lpNorm_def, Fintype.expect_eq_sum_div_card, one_div,
        Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hGpos.le]
    have hfg := hnorm (f + g)
    simp only [Pi.add_apply] at hfg
    rw [← hfg, ← hnorm f, ← hnorm g] at hdiv
    exact hdiv

/-- Triangle inequality for the difference `f - g` in `AddChar.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_sub_le {G : Type*} [Fintype G] {p : ℝ} (hp : 1 ≤ p) (f g : G → ℝ) :
    lpNorm p (f - g) ≤ lpNorm p f + lpNorm p g := by
  rw [sub_eq_add_neg]
  exact (lpNorm_add_le hp f (-g)).trans_eq (by rw [lpNorm_neg])

/-- Symmetry of `lpNorm p (f - g)`. -/
theorem lpNorm_sub_comm {G : Type*} [Fintype G] (p : ℝ) (f g : G → ℝ) :
    lpNorm p (f - g) = lpNorm p (g - f) := by
  rw [← lpNorm_neg p (g - f), neg_sub]

/-- Finite-sum Minkowski triangle inequality for `AddChar.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_sum_le {ι G : Type*} [Fintype G] (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (F : ι → G → ℝ) :
    lpNorm p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, lpNorm p (F i) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_zero hp_pos]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lpNorm_add_le hp (F a) (∑ i ∈ s, F i)).trans (add_le_add le_rfl ih)

/-- Exact $L^p$ norm of `AddChar.indReal A` for `0 < p`. -/
theorem lpNorm_indReal {G : Type*} [Fintype G] [DecidableEq G] {p : ℝ} (hp : 0 < p)
    (A : Finset G) :
    lpNorm p (indReal A) = expectMeasure A ^ p⁻¹ := by
  rw [lpNorm_def, ← expect_indReal A]
  congr 1
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [indReal_apply]
  split_ifs
  · simp
  · simp [Real.zero_rpow hp.ne']

/-- Exact $L^p$ norm of `AddChar.normInd A` for nonempty `A` and `0 < p`. -/
theorem lpNorm_normInd {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {p : ℝ} (hp : 0 < p) :
    lpNorm p (normInd A) = expectMeasure A ^ (p⁻¹ - 1) := by
  have hmeas_pos : 0 < expectMeasure A := expectMeasure_pos hA
  have hsmul : normInd A = (expectMeasure A)⁻¹ • indReal A := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, normInd_eq_inv_expectMeasure_mul_indReal]
  rw [hsmul, lpNorm_smul (expectMeasure A)⁻¹ hp.ne', lpNorm_indReal hp A,
    abs_of_pos (inv_pos.mpr hmeas_pos), ← Real.rpow_neg_one (expectMeasure A),
    ← Real.rpow_add hmeas_pos, neg_add_eq_sub]

/-- Right-linearity of `AddChar.expectConv` under subtraction. -/
theorem expectConv_sub_right {G : Type*} [AddCommGroup G] [Fintype G] (f g₁ g₂ : G → ℝ) :
    expectConv f (g₁ - g₂) = expectConv f g₁ - expectConv f g₂ := by
  rw [sub_eq_add_neg, expectConv_add_right, show -g₂ = (-1 : ℝ) • g₂ by ext; simp,
    expectConv_smul_right, show (-1 : ℝ) • expectConv f g₂ = -expectConv f g₂ by ext; simp,
    ← sub_eq_add_neg]

/-- Translation equivariance of `AddChar.expectConv` in its right argument. -/
theorem expectConv_translate_right {G : Type*} [AddCommGroup G] [Fintype G] (t : G) (f g : G → ℝ) :
    expectConv f (translate t g) = translate t (expectConv f g) := by
  rw [expectConv_comm, expectConv_translate_left, expectConv_comm]

/-- Normalized indicator of `-A` equals the reflected normalized indicator of `A`. -/
theorem normInd_neg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)
    (x : G) :
    normInd (-A) x = normInd A (-x) := by
  simp [normInd_apply, Finset.card_neg]

/-- Difference convolution `diffConv (normInd A₁) (normInd A₂)` coincides with
`expectConv (normInd A₁) (normInd (-A₂))`. -/
theorem diffConv_normInd_eq_expectConv_neg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₁ A₂ : Finset G) :
    diffConv (normInd A₁) (normInd A₂) = expectConv (normInd A₁) (normInd (-A₂)) := by
  rw [diffConv_eq_expectConv_neg]
  congr 1
  ext y
  exact (normInd_neg A₂ y).symm

end LpMinkowski

/-! ### Croot–Sisask $L^p$ Almost-Periodicity Theorem -/

section CrootSisaskLp

private lemma rpow_expect_le_expect_rpow_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (z : α → ℝ) (hz : ∀ a ∈ s, 0 ≤ z a) {r : ℝ} (hr : 1 ≤ r) :
    (𝔼 a ∈ s, z a) ^ r ≤ 𝔼 a ∈ s, z a ^ r := by
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let w : α → ℝ := fun _ ↦ (#s : ℝ)⁻¹
  have hw0 : ∀ a ∈ s, 0 ≤ w a := fun _ _ ↦ inv_nonneg.mpr hs_pos.le
  have hw1 : ∑ a ∈ s, w a = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw0 hw1 hz hr
  have hlhs : ∑ a ∈ s, w a * z a = 𝔼 a ∈ s, z a := by
    rw [← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  have hrhs : ∑ a ∈ s, w a * z a ^ r = 𝔼 a ∈ s, z a ^ r := by
    rw [← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hmean

private lemma oddDoubleFactorial_le_two_mul_pow (m : ℕ) :
    TauCeti.oddDoubleFactorial m ≤ (2 * (m : ℝ)) ^ m := by
  rw [TauCeti.oddDoubleFactorial_def]
  calc ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)
      ≤ ∏ _j ∈ Finset.range m, (2 * (m : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
          have hlt : j < m := Finset.mem_range.mp hj
          exact_mod_cast (show 2 * j + 1 ≤ 2 * m by omega)
    _ = (2 * (m : ℝ)) ^ m := by rw [Finset.prod_const, Finset.card_range]

private lemma markov_half_card {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (Φ : α → ℝ) (hΦ : ∀ a ∈ s, 0 ≤ Φ a) {M : ℝ} (hM : 0 ≤ M)
    (hE : 𝔼 a ∈ s, Φ a ≤ M) :
    (#s : ℝ) / 2 ≤ (#(s.filter (fun a ↦ Φ a ≤ 2 * M)) : ℝ) := by
  classical
  let good : Finset α := s.filter (fun a ↦ Φ a ≤ 2 * M)
  let bad : Finset α := s.filter (fun a ↦ ¬ Φ a ≤ 2 * M)
  have hbad_eq : bad = s \ good := by
    ext a
    simp [good, bad, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hpart : #good + #bad = #s := by
    rw [hbad_eq, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s)]
  by_contra hlt
  push Not at hlt
  have hbad_gt : (#s : ℝ) / 2 < (#bad : ℝ) := by
    have hcast : (#good : ℝ) + (#bad : ℝ) = (#s : ℝ) := by exact_mod_cast hpart
    linarith
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hbad_pos : (0 : ℝ) < (#bad : ℝ) := by linarith
  have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbad_pos)
  have hsum_bad : (#bad : ℝ) * (2 * M) < ∑ a ∈ bad, Φ a := by
    have hconst : (#bad : ℝ) * (2 * M) = ∑ _a ∈ bad, (2 * M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hbad_ne fun a ha ↦ ?_
    exact lt_of_not_ge (Finset.mem_filter.mp ha).2
  have hsum_le : ∑ a ∈ bad, Φ a ≤ ∑ a ∈ s, Φ a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) (fun a ha _ ↦ hΦ a ha)
  have htot : ∑ a ∈ s, Φ a ≤ M * (#s : ℝ) := by
    rwa [Finset.expect_eq_sum_div_card, div_le_iff₀ hs_pos] at hE
  have hmul : M * (#s : ℝ) ≤ (#bad : ℝ) * (2 * M) := by
    calc M * (#s : ℝ) = ((#s : ℝ) / 2) * (2 * M) := by ring
      _ ≤ (#bad : ℝ) * (2 * M) := mul_le_mul_of_nonneg_right hbad_gt.le (by positivity)
  linarith

private lemma crootSisask_pointwise_rademacher {r m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p)
    (hp_le : p ≤ (2 * m : ℕ)) (v : Fin r → ℝ) :
    𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p ≤
      (2 * (m : ℝ)) ^ (p / 2) * (∑ i : Fin r, v i ^ 2) ^ (p / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hq : 1 ≤ ((2 * m : ℕ) : ℝ) / p := (one_le_div hp).mpr hp_le
  have hj := rpow_expect_le_expect_rpow_finset (Finset.univ : Finset (Fin r → ℤˣ))
    Finset.univ_nonempty (fun σ ↦ |∑ i : Fin r, σ i • v i| ^ p)
    (fun σ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq
  have hzpow : ∀ σ : Fin r → ℤˣ,
      (|∑ i : Fin r, σ i • v i| ^ p) ^ (((2 * m : ℕ) : ℝ) / p) =
        |∑ i : Fin r, σ i • v i| ^ (2 * m) := fun σ ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  simp_rw [hzpow] at hj
  have hkh := TauCeti.expect_abs_sum_units_smul_pow_two_mul_le m v
  have h2norm : ‖WithLp.toLp 2 v‖ ^ (2 * m) = (∑ i : Fin r, v i ^ 2) ^ m := by
    rw [pow_mul]
    congr 1
    simpa [Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin r ↦ ℝ) (WithLp.toLp 2 v)
  have hodd := oddDoubleFactorial_le_two_mul_pow m
  have hbound : (𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p) ^ (((2 * m : ℕ) : ℝ) / p) ≤
      ((2 * (m : ℝ)) * ∑ i : Fin r, v i ^ 2) ^ m := by
    calc (𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p) ^ (((2 * m : ℕ) : ℝ) / p)
        ≤ 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ (2 * m) := hj
      _ ≤ TauCeti.oddDoubleFactorial m * ‖WithLp.toLp 2 v‖ ^ (2 * m) := hkh
      _ ≤ (2 * (m : ℝ)) ^ m * (∑ i : Fin r, v i ^ 2) ^ m := by
          rw [h2norm]
          exact mul_le_mul_of_nonneg_right hodd (by positivity)
      _ = ((2 * (m : ℝ)) * ∑ i : Fin r, v i ^ 2) ^ m := (mul_pow _ _ m).symm
  have hexp_nn : 0 ≤ 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p :=
    Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hexp_nn _) hbound
    (show 0 ≤ p / ((2 * m : ℕ) : ℝ) by positivity)
  have hlhs : ((𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p) ^
      (((2 * m : ℕ) : ℝ) / p)) ^ (p / ((2 * m : ℕ) : ℝ)) =
      𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ p := by
    rw [← Real.rpow_mul hexp_nn, div_mul_div_cancel₀ hp.ne', div_self h2m_pos.ne', Real.rpow_one]
  have hrhs : (((2 * (m : ℝ)) * ∑ i : Fin r, v i ^ 2) ^ m) ^ (p / ((2 * m : ℕ) : ℝ)) =
      (2 * (m : ℝ)) ^ (p / 2) * (∑ i : Fin r, v i ^ 2) ^ (p / 2) := by
    have hprod_nn : 0 ≤ (2 * (m : ℝ)) * ∑ i : Fin r, v i ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hexp_eq : (m : ℝ) * (p / ((2 * m : ℕ) : ℝ)) = p / 2 := by
      push_cast
      field_simp [hm_pos.ne']
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, hexp_eq,
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rwa [hlhs, hrhs] at hpow

private lemma crootSisask_expect_x_rademacher {G : Type*} [AddCommGroup G] [Fintype G]
    {r m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 2 ≤ p) (hp_le : p ≤ (2 * m : ℕ))
    (f : G → ℝ) (a a' : Fin r → G) :
    𝔼 x : G, 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ p ≤
      (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) * lpNorm p f ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_half : 1 ≤ p / 2 := by linarith
  have hp_half_pos : 0 < p / 2 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let h : Fin r → G → ℝ := fun i x ↦ (f (x - a i) - f (x - a' i)) ^ 2
  have hpt : 𝔼 x : G, 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ p ≤
      (2 * (m : ℝ)) ^ (p / 2) * 𝔼 x : G, (∑ i : Fin r, h i x) ^ (p / 2) := by
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ ↦
      crootSisask_pointwise_rademacher hm hp_pos hp_le fun i ↦ f (x - a i) - f (x - a' i)
  have hsum_lp : 𝔼 x : G, (∑ i : Fin r, h i x) ^ (p / 2) =
      lpNorm (p / 2) (∑ i : Fin r, h i) ^ (p / 2) := by
    rw [rpow_lpNorm_eq hp_half_pos]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hterm : ∀ i : Fin r, lpNorm (p / 2) (h i) ≤ 4 * lpNorm p f ^ 2 := fun i ↦ by
    have heq : lpNorm (p / 2) (h i) = lpNorm p (translate (a i) f - translate (a' i) f) ^ 2 := by
      have hinner : 𝔼 x : G, |h i x| ^ (p / 2) =
          𝔼 x : G, |(translate (a i) f - translate (a' i) f) x| ^ p := by
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        simp only [h, Pi.sub_apply, translate_apply]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      rw [lpNorm_def, hinner, lpNorm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        inv_div, div_eq_mul_inv, mul_comm (2 : ℝ) p⁻¹]
      simp
    have hsub : lpNorm p (translate (a i) f - translate (a' i) f) ≤ 2 * lpNorm p f := by
      calc lpNorm p (translate (a i) f - translate (a' i) f)
          ≤ lpNorm p (translate (a i) f) + lpNorm p (translate (a' i) f) := lpNorm_sub_le hp1 _ _
        _ = lpNorm p f + lpNorm p f := by rw [lpNorm_translate, lpNorm_translate]
        _ = 2 * lpNorm p f := by ring
    rw [heq]
    calc lpNorm p (translate (a i) f - translate (a' i) f) ^ 2
        ≤ (2 * lpNorm p f) ^ 2 :=
          pow_le_pow_left₀ (lpNorm_nonneg _ _) hsub 2
      _ = 4 * lpNorm p f ^ 2 := by ring
  have hmink : lpNorm (p / 2) (∑ i : Fin r, h i) ≤ (r : ℝ) * (4 * lpNorm p f ^ 2) := by
    calc lpNorm (p / 2) (∑ i : Fin r, h i)
        ≤ ∑ i : Fin r, lpNorm (p / 2) (h i) := lpNorm_sum_le Finset.univ hp_half h
      _ ≤ ∑ _i : Fin r, (4 * lpNorm p f ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (r : ℝ) * (4 * lpNorm p f ^ 2) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hrpow : 𝔼 x : G, (∑ i : Fin r, h i x) ^ (p / 2) ≤
      ((4 * (r : ℝ)) * lpNorm p f ^ 2) ^ (p / 2) := by
    rw [hsum_lp]
    have hle := Real.rpow_le_rpow (lpNorm_nonneg _ _) hmink hp_half_pos.le
    simpa [mul_assoc, mul_comm (4 : ℝ) (r : ℝ)] using hle
  calc 𝔼 x : G, 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ p
      ≤ (2 * (m : ℝ)) ^ (p / 2) * 𝔼 x : G, (∑ i : Fin r, h i x) ^ (p / 2) := hpt
    _ ≤ (2 * (m : ℝ)) ^ (p / 2) * ((4 * (r : ℝ)) * lpNorm p f ^ 2) ^ (p / 2) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 * (m : ℝ)) ^ (p / 2) * ((4 * (r : ℝ)) ^ (p / 2) * (lpNorm p f ^ 2) ^ (p / 2)) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
    _ = (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) * lpNorm p f ^ p := by
        have hlpp : (lpNorm p f ^ 2) ^ (p / 2) = lpNorm p f ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (lpNorm_nonneg _ _), Nat.cast_ofNat,
            mul_div_cancel₀ _ two_ne_zero]
        rw [hlpp, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        ring

private lemma expect_avgTrans_eq_expectConv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {r : ℕ} (hr : 1 ≤ r) (f : G → ℝ) (x : G) :
    𝔼 a ∈ Fintype.piFinset (fun _ : Fin r ↦ A), (𝔼 i : Fin r, f (x - a i)) =
      expectConv (normInd A) f x := by
  classical
  have hFin_ne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
  have hAr_card : (#Ar : ℝ) = (#A : ℝ) ^ r := by
    exact_mod_cast Fintype.card_piFinset_const A r
  have hA_ne_zero : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hAr_pos : (0 : ℝ) < (#Ar : ℝ) := by rw [hAr_card]; positivity
  have hsingle : ∀ i : Fin r, 𝔼 a ∈ Ar, f (x - a i) = expectConv (normInd A) f x := fun i ↦ by
    have hsum_fib : ∑ a ∈ Ar, f (x - a i) =
        ∑ y ∈ A, (#(Ar.filter fun a ↦ a i = y) : ℝ) * f (x - y) := by
      have hmaps : ∀ a ∈ Ar, (fun b : Fin r → G ↦ b i) a ∈ A :=
        fun a ha ↦ Fintype.mem_piFinset.mp ha i
      have hfib : (∑ y ∈ A, ∑ a ∈ Ar with a i = y, f (x - a i)) = ∑ a ∈ Ar, f (x - a i) :=
        Finset.sum_fiberwise_of_maps_to hmaps (fun a ↦ f (x - a i))
      rw [← hfib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcongr : ∑ a ∈ Ar with a i = y, f (x - a i) = ∑ _a ∈ Ar with _a i = y, f (x - y) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hfib_card : ∀ y ∈ A, (#(Ar.filter fun a ↦ a i = y) : ℝ) = (#A : ℝ) ^ (r - 1) :=
      fun y hy ↦ by
        exact_mod_cast (show #(Ar.filter fun a ↦ a i = y) = #A ^ (r - 1) by
          simpa only [Fintype.card_fin] using Fintype.card_filter_piFinset_const_eq_of_mem A i hy)
    have hsum_eq : ∑ a ∈ Ar, f (x - a i) = (#A : ℝ) ^ (r - 1) * ∑ y ∈ A, f (x - y) := by
      rw [hsum_fib]
      calc ∑ y ∈ A, (#(Ar.filter fun a ↦ a i = y) : ℝ) * f (x - y)
          = ∑ y ∈ A, (#A : ℝ) ^ (r - 1) * f (x - y) :=
            Finset.sum_congr rfl fun y hy ↦ by rw [hfib_card y hy]
        _ = (#A : ℝ) ^ (r - 1) * ∑ y ∈ A, f (x - y) := (Finset.mul_sum _ _ _).symm
    have hr_split : (#A : ℝ) ^ r = (#A : ℝ) * (#A : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
    have hconv : expectConv (normInd A) f x = (∑ y ∈ A, f (x - y)) / (#A : ℝ) := by
      have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
        Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨hA.choose⟩)
      rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
      have hsumG : ∑ y : G, normInd A y * f (x - y) =
          ((Fintype.card G : ℝ) / (#A : ℝ)) * ∑ y ∈ A, f (x - y) := by
        have hpt : ∀ y : G, normInd A y * f (x - y) =
            if y ∈ A then ((Fintype.card G : ℝ) / (#A : ℝ)) * f (x - y) else 0 := fun y ↦ by
          rw [normInd_apply]
          split_ifs <;> simp
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      rw [hsumG]
      field_simp [hG_pos.ne', hA_ne_zero]
    rw [Finset.expect_eq_sum_div_card, hsum_eq, hAr_card, hr_split, hconv]
    field_simp [hA_ne_zero]
  rw [Finset.expect_comm]
  calc 𝔼 i : Fin r, 𝔼 a ∈ Ar, f (x - a i)
      = 𝔼 _i : Fin r, expectConv (normInd A) f x := Finset.expect_congr rfl fun i _ ↦ hsingle i
    _ = expectConv (normInd A) f x := Finset.expect_const Finset.univ_nonempty _

private lemma crootSisask_expect_avgTrans_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (f : G → ℝ) :
    let r : ℕ := ⌈64 * p * ε⁻¹ ^ 2⌉₊
    let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
    let avgTrans : (Fin r → G) → G → ℝ := fun a x ↦ 𝔼 i : Fin r, f (x - a i)
    𝔼 a ∈ Ar, lpNorm p (avgTrans a - expectConv (normInd A) f) ^ p ≤
      ((ε / 2) ^ p / 2) * lpNorm p f ^ p := by
  classical
  intro r Ar avgTrans
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_half : 1 ≤ p / 2 := by linarith
  have hp_half_pos : 0 < p / 2 := by linarith
  let m : ℕ := ⌈p / 2⌉₊
  have hm_ge : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
  have hm : 1 ≤ m := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hm1
  have hp_le_2m : p ≤ (2 * m : ℕ) := by push_cast; linarith
  have hm_le_p : (m : ℝ) ≤ p := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ p / 2 by positivity)
    dsimp [m]
    linarith
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr1 : 1 ≤ r := hr_pos
  have hr_ge : 64 * p * ε⁻¹ ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hFin_ne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hAr_ne : Ar.Nonempty := hA.piFinset_const
  have hswap : ∀ σ : Fin r → ℤˣ,
      𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G, |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ p =
      𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
        |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ p := fun σ ↦ by
    let swapF : (Fin r → G) × (Fin r → G) → (Fin r → G) × (Fin r → G) := fun q ↦
      (fun i ↦ if σ i = 1 then q.1 i else q.2 i, fun i ↦ if σ i = 1 then q.2 i else q.1 i)
    have hinv : Function.Involutive swapF := fun ⟨a, a'⟩ ↦ by
      ext i <;> by_cases h : σ i = 1 <;> simp [swapF, h]
    let e := hinv.toPerm
    have he_mem : ∀ q ∈ Ar ×ˢ Ar, e q ∈ Ar ×ˢ Ar := fun ⟨a, a'⟩ hq ↦ by
      obtain ⟨ha, ha'⟩ := Finset.mem_product.mp hq
      rw [Finset.mem_product]
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      · by_cases h : σ i = 1 <;> simp [e, swapF, h, Fintype.mem_piFinset.mp ha i,
          Fintype.mem_piFinset.mp ha' i]
      · by_cases h : σ i = 1 <;> simp [e, swapF, h, Fintype.mem_piFinset.mp ha i,
          Fintype.mem_piFinset.mp ha' i]
    have he_sum : ∑ q ∈ Ar ×ˢ Ar,
          𝔼 x : G, |∑ i : Fin r, (f (x - q.1 i) - f (x - q.2 i))| ^ p =
        ∑ q ∈ Ar ×ˢ Ar,
          𝔼 x : G, |∑ i : Fin r, σ i • (f (x - q.1 i) - f (x - q.2 i))| ^ p := by
      refine Finset.sum_bij' (fun q _ ↦ e q) (fun q _ ↦ e q) he_mem he_mem
        (fun q _ ↦ hinv q) (fun q _ ↦ hinv q) fun ⟨a, a'⟩ _ ↦ ?_
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      refine congrArg (fun z : ℝ ↦ |z| ^ p) ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (σ i) with h1 | hn1
      · simp [e, swapF, h1]
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [e, swapF, hn1, hne, Units.smul_def]
    rw [← Finset.expect_product' Ar Ar, ← Finset.expect_product' Ar Ar,
      Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, he_sum]
  have hpair_x : 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G, |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ p ≤
      (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) * lpNorm p f ^ p := by
    have hconst : (𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ p) =
        𝔼 σ : Fin r → ℤˣ, 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ p :=
      (Finset.expect_const (s := (Finset.univ : Finset (Fin r → ℤˣ)))
        Finset.univ_nonempty _).symm.trans (Finset.expect_congr rfl fun σ _ ↦ hswap σ)
    rw [hconst, Finset.expect_comm]
    refine (Finset.expect_le_expect fun a _ ↦ ?_).trans
      (Finset.expect_const hAr_ne _).le
    rw [Finset.expect_comm]
    refine (Finset.expect_le_expect fun a' _ ↦ ?_).trans
      (Finset.expect_const hAr_ne _).le
    rw [Finset.expect_comm]
    exact crootSisask_expect_x_rademacher hm hp hp_le_2m f a a'
  have hpair_lp : 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, lpNorm p (avgTrans a - avgTrans a') ^ p ≤
      ((ε / 2) ^ p / 2) * lpNorm p f ^ p := by
    have hrewrite : ∀ a a' : Fin r → G, lpNorm p (avgTrans a - avgTrans a') ^ p =
        (r : ℝ) ^ (-p) * 𝔼 x : G, |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ p := by
      intro a a'
      rw [rpow_lpNorm_eq hp_pos, Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      have hdiff : (avgTrans a - avgTrans a') x =
          (r : ℝ)⁻¹ * ∑ i : Fin r, (f (x - a i) - f (x - a' i)) := by
        simp only [Pi.sub_apply, avgTrans, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
          div_eq_inv_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_real_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hr_real_pos.le) (abs_nonneg _),
        Real.inv_rpow hr_real_pos.le, Real.rpow_neg hr_real_pos.le]
    simp_rw [hrewrite, ← Finset.mul_expect]
    have hratio : (r : ℝ) ^ (-p) * (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) ≤ (ε / 2) ^ p / 2 := by
      have h8m : 8 * (m : ℝ) / (r : ℝ) ≤ (ε / 2) ^ 2 / 2 := by
        rw [div_le_iff₀ hr_real_pos]
        have h_id : ((ε / 2) ^ 2 / 2) * (64 * p * ε⁻¹ ^ 2) = 8 * p := by
          field_simp [hε.ne']; ring
        have hmul : ((ε / 2) ^ 2 / 2) * (64 * p * ε⁻¹ ^ 2) ≤ ((ε / 2) ^ 2 / 2) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr_ge (by positivity)
        linarith
      have hr_pow : (r : ℝ) ^ (-p) = ((r : ℝ) ^ (-2 : ℝ)) ^ (p / 2) := by
        rw [← Real.rpow_mul hr_real_pos.le]
        congr 1
        ring
      have hprod : (r : ℝ) ^ (-p) * (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) =
          (8 * (m : ℝ) / (r : ℝ)) ^ (p / 2) := by
        rw [hr_pow, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_real_pos.le,
          Real.rpow_natCast]
        field_simp [hr_real_pos.ne']
      rw [hprod]
      calc (8 * (m : ℝ) / (r : ℝ)) ^ (p / 2)
          ≤ ((ε / 2) ^ 2 / 2) ^ (p / 2) := Real.rpow_le_rpow (by positivity) h8m hp_half_pos.le
        _ = ((ε / 2) ^ 2) ^ (p / 2) * (1 / 2 : ℝ) ^ (p / 2) := by
            rw [div_eq_mul_one_div, Real.mul_rpow (sq_nonneg _) (by positivity)]
        _ = (ε / 2) ^ p * (1 / 2 : ℝ) ^ (p / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
              mul_div_cancel₀ _ two_ne_zero]
        _ ≤ (ε / 2) ^ p * (1 / 2 : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_half)
              (by positivity)
        _ = (ε / 2) ^ p / 2 := by rw [Real.rpow_one, mul_one_div]
    calc (r : ℝ) ^ (-p) * 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ p
        ≤ (r : ℝ) ^ (-p) * ((8 * (m : ℝ) * (r : ℝ)) ^ (p / 2) * lpNorm p f ^ p) :=
          mul_le_mul_of_nonneg_left hpair_x (by positivity)
      _ = ((r : ℝ) ^ (-p) * (8 * (m : ℝ) * (r : ℝ)) ^ (p / 2)) * lpNorm p f ^ p := by ring
      _ ≤ ((ε / 2) ^ p / 2) * lpNorm p f ^ p :=
          mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
  have hjensen : ∀ a ∈ Ar, lpNorm p (avgTrans a - expectConv (normInd A) f) ^ p ≤
      𝔼 a' ∈ Ar, lpNorm p (avgTrans a - avgTrans a') ^ p := fun a _ ↦ by
    rw [rpow_lpNorm_eq hp_pos]
    simp_rw [rpow_lpNorm_eq hp_pos]
    rw [Finset.expect_comm]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    have havg : avgTrans a x - expectConv (normInd A) f x =
        𝔼 a' ∈ Ar, (avgTrans a x - avgTrans a' x) := by
      rw [Finset.expect_sub_distrib, Finset.expect_const hAr_ne,
        expect_avgTrans_eq_expectConv hA hr1 f x]
    have habs : |avgTrans a x - expectConv (normInd A) f x| ≤
        𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x| := by
      have hcard_abs : |(#Ar : ℝ)| = (#Ar : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [havg, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div, hcard_abs]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    calc |avgTrans a x - expectConv (normInd A) f x| ^ p
        ≤ (𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
      _ ≤ 𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x| ^ p :=
          rpow_expect_le_expect_rpow_finset Ar hAr_ne _ (fun _ _ ↦ abs_nonneg _) hp1
  exact (Finset.expect_le_expect hjensen).trans hpair_lp

/-- **Croot–Sisask $L^p$ almost-periodicity theorem.** For nonempty subsets `A, B` of a finite
abelian group `G` satisfying `#(A + B) ≤ K * #A` with `1 ≤ K`, any `f : G → ℝ`, `0 < ε`, and
`2 ≤ p`, there exists a nonempty set `X ⊆ B - B` of size at least
`#B / (2 * K ^ ⌈64 * p * ε⁻¹ ^ 2⌉₊)` such that every `t ∈ X` is an `ε`-$L^p$-almost-period of
`expectConv (normInd A) f`. -/
theorem crootSisask_lp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ)) {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (f : G → ℝ) :
    ∃ X : Finset G, X.Nonempty ∧ X ⊆ B - B ∧
      (#B : ℝ) / (2 * K ^ ⌈64 * p * ε⁻¹ ^ 2⌉₊) ≤ (#X : ℝ) ∧
      ∀ t ∈ X, lpNorm p (translate t (expectConv (normInd A) f) - expectConv (normInd A) f) ≤
        ε * lpNorm p f := by
  classical
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let r : ℕ := ⌈64 * p * ε⁻¹ ^ 2⌉₊
  let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
  let avgTrans : (Fin r → G) → G → ℝ := fun a x ↦ 𝔼 i : Fin r, f (x - a i)
  let g : G → ℝ := expectConv (normInd A) f
  have hAr_ne : Ar.Nonempty := hA.piFinset_const
  have hAr_card : (#Ar : ℝ) = (#A : ℝ) ^ r := by
    exact_mod_cast Fintype.card_piFinset_const A r
  have hE := crootSisask_expect_avgTrans_le hA hε hp f
  let M : ℝ := ((ε / 2) ^ p / 2) * lpNorm p f ^ p
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
  have hgood_card := markov_half_card Ar hAr_ne
    (fun a ↦ lpNorm p (avgTrans a - g) ^ p)
    (fun _ _ ↦ Real.rpow_nonneg (lpNorm_nonneg _ _) _) hM_nn hE
  let good : Finset (Fin r → G) :=
    Ar.filter fun a ↦ lpNorm p (avgTrans a - g) ^ p ≤ 2 * M
  have hgood_lp : ∀ a ∈ good, lpNorm p (avgTrans a - g) ≤ (ε / 2) * lpNorm p f := fun a ha ↦ by
    have hpow : lpNorm p (avgTrans a - g) ^ p ≤ ((ε / 2) * lpNorm p f) ^ p := by
      have h2M : 2 * M = ((ε / 2) * lpNorm p f) ^ p := by
        dsimp [M]
        rw [Real.mul_rpow (by positivity) (lpNorm_nonneg _ _)]
        ring
      rw [← h2M]
      exact (Finset.mem_filter.mp ha).2
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg _ _) _) hpow
      (inv_nonneg.mpr hp_pos.le)
    rwa [Real.rpow_rpow_inv (lpNorm_nonneg _ _) hp_pos.ne',
      Real.rpow_rpow_inv (mul_nonneg (by positivity) (lpNorm_nonneg _ _)) hp_pos.ne'] at hle
  have hgood_ge : ((#A : ℝ) ^ r) / 2 ≤ (#good : ℝ) := by
    simpa only [hAr_card] using hgood_card
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hK_pos : 0 < K := by linarith
  have hgood_pos : (0 : ℝ) < (#good : ℝ) := lt_of_lt_of_le (by positivity) hgood_ge
  have hgood_ne : good.Nonempty := Finset.card_pos.mp (by exact_mod_cast hgood_pos)
  let ABr : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A + B)
  let φ : (Fin r → G) × G → (Fin r → G) := fun q i ↦ q.1 i + q.2
  have hAB_ne : (A + B).Nonempty := hA.add hB
  have hABr_ne : ABr.Nonempty := hAB_ne.piFinset_const
  have hABr_card : (#ABr : ℝ) = (#(A + B) : ℝ) ^ r := by
    exact_mod_cast Fintype.card_piFinset_const (A + B) r
  have hmaps : ∀ q ∈ good ×ˢ B, φ q ∈ ABr := fun ⟨a, b⟩ hq ↦ by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    have haAr := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.add_mem_add (haAr i) hb
  have hfib_sum : ∑ s ∈ ABr, (#((good ×ˢ B).filter fun q ↦ φ q = s) : ℝ) =
      (#good : ℝ) * (#B : ℝ) := by
    have hnat : ∑ s ∈ ABr, #((good ×ˢ B).filter fun q ↦ φ q = s) = #(good ×ˢ B) :=
      (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [Finset.card_product] at hnat
    exact_mod_cast hnat
  have hs₀ : ∃ s₀ ∈ ABr, (#B : ℝ) / (2 * K ^ r) ≤
      (#((good ×ˢ B).filter fun q ↦ φ q = s₀) : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hABr_ne hnot
    rw [Finset.sum_const, nsmul_eq_mul, hfib_sum, hABr_card] at hlt
    have hABr_le : (#(A + B) : ℝ) ^ r ≤ K ^ r * (#A : ℝ) ^ r := by
      calc (#(A + B) : ℝ) ^ r ≤ (K * (#A : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hK r
        _ = K ^ r * (#A : ℝ) ^ r := mul_pow K (#A : ℝ) r
    have hupper : (#(A + B) : ℝ) ^ r * ((#B : ℝ) / (2 * K ^ r)) ≤
        ((#A : ℝ) ^ r / 2) * (#B : ℝ) := by
      calc (#(A + B) : ℝ) ^ r * ((#B : ℝ) / (2 * K ^ r))
          ≤ (K ^ r * (#A : ℝ) ^ r) * ((#B : ℝ) / (2 * K ^ r)) :=
            mul_le_mul_of_nonneg_right hABr_le (by positivity)
        _ = ((#A : ℝ) ^ r / 2) * (#B : ℝ) := by field_simp [hK_pos.ne']
    have hlower : ((#A : ℝ) ^ r / 2) * (#B : ℝ) ≤ (#good : ℝ) * (#B : ℝ) :=
      mul_le_mul_of_nonneg_right hgood_ge (by positivity)
    linarith
  obtain ⟨s₀, _, hs₀_ge⟩ := hs₀
  let Bs : Finset G := B.filter fun b ↦ (fun i ↦ s₀ i - b) ∈ good
  have hfib_eq_Bs : #((good ×ˢ B).filter fun q ↦ φ q = s₀) = #Bs := by
    refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ hq
      obtain ⟨hq_mem, hq_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq_mem
      have ha_eq : a = fun i ↦ s₀ i - b := by
        ext i
        have hi : a i + b = s₀ i := congrFun hq_eq i
        exact eq_sub_of_add_eq hi
      exact Finset.mem_filter.mpr ⟨hb, ha_eq ▸ ha⟩
    · intro ⟨a₁, b₁⟩ hq₁ ⟨a₂, b₂⟩ hq₂ hb_eq
      dsimp at hb_eq
      subst hb_eq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      have ha_eq : a₁ = a₂ := by
        ext i
        have hi1 : a₁ i + b₁ = s₀ i := congrFun h1 i
        have hi2 : a₂ i + b₁ = s₀ i := congrFun h2 i
        exact add_right_cancel (hi1.trans hi2.symm)
      subst ha_eq
      rfl
    · intro b hb
      obtain ⟨hbB, hag⟩ := Finset.mem_filter.mp hb
      refine ⟨(fun i ↦ s₀ i - b, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hag, hbB⟩, ?_⟩, rfl⟩
      ext i
      exact sub_add_cancel (s₀ i) b
  have hBs_ge : (#B : ℝ) / (2 * K ^ r) ≤ (#Bs : ℝ) := by
    rwa [← hfib_eq_Bs]
  have hBs_pos : (0 : ℝ) < (#Bs : ℝ) := lt_of_lt_of_le (by positivity) hBs_ge
  have hBs_ne : Bs.Nonempty := Finset.card_pos.mp (by exact_mod_cast hBs_pos)
  let b₀ : G := hBs_ne.choose
  have hb₀ : b₀ ∈ Bs := hBs_ne.choose_spec
  let X : Finset G := Bs.image (fun b ↦ b - b₀)
  refine ⟨X, hBs_ne.image _, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.sub_mem_sub (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb₀).1
  · have hcardX : #X = #Bs :=
      Finset.card_image_of_injective Bs (sub_left_injective)
    exact_mod_cast (by rwa [hcardX])
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    let a : Fin r → G := fun i ↦ s₀ i - b
    let a₀ : Fin r → G := fun i ↦ s₀ i - b₀
    have ha : a ∈ good := (Finset.mem_filter.mp hb).2
    have ha₀ : a₀ ∈ good := (Finset.mem_filter.mp hb₀).2
    have hshift_a : translate b (avgTrans a) = avgTrans s₀ := by
      ext x
      simp only [translate_apply, avgTrans, a]
      refine Finset.expect_congr rfl fun i _ ↦ ?_
      rw [show (x - b) - (s₀ i - b) = x - s₀ i by abel]
    have hshift_a₀ : translate b₀ (avgTrans a₀) = avgTrans s₀ := by
      ext x
      simp only [translate_apply, avgTrans, a₀]
      refine Finset.expect_congr rfl fun i _ ↦ ?_
      rw [show (x - b₀) - (s₀ i - b₀) = x - s₀ i by abel]
    have htrans_eq : translate b₀ (translate (b - b₀) g - g) =
        translate b g - translate b₀ g := by
      ext x
      simp only [translate_apply, Pi.sub_apply]
      rw [show x - b₀ - (b - b₀) = x - b by abel]
    have hsplit : translate b g - translate b₀ g =
        translate b (g - avgTrans a) + translate b₀ (avgTrans a₀ - g) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, translate_apply]
      have h1 : avgTrans a (x - b) = avgTrans s₀ x := congrFun hshift_a x
      have h2 : avgTrans a₀ (x - b₀) = avgTrans s₀ x := congrFun hshift_a₀ x
      linarith
    calc lpNorm p (translate (b - b₀) g - g)
        = lpNorm p (translate b₀ (translate (b - b₀) g - g)) :=
          (lpNorm_translate p b₀ _).symm
      _ = lpNorm p (translate b g - translate b₀ g) := by rw [htrans_eq]
      _ = lpNorm p (translate b (g - avgTrans a) + translate b₀ (avgTrans a₀ - g)) := by
          rw [hsplit]
      _ ≤ lpNorm p (translate b (g - avgTrans a)) + lpNorm p (translate b₀ (avgTrans a₀ - g)) :=
          lpNorm_add_le hp1 _ _
      _ = lpNorm p (avgTrans a - g) + lpNorm p (avgTrans a₀ - g) := by
          rw [lpNorm_translate, lpNorm_translate, lpNorm_sub_comm p g (avgTrans a)]
      _ ≤ (ε / 2) * lpNorm p f + (ε / 2) * lpNorm p f :=
          add_le_add (hgood_lp a ha) (hgood_lp a₀ ha₀)
      _ = ε * lpNorm p f := by ring

/-- Exponential-density form of the Croot–Sisask $L^p$ almost-periodicity theorem, holding
unconditionally for all `0 < ε` and `2 ≤ p` with explicit constant `128`. -/
theorem crootSisask_lp_exp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ)) {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (f : G → ℝ) :
    ∃ X : Finset G, X.Nonempty ∧ X ⊆ B - B ∧
      Real.exp (-128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) * (#B : ℝ) ≤ (#X : ℝ) ∧
      ∀ t ∈ X, lpNorm p (translate t (expectConv (normInd A) f) - expectConv (normInd A) f) ≤
        ε * lpNorm p f := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2K_ge : 2 ≤ 2 * K := by linarith
  have hlog_pos : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  by_cases hε2 : 2 ≤ ε
  · let b₀ : G := hB.choose
    have hb₀ : b₀ ∈ B := hB.choose_spec
    let X : Finset G := B.image (fun b ↦ b - b₀)
    refine ⟨X, hB.image _, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.sub_mem_sub hb hb₀
    · have hexp_le : Real.exp (-128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos_prod : 0 ≤ 128 * p * ε⁻¹ ^ 2 * Real.log (2 * K) := by positivity
        linarith
      have hcardX : (#X : ℝ) = (#B : ℝ) := by
        exact_mod_cast Finset.card_image_of_injective B sub_left_injective
      rw [hcardX]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp_le
    · intro t _
      have hconv : lpNorm p (expectConv (normInd A) f) ≤ lpNorm p f :=
        lpNorm_expectConv_le_right (normInd_nonneg A) (expect_normInd hA) hp1 f
      calc lpNorm p (translate t (expectConv (normInd A) f) - expectConv (normInd A) f)
          ≤ lpNorm p (translate t (expectConv (normInd A) f)) +
              lpNorm p (expectConv (normInd A) f) := lpNorm_sub_le hp1 _ _
        _ = 2 * lpNorm p (expectConv (normInd A) f) := by rw [lpNorm_translate]; ring
        _ ≤ 2 * lpNorm p f := mul_le_mul_of_nonneg_left hconv zero_le_two
        _ ≤ ε * lpNorm p f := mul_le_mul_of_nonneg_right hε2 (lpNorm_nonneg _ _)
  · push Not at hε2
    obtain ⟨X, hX_ne, hX_sub, hX_card, hX_lp⟩ := crootSisask_lp hA hB hK1 hK hε hp f
    refine ⟨X, hX_ne, hX_sub, ?_, hX_lp⟩
    let r : ℕ := ⌈64 * p * ε⁻¹ ^ 2⌉₊
    have hε_inv : 1 / 2 < ε⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hε]
      linarith
    have h64_gt : 32 < 64 * p * ε⁻¹ ^ 2 := by
      have hinv_sq : (1 / 4 : ℝ) < ε⁻¹ ^ 2 := by nlinarith
      nlinarith
    have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
    have hr_le : (r : ℝ) ≤ 128 * p * ε⁻¹ ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 64 * p * ε⁻¹ ^ 2 by positivity)
      have h1_le : 1 ≤ 64 * p * ε⁻¹ ^ 2 := by linarith
      dsimp [r]
      linarith
    have h2_le_2pow : (2 : ℝ) ≤ 2 ^ r := le_self_pow₀ (by norm_num) (by omega)
    have hdenom : 2 * K ^ r ≤ Real.exp (128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) := by
      calc 2 * K ^ r ≤ 2 ^ r * K ^ r := mul_le_mul_of_nonneg_right h2_le_2pow (by positivity)
        _ = (2 * K) ^ r := (mul_pow 2 K r).symm
        _ = Real.exp ((r : ℝ) * Real.log (2 * K)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ Real.exp (128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_right hr_le hlog_pos.le
    have hexp_inv : Real.exp (-128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) =
        (Real.exp (128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    calc Real.exp (-128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) * (#B : ℝ)
        = (#B : ℝ) / Real.exp (128 * p * ε⁻¹ ^ 2 * Real.log (2 * K)) := by
          rw [hexp_inv, div_eq_inv_mul]
      _ ≤ (#B : ℝ) / (2 * K ^ r) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom
      _ ≤ (#X : ℝ) := hX_card

end CrootSisaskLp

/-! ### Schoen–Sisask $L^\infty$ Almost-Periodicity with Iterated Translation -/

section SchoenSisaskLinfty

/-- Single-step $L^\infty$ stability under averaging by `normInd X` over almost-periods. -/
theorem supNorm_expectConv_normInd_sub_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) {F : G → ℝ} {δ : ℝ}
    (hF : ∀ t ∈ X, supNorm (translate t F - F) ≤ δ) :
    supNorm (expectConv (normInd X) F - F) ≤ δ := by
  rw [supNorm_le_iff]
  intro x
  have hdiff : (expectConv (normInd X) F - F) x =
      𝔼 t : G, normInd X t * (translate t F - F) x := by
    rw [Pi.sub_apply, expectConv_apply]
    have hconst : F x = 𝔼 t : G, normInd X t * F x := by
      rw [← Finset.expect_mul, expect_normInd hX, one_mul]
    conv_lhs => rhs; rw [hconst]
    rw [← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    simp only [Pi.sub_apply, translate_apply]
    ring
  have habs : |(expectConv (normInd X) F - F) x| ≤
      𝔼 t : G, |normInd X t * (translate t F - F) x| := by
    have hcard_abs : |(Fintype.card G : ℝ)| = (Fintype.card G : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hdiff, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, hcard_abs]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hpt : ∀ t : G, |normInd X t * (translate t F - F) x| ≤ normInd X t * δ := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (normInd_nonneg X t)]
    by_cases ht : t ∈ X
    · exact mul_le_mul_of_nonneg_left
        ((abs_apply_le_supNorm (translate t F - F) x).trans (hF t ht)) (normInd_nonneg X t)
    · simp [normInd_apply, ht]
  calc |(expectConv (normInd X) F - F) x|
      ≤ 𝔼 t : G, |normInd X t * (translate t F - F) x| := habs
    _ ≤ 𝔼 t : G, normInd X t * δ := Finset.expect_le_expect fun t _ ↦ hpt t
    _ = (𝔼 t : G, normInd X t) * δ := (Finset.expect_mul _ _ _).symm
    _ = δ := by rw [expect_normInd hX, one_mul]

/-- $k$-fold iterated convolution stability in $L^\infty$: if every `t ∈ X` shifts `F` by at most
`δ` in `supNorm`, then `expectConv (iterConv (normInd X) k) F` differs from `F` by at most
`(k : ℝ) * δ` in `supNorm`. -/
theorem supNorm_expectConv_iterConv_sub_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (k : ℕ) {F : G → ℝ} {δ : ℝ}
    (hF : ∀ t ∈ X, supNorm (translate t F - F) ≤ δ) :
    supNorm (expectConv (iterConv (normInd X) k) F - F) ≤ (k : ℝ) * δ := by
  induction k with
  | zero =>
    rw [iterConv_zero, diracProb_expectConv, sub_self, Nat.cast_zero, zero_mul]
    rw [supNorm_le_iff]
    intro x
    simp
  | succ k ih =>
    have hsplit : expectConv (iterConv (normInd X) (k + 1)) F - F =
        expectConv (normInd X) (expectConv (iterConv (normInd X) k) F - F) +
          (expectConv (normInd X) F - F) := by
      rw [iterConv_succ, expectConv_assoc, expectConv_sub_right]
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have htri : supNorm (expectConv (iterConv (normInd X) (k + 1)) F - F) ≤
        supNorm (expectConv (normInd X) (expectConv (iterConv (normInd X) k) F - F)) +
          supNorm (expectConv (normInd X) F - F) := by
      rw [hsplit, supNorm_le_iff]
      intro x
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add (abs_apply_le_supNorm _ x)
        (abs_apply_le_supNorm _ x))
    have hstep1 : supNorm (expectConv (normInd X) (expectConv (iterConv (normInd X) k) F - F)) ≤
        supNorm (expectConv (iterConv (normInd X) k) F - F) := by
      rw [supNorm_le_iff]
      intro x
      exact abs_expectConv_le_supNorm (normInd_nonneg X) (expect_normInd hX) _ x
    have hstep2 := supNorm_expectConv_normInd_sub_le hX hF
    calc supNorm (expectConv (iterConv (normInd X) (k + 1)) F - F)
        ≤ supNorm (expectConv (iterConv (normInd X) k) F - F) + δ :=
          htri.trans (add_le_add hstep1 hstep2)
      _ ≤ (k : ℝ) * δ + δ := add_le_add ih le_rfl
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Schoen–Sisask $L^\infty$ almost-periodicity with iterated translation.** For nonempty subsets
`A₁, A₂, B, S ⊆ G` with `#(A₂ + B) ≤ K * #A₂` (`1 ≤ K`), `0 < ε`, and `1 ≤ k`, there exists a
nonempty set `X ⊆ B - B` satisfying the Croot–Sisask cardinality bound at exponent
`p = max 2 ⌈log (2 / min (#A₁ / #S) 1)⌉₊` and accuracy `ε / (e * k)` such that
`‖μ_X^{(k)} * (μ_{A₁} ∘ μ_{A₂} * 1_S) - (μ_{A₁} ∘ μ_{A₂} * 1_S)‖_∞ ≤ ε`. -/
theorem schoenSisask_linfty {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A₁ A₂ B S : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hB : B.Nonempty) (hS : S.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : (#(A₂ + B) : ℝ) ≤ K * (#A₂ : ℝ))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : Finset G, X.Nonempty ∧ X ⊆ B - B ∧
      (#B : ℝ) / (2 * K ^ (max 1 ⌈64 * (max 2 ⌈Real.log (2 / min ((#A₁ : ℝ) / (#S : ℝ)) 1)⌉₊ : ℝ) *
        (Real.exp 1 * k / ε) ^ 2⌉₊)) ≤ (#X : ℝ) ∧
      supNorm (expectConv (iterConv (normInd X) k)
          (expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) -
        expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) ≤ ε := by
  have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let η : ℝ := min ((#A₁ : ℝ) / (#S : ℝ)) 1
  have hη_pos : 0 < η := lt_min (div_pos hA₁_pos hS_pos) zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_le_ratio : η ≤ (#A₁ : ℝ) / (#S : ℝ) := min_le_left _ _
  let pNat : ℕ := max 2 ⌈Real.log (2 / η)⌉₊
  let p : ℝ := (pNat : ℝ)
  have hp : 2 ≤ p := by dsimp [p, pNat]; exact_mod_cast le_max_left 2 ⌈Real.log (2 / η)⌉₊
  have hp_gt1 : 1 < p := by linarith
  have hlog_le_p : Real.log (2 / η) ≤ p :=
    (Nat.le_ceil _).trans (by dsimp [p, pNat]; exact_mod_cast le_max_right 2 ⌈Real.log (2 / η)⌉₊)
  let ε' : ℝ := ε / (Real.exp 1 * (k : ℝ))
  have hε' : 0 < ε' := div_pos hε (mul_pos (Real.exp_pos 1) hk_pos)
  have hε'_inv : (ε')⁻¹ = Real.exp 1 * (k : ℝ) / ε := by
    simp only [ε', inv_div]
  have hneg_add : -(A₂ + B) = -A₂ + (-B) := by
    ext x
    simp only [Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨s, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, (neg_add a b).symm⟩
    · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, neg_add a b⟩
  have hneg_sub : (-B) - (-B) = B - B := by
    ext t
    simp only [Finset.mem_sub, Finset.mem_neg]
    constructor
    · rintro ⟨b₁', ⟨b₁, hb₁, rfl⟩, b₂', ⟨b₂, hb₂, rfl⟩, rfl⟩
      exact ⟨b₂, hb₂, b₁, hb₁, by abel⟩
    · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      exact ⟨-b₂, ⟨b₂, hb₂, rfl⟩, -b₁, ⟨b₁, hb₁, rfl⟩, by abel⟩
  have hK_neg : (#((-A₂) + (-B)) : ℝ) ≤ K * (#(-A₂) : ℝ) := by
    rw [← hneg_add, Finset.card_neg, Finset.card_neg]
    exact hK
  obtain ⟨X, hX_ne, hX_sub, hX_card, hX_lp⟩ :=
    crootSisask_lp hA₂.neg hB.neg hK1 hK_neg hε' hp (indReal S)
  have hr_pos : 1 ≤ ⌈64 * p * (ε')⁻¹ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hmax_eq : max 1 ⌈64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ =
      ⌈64 * p * (ε')⁻¹ ^ 2⌉₊ := by
    rw [← hε'_inv]
    exact max_eq_right hr_pos
  have hX_card' : (#B : ℝ) / (2 * K ^ (max 1
      ⌈64 * (max 2 ⌈Real.log (2 / η)⌉₊ : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊)) ≤ (#X : ℝ) := by
    have hpNat_cast : (pNat : ℝ) = (max 2 ⌈Real.log (2 / η)⌉₊ : ℝ) := by
      dsimp [pNat]
      push_cast
      rfl
    rw [← hpNat_cast, hmax_eq]
    simpa only [Finset.card_neg] using hX_card
  refine ⟨X, hX_ne, hneg_sub ▸ hX_sub, hX_card', ?_⟩
  let F : G → ℝ := expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)
  let H : G → ℝ := expectConv (normInd (-A₂)) (indReal S)
  have hF_eq : F = expectConv (normInd A₁) H := by
    dsimp [F, H]
    rw [diffConv_normInd_eq_expectConv_neg, expectConv_assoc]
  have hq_conj : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent hp_gt1
  let q : ℝ := Real.conjExponent p
  have hq_pos : 0 < q := hq_conj.right_pos
  have hq_inv : q⁻¹ - 1 = -p⁻¹ := by
    linarith [hq_conj.symm.inv_add_inv_eq_one]
  have hholder_norm : lpNorm q (normInd A₁) * lpNorm p (indReal S) ≤ Real.exp 1 := by
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨hA₁.choose⟩)
    rw [lpNorm_normInd hA₁ hq_pos, lpNorm_indReal (by linarith : 0 < p) S, hq_inv,
      Real.rpow_neg (expectMeasure_nonneg A₁), ← div_eq_inv_mul,
      ← Real.div_rpow (expectMeasure_nonneg S) (expectMeasure_nonneg A₁)]
    have hratio_meas : expectMeasure S / expectMeasure A₁ = (#S : ℝ) / (#A₁ : ℝ) := by
      rw [expectMeasure_def, expectMeasure_def]
      field_simp [hG_pos.ne']
    have hratio_le : (#S : ℝ) / (#A₁ : ℝ) ≤ η⁻¹ := by
      rw [← inv_div (#A₁ : ℝ) (#S : ℝ)]
      exact inv_anti₀ hη_pos hη_le_ratio
    have heta_exp : η⁻¹ ≤ Real.exp p := by
      have h1 : η⁻¹ ≤ 2 / η := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right one_le_two hη_pos.le
      have h2 : 2 / η ≤ Real.exp p := by
        rw [← Real.exp_log (div_pos zero_lt_two hη_pos)]
        exact Real.exp_le_exp.mpr hlog_le_p
      exact h1.trans h2
    calc (expectMeasure S / expectMeasure A₁) ^ p⁻¹
        ≤ (Real.exp p) ^ p⁻¹ :=
          Real.rpow_le_rpow (div_nonneg (expectMeasure_nonneg S) (expectMeasure_nonneg A₁))
            (hratio_meas.symm ▸ hratio_le.trans heta_exp) (inv_nonneg.mpr (by linarith))
      _ = Real.exp 1 := by
          rw [Real.rpow_def_of_pos (Real.exp_pos p), Real.log_exp, mul_inv_cancel₀ (by linarith)]
  have hsup_t : ∀ t ∈ X, supNorm (translate t F - F) ≤ ε / (k : ℝ) := fun t ht ↦ by
    rw [supNorm_le_iff]
    intro x
    have hsub_eq : translate t F - F = expectConv (normInd A₁) (translate t H - H) := by
      rw [hF_eq, ← expectConv_translate_right, expectConv_sub_right]
    rw [hsub_eq]
    calc |expectConv (normInd A₁) (translate t H - H) x|
        ≤ lpNorm q (normInd A₁) * lpNorm p (translate t H - H) :=
          abs_expectConv_le_lpNorm_mul_lpNorm hq_conj.symm _ _ x
      _ ≤ lpNorm q (normInd A₁) * (ε' * lpNorm p (indReal S)) :=
          mul_le_mul_of_nonneg_left (hX_lp t ht) (lpNorm_nonneg _ _)
      _ = ε' * (lpNorm q (normInd A₁) * lpNorm p (indReal S)) := by ring
      _ ≤ ε' * Real.exp 1 := mul_le_mul_of_nonneg_left hholder_norm hε'.le
      _ = ε / (k : ℝ) := by dsimp [ε']; field_simp [hk_pos.ne']
  have hiter := supNorm_expectConv_iterConv_sub_le hX_ne k hsup_t
  rwa [mul_div_cancel₀ _ hk_pos.ne'] at hiter

/-- Exponential-density form of the Schoen–Sisask $L^\infty$ almost-periodicity theorem, holding
unconditionally for all `0 < ε` and `1 ≤ k` with explicit constant `3200`. -/
theorem schoenSisask_linfty_exp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A₁ A₂ B S : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hB : B.Nonempty) (hS : S.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : (#(A₂ + B) : ℝ) ≤ K * (#A₂ : ℝ))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : Finset G, X.Nonempty ∧ X ⊆ B - B ∧
      Real.exp (-3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
        Real.log (2 / min ((#A₁ : ℝ) / (#S : ℝ)) 1) * Real.log (2 * K)) * (#B : ℝ) ≤
        (#X : ℝ) ∧
      supNorm (expectConv (iterConv (normInd X) k)
          (expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) -
        expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) ≤ ε := by
  have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := min ((#A₁ : ℝ) / (#S : ℝ)) 1
  have hη_pos : 0 < η := lt_min (div_pos hA₁_pos hS_pos) zero_lt_one
  have hη_le : η ≤ 1 := min_le_right _ _
  have h2_div_η : 2 ≤ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
  have hL_ge : 1 / 2 < Real.log (2 / η) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    exact lt_of_lt_of_le h1 (Real.log_le_log zero_lt_two h2_div_η)
  have hlogK_pos : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  by_cases hε1 : 1 ≤ ε
  · let b₀ : G := hB.choose
    have hb₀ : b₀ ∈ B := hB.choose_spec
    let X : Finset G := B.image (fun b ↦ b - b₀)
    have hX_ne : X.Nonempty := hB.image _
    refine ⟨X, hX_ne, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.sub_mem_sub hb hb₀
    · have hexp_le : Real.exp (-3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ 3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K) := by
          have hL_nn : 0 ≤ Real.log (2 / η) := by linarith
          positivity
        linarith
      have hcardX : (#X : ℝ) = (#B : ℝ) := by
        exact_mod_cast Finset.card_image_of_injective B sub_left_injective
      rw [hcardX]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp_le
    · rw [supNorm_le_iff]
      intro x
      have hrange : ∀ {μ : G → ℝ} (_hμ_nn : ∀ y, 0 ≤ μ y) (_hμ_sum : 𝔼 y : G, μ y = 1)
          {g : G → ℝ} (_hg0 : ∀ y, 0 ≤ g y) (_hg1 : ∀ y, g y ≤ 1) (y : G),
          0 ≤ expectConv μ g y ∧ expectConv μ g y ≤ 1 := by
        intro μ hμ_nn hμ_sum g hg0 hg1 y
        refine ⟨expectConv_nonneg hμ_nn hg0 y, ?_⟩
        calc expectConv μ g y = 𝔼 z : G, μ z * g (y - z) := rfl
          _ ≤ 𝔼 z : G, μ z * 1 := Finset.expect_le_expect fun z _ ↦
              mul_le_mul_of_nonneg_left (hg1 (y - z)) (hμ_nn z)
          _ = 1 := by simp [hμ_sum]
      have hdiff_nn : ∀ y, 0 ≤ diffConv (normInd A₁) (normInd A₂) y :=
        diffConv_nonneg (normInd_nonneg A₁) (normInd_nonneg A₂)
      have hdiff_sum : 𝔼 y : G, diffConv (normInd A₁) (normInd A₂) y = 1 := by
        rw [expect_diffConv, expect_normInd hA₁, expect_normInd hA₂, mul_one]
      have hF_bd : ∀ y, 0 ≤ expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S) y ∧
          expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S) y ≤ 1 :=
        hrange hdiff_nn hdiff_sum (indReal_nonneg S) (indReal_le_one S)
      have hiter_nn : ∀ y, 0 ≤ iterConv (normInd X) k y :=
        iterConv_nonneg (normInd_nonneg X) k
      have hiter_sum : 𝔼 y : G, iterConv (normInd X) k y = 1 :=
        expect_iterConv (expect_normInd hX_ne) k
      have hKF_bd := hrange hiter_nn hiter_sum (fun y ↦ (hF_bd y).1) (fun y ↦ (hF_bd y).2) x
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith [(hF_bd x).1, (hF_bd x).2, hKF_bd.1, hKF_bd.2]
  · push Not at hε1
    obtain ⟨X, hX_ne, hX_sub, hX_card, hX_sup⟩ :=
      schoenSisask_linfty hA₁ hA₂ hB hS hK1 hK hε hk
    refine ⟨X, hX_ne, hX_sub, ?_, hX_sup⟩
    let pNat : ℕ := max 2 ⌈Real.log (2 / η)⌉₊
    let r : ℕ := max 1 ⌈64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊
    have hp_le_4L : (pNat : ℝ) ≤ 4 * Real.log (2 / η) := by
      rcases le_or_gt ⌈Real.log (2 / η)⌉₊ 2 with h2 | h2
      · have hp2 : pNat = 2 := max_eq_left h2
        rw [hp2]
        norm_num
        linarith
      · have hpm : pNat = ⌈Real.log (2 / η)⌉₊ := max_eq_right h2.le
        rw [hpm]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.log (2 / η) by linarith)
        linarith
    have h1_lt_εinv : 1 < ε⁻¹ := (one_lt_inv₀ hε).mpr hε1
    have h64_gt : 512 < 64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by
      have hp_ge2 : (2 : ℝ) ≤ (pNat : ℝ) := by exact_mod_cast le_max_left 2 _
      have hexp_sq : (4 : ℝ) < (Real.exp 1) ^ 2 := by
        have := Real.exp_one_gt_two
        nlinarith
      have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge
      have hε_sq : (1 : ℝ) < ε⁻¹ ^ 2 := by nlinarith
      have hterm_gt : 4 < (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow]
        calc (4 : ℝ) < (Real.exp 1) ^ 2 := hexp_sq
          _ ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hk_sq
          _ ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 :=
              le_mul_of_one_le_right (by positivity) hε_sq.le
      calc (512 : ℝ) = 64 * 2 * 4 := by norm_num
        _ ≤ 64 * (pNat : ℝ) * 4 := by gcongr
        _ < 64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by gcongr
    have hr_ge1 : 1 ≤ r := le_max_left 1 _
    have hr_eq : r = ⌈64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ :=
      max_eq_right (Nat.ceil_pos.mpr (by linarith))
    have hr_le : (r : ℝ) ≤ 3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
      have hlt := Nat.ceil_lt_add_one
        (show 0 ≤ 64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 by linarith)
      have hexp_sq : (Real.exp 1) ^ 2 < 9 := by
        have h3 := Real.exp_one_lt_three
        have h0 := Real.exp_pos 1
        nlinarith
      have hquad : (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤ 9 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow]
        gcongr
      have hprod_le : 64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤
          2304 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
        have h1 : 64 * (pNat : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤
            64 * (4 * Real.log (2 / η)) * (9 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2) := by
          gcongr
        linarith
      have h1_le_term : 1 ≤ 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
        have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge
        have hε_sq : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h1_lt_εinv.le
        have h2L : (1 : ℝ) ≤ 2 * Real.log (2 / η) := by linarith
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * (2 * Real.log (2 / η)) := by gcongr
          _ = 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by ring
      rw [hr_eq]
      linarith
    have h2_le_2pow : (2 : ℝ) ≤ 2 ^ r := le_self_pow₀ (by norm_num) (by omega)
    have hdenom : 2 * K ^ r ≤
        Real.exp (3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) := by
      calc 2 * K ^ r ≤ 2 ^ r * K ^ r := mul_le_mul_of_nonneg_right h2_le_2pow (by positivity)
        _ = (2 * K) ^ r := (mul_pow 2 K r).symm
        _ = Real.exp ((r : ℝ) * Real.log (2 * K)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ Real.exp (3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_right hr_le hlogK_pos.le
    have hexp_inv : Real.exp (-3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)) =
        (Real.exp (3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hr_cast : r = max 1 ⌈64 * (max 2 ⌈Real.log (2 / η)⌉₊ : ℝ) *
        (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ := by
      dsimp [r, pNat]
      push_cast
      rfl
    calc Real.exp (-3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) *
            (#B : ℝ)
        = (#B : ℝ) / Real.exp (3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
            Real.log (2 / η) * Real.log (2 * K)) := by
          rw [hexp_inv, mul_comm, ← div_eq_mul_inv (#B : ℝ)]
      _ ≤ (#B : ℝ) / (2 * K ^ r) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom
      _ ≤ (#X : ℝ) := by rw [hr_cast]; exact hX_card

/-- Full-group (`B = Finset.univ`) specialization of `AddChar.schoenSisask_linfty_exp`, taking
`K = (expectMeasure A₂)⁻¹` (which reduces to `K = 1` when `A₂ = Finset.univ`) and bounding
`expectMeasure X` directly from below. -/
theorem schoenSisask_linfty_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A₁ A₂ S : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hS : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : Finset G, X.Nonempty ∧
      Real.exp (-3200 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
        Real.log (2 / min ((#A₁ : ℝ) / (#S : ℝ)) 1) *
        Real.log (2 / expectMeasure A₂)) ≤ expectMeasure X ∧
      supNorm (expectConv (iterConv (normInd X) k)
          (expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) -
        expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)) ≤ ε := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨hA₂.choose⟩)
  have hmeas_pos : 0 < expectMeasure A₂ := expectMeasure_pos hA₂
  have hK1 : 1 ≤ (expectMeasure A₂)⁻¹ := (one_le_inv₀ hmeas_pos).mpr (expectMeasure_le_one A₂)
  have hadd_univ : A₂ + (Finset.univ : Finset G) = Finset.univ := by
    ext x
    simp only [Finset.mem_add, Finset.mem_univ, iff_true, true_and]
    obtain ⟨a, ha⟩ := hA₂
    exact ⟨a, ha, x - a, add_sub_cancel a x⟩
  have hK : (#(A₂ + (Finset.univ : Finset G)) : ℝ) ≤ (expectMeasure A₂)⁻¹ * (#A₂ : ℝ) := by
    rw [hadd_univ, Finset.card_univ, expectMeasure_def, inv_div]
    have hA₂_ne : (#A₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA₂.card_ne_zero
    rw [div_mul_cancel₀ _ hA₂_ne]
  obtain ⟨X, hX_ne, _, hX_card, hX_sup⟩ :=
    schoenSisask_linfty_exp hA₁ hA₂ Finset.univ_nonempty hS hK1 hK hε hk
  refine ⟨X, hX_ne, ?_, hX_sup⟩
  rw [Finset.card_univ] at hX_card
  have hdiv := div_le_div_of_nonneg_right hX_card hG_pos.le
  rw [mul_div_cancel_right₀ _ hG_pos.ne', ← expectMeasure_def, ← div_eq_mul_inv] at hdiv
  exact hdiv

end SchoenSisaskLinfty

/-! ### Non-Vacuity Witnesses on `ZMod 4` and `ZMod 8` -/

section Witnesses

private lemma sum_zmodFour (φ : ZMod 4 → ℝ) :
    ∑ y : ZMod 4, φ y = φ 0 + φ 1 + φ 2 + φ 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma normInd_zmodFour_pair_eval :
    normInd ({0, 1} : Finset (ZMod 4)) 0 = 2 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 1 = 2 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 2 = 0 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 3 = 0 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have hcard : #({0, 1} : Finset (ZMod 4)) = 2 := Finset.card_pair h01
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normInd_apply]; split_ifs with h
    · rw [hcard, ZMod.card]; norm_num
    · exact absurd (by decide) h
  · rw [normInd_apply]; split_ifs with h
    · rw [hcard, ZMod.card]; norm_num
    · exact absurd (by decide) h
  · rw [normInd_apply]; split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [normInd_apply]; split_ifs with h
    · exact absurd h (by decide)
    · rfl

private lemma indReal_zmodFour_pair_eval :
    indReal ({0, 1} : Finset (ZMod 4)) 0 = 1 ∧
      indReal ({0, 1} : Finset (ZMod 4)) 1 = 1 ∧
      indReal ({0, 1} : Finset (ZMod 4)) 2 = 0 ∧
      indReal ({0, 1} : Finset (ZMod 4)) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [indReal_apply]; split_ifs with h
    · rfl
    · exact absurd (by decide) h
  · rw [indReal_apply]; split_ifs with h
    · rfl
    · exact absurd (by decide) h
  · rw [indReal_apply]; split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [indReal_apply]; split_ifs with h
    · exact absurd h (by decide)
    · rfl

/-- Non-vacuity witness on `ZMod 4` for `AddChar.crootSisask_lp`: for `A = B = {0, 1}` with
doubling `K = 3 / 2`, proper difference set `B - B ≠ Finset.univ`, and nonzero `f = indReal {0, 1}`,
the Croot–Sisask lemma produces a nonempty set `X ⊆ B - B` of `(1 / 2)`-$L^2$-almost-periods. -/
theorem crootSisask_lp_zmodFour_witness :
    let A : Finset (ZMod 4) := {0, 1}
    let B : Finset (ZMod 4) := {0, 1}
    let f : ZMod 4 → ℝ := indReal A
    B - B ≠ Finset.univ ∧ 0 < lpNorm 2 f ∧
      ∃ X : Finset (ZMod 4), X.Nonempty ∧ X ⊆ B - B ∧
        (#B : ℝ) / (2 * (3 / 2 : ℝ) ^ ⌈64 * (2 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2⌉₊) ≤ (#X : ℝ) ∧
        ∀ t ∈ X, lpNorm 2 (translate t (expectConv (normInd A) f) - expectConv (normInd A) f) ≤
          (1 / 2 : ℝ) * lpNorm 2 f := by
  intro A B f
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hB : B.Nonempty := ⟨0, by simp [B]⟩
  have hne : B - B ≠ Finset.univ := by decide
  have hf_pos : 0 < lpNorm 2 f := by
    rw [lpNorm_indReal zero_lt_two A]
    exact Real.rpow_pos_of_pos (expectMeasure_pos hA) _
  have hK : (#(A + B) : ℝ) ≤ (3 / 2 : ℝ) * (#A : ℝ) := by
    have hAB : A + B = {0, 1, 2} := by decide
    have hcA : #A = 2 := by decide
    have hcAB : #(A + B) = 3 := by rw [hAB]; decide
    rw [hcAB, hcA]
    norm_num
  exact ⟨hne, hf_pos, crootSisask_lp hA hB (by norm_num) hK (by norm_num) le_rfl f⟩

/-- Explicit quantitative $L^\infty$ witness on `ZMod 4`: with `A₁ = A₂ = S = X = {0, 1}`, the
function `F = expectConv (diffConv (normInd A₁) (normInd A₂)) (indReal S)` is non-constant, every
`t ∈ X` shifts `F` by at most `1 / 2` in `supNorm`, and the $2$-fold iterated convolution
satisfies `supNorm (expectConv (iterConv (normInd X) 2) F - F) = 3 / 8`. -/
theorem schoenSisask_linfty_zmodFour_witness :
    let A : Finset (ZMod 4) := {0, 1}
    let F : ZMod 4 → ℝ := expectConv (diffConv (normInd A) (normInd A)) (indReal A)
    F 0 ≠ F 2 ∧
      (∀ t ∈ A, supNorm (translate t F - F) ≤ 1 / 2) ∧
      supNorm (expectConv (iterConv (normInd A) 2) F - F) = 3 / 8 := by
  intro A F
  obtain ⟨hn0, hn1, hn2, hn3⟩ := normInd_zmodFour_pair_eval
  obtain ⟨hi_0, hi_1, hi_2, hi_3⟩ := indReal_zmodFour_pair_eval
  have hdiff_eval : diffConv (normInd A) (normInd A) 0 = 2 ∧
      diffConv (normInd A) (normInd A) 1 = 1 ∧
      diffConv (normInd A) (normInd A) 2 = 0 ∧
      diffConv (normInd A) (normInd A) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (0 : ZMod 4) + 0 = 0 by decide, show (0 : ZMod 4) + 1 = 1 by decide,
        show (0 : ZMod 4) + 2 = 2 by decide, show (0 : ZMod 4) + 3 = 3 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (1 : ZMod 4) + 0 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
        show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (2 : ZMod 4) + 0 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
        show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (3 : ZMod 4) + 0 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
        show (3 : ZMod 4) + 2 = 1 by decide, show (3 : ZMod 4) + 3 = 2 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdiff_eval
  have hF_eval : F 0 = 3 / 4 ∧ F 1 = 3 / 4 ∧ F 2 = 1 / 4 ∧ F 3 = 1 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show F = expectConv (diffConv (normInd A) (normInd A)) (indReal A) from rfl,
        expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (0 : ZMod 4) - 0 = 0 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
        show (0 : ZMod 4) - 2 = 2 by decide, show (0 : ZMod 4) - 3 = 1 by decide,
        hd0, hd1, hd2, hd3, hi_0, hi_1, hi_2, hi_3]
      norm_num
    · rw [show F = expectConv (diffConv (normInd A) (normInd A)) (indReal A) from rfl,
        expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
        show (1 : ZMod 4) - 2 = 3 by decide, show (1 : ZMod 4) - 3 = 2 by decide,
        hd0, hd1, hd2, hd3, hi_0, hi_1, hi_2, hi_3]
      norm_num
    · rw [show F = expectConv (diffConv (normInd A) (normInd A)) (indReal A) from rfl,
        expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (2 : ZMod 4) - 0 = 2 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
        show (2 : ZMod 4) - 2 = 0 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
        hd0, hd1, hd2, hd3, hi_0, hi_1, hi_2, hi_3]
      norm_num
    · rw [show F = expectConv (diffConv (normInd A) (normInd A)) (indReal A) from rfl,
        expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
        show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
        show (3 : ZMod 4) - 2 = 1 by decide, show (3 : ZMod 4) - 3 = 0 by decide,
        hd0, hd1, hd2, hd3, hi_0, hi_1, hi_2, hi_3]
      norm_num
  have hiter_eval : iterConv (normInd A) 2 0 = 1 ∧ iterConv (normInd A) 2 1 = 2 ∧
      iterConv (normInd A) 2 2 = 1 ∧ iterConv (normInd A) 2 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [iterConv_succ, iterConv_one, expectConv_apply, Fintype.expect_eq_sum_div_card,
        ZMod.card, sum_zmodFour,
        show (0 : ZMod 4) - 0 = 0 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
        show (0 : ZMod 4) - 2 = 2 by decide, show (0 : ZMod 4) - 3 = 1 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [iterConv_succ, iterConv_one, expectConv_apply, Fintype.expect_eq_sum_div_card,
        ZMod.card, sum_zmodFour,
        show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
        show (1 : ZMod 4) - 2 = 3 by decide, show (1 : ZMod 4) - 3 = 2 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [iterConv_succ, iterConv_one, expectConv_apply, Fintype.expect_eq_sum_div_card,
        ZMod.card, sum_zmodFour,
        show (2 : ZMod 4) - 0 = 2 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
        show (2 : ZMod 4) - 2 = 0 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
    · rw [iterConv_succ, iterConv_one, expectConv_apply, Fintype.expect_eq_sum_div_card,
        ZMod.card, sum_zmodFour,
        show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
        show (3 : ZMod 4) - 2 = 1 by decide, show (3 : ZMod 4) - 3 = 0 by decide,
        hn0, hn1, hn2, hn3]
      norm_num
  obtain ⟨hF0, hF1, hF2, hF3⟩ := hF_eval
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hiter_eval
  refine ⟨by rw [hF0, hF2]; norm_num, ?_, ?_⟩
  · intro t ht
    rw [supNorm_le_iff]
    intro x
    have ht01 : t = 0 ∨ t = 1 := by simpa [A] using ht
    rcases ht01 with rfl | rfl
    · simp [translate_zero]
    · have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
      rcases hx with rfl | rfl | rfl | rfl
      · rw [Pi.sub_apply, translate_apply, show (0 : ZMod 4) - 1 = 3 by decide, hF3, hF0]
        norm_num
      · rw [Pi.sub_apply, translate_apply, show (1 : ZMod 4) - 1 = 0 by decide, hF0, hF1]
        norm_num
      · rw [Pi.sub_apply, translate_apply, show (2 : ZMod 4) - 1 = 1 by decide, hF1, hF2]
        norm_num
      · rw [Pi.sub_apply, translate_apply, show (3 : ZMod 4) - 1 = 2 by decide, hF2, hF3]
        norm_num
  · have hKF_eval : expectConv (iterConv (normInd A) 2) F 0 = 3 / 8 ∧
        expectConv (iterConv (normInd A) 2) F 1 = 5 / 8 ∧
        expectConv (iterConv (normInd A) 2) F 2 = 5 / 8 ∧
        expectConv (iterConv (normInd A) 2) F 3 = 3 / 8 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
          show (0 : ZMod 4) - 0 = 0 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
          show (0 : ZMod 4) - 2 = 2 by decide, show (0 : ZMod 4) - 3 = 1 by decide,
          hi0, hi1, hi2, hi3, hF0, hF1, hF2, hF3]
        norm_num
      · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
          show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
          show (1 : ZMod 4) - 2 = 3 by decide, show (1 : ZMod 4) - 3 = 2 by decide,
          hi0, hi1, hi2, hi3, hF0, hF1, hF2, hF3]
        norm_num
      · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
          show (2 : ZMod 4) - 0 = 2 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
          show (2 : ZMod 4) - 2 = 0 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
          hi0, hi1, hi2, hi3, hF0, hF1, hF2, hF3]
        norm_num
      · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour,
          show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
          show (3 : ZMod 4) - 2 = 1 by decide, show (3 : ZMod 4) - 3 = 0 by decide,
          hi0, hi1, hi2, hi3, hF0, hF1, hF2, hF3]
        norm_num
    obtain ⟨hK0, hK1, hK2, hK3⟩ := hKF_eval
    refine le_antisymm ?_ ?_
    · rw [supNorm_le_iff]
      intro x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
      rcases hx with rfl | rfl | rfl | rfl
      · rw [Pi.sub_apply, hK0, hF0]; norm_num
      · rw [Pi.sub_apply, hK1, hF1]; norm_num
      · rw [Pi.sub_apply, hK2, hF2]; norm_num
      · rw [Pi.sub_apply, hK3, hF3]; norm_num
    · calc (3 / 8 : ℝ) = |(expectConv (iterConv (normInd A) 2) F - F) 0| := by
            rw [Pi.sub_apply, hK0, hF0]; norm_num
        _ ≤ supNorm (expectConv (iterConv (normInd A) 2) F - F) := abs_apply_le_supNorm _ 0

/-- Non-vacuity witness on `ZMod 8` instantiating `AddChar.schoenSisask_linfty_exp` on genuine
proper subsets `A₁ = A₂ = {0, 1, 2, 3}`, `B = {0, 1}`, and `S = {0, 1, 2}` with doubling
`K = 5 / 4`, `ε = 1 / 2`, and `k = 2`. -/
theorem schoenSisask_linfty_zmodEight_witness :
    let A : Finset (ZMod 8) := {0, 1, 2, 3}
    let B : Finset (ZMod 8) := {0, 1}
    let S : Finset (ZMod 8) := {0, 1, 2}
    B - B ≠ Finset.univ ∧
      ∃ X : Finset (ZMod 8), X.Nonempty ∧ X ⊆ B - B ∧
        Real.exp (-3200 * (2 : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹ ^ 2 *
          Real.log (2 / min ((#A : ℝ) / (#S : ℝ)) 1) * Real.log (2 * (5 / 4 : ℝ))) *
          (#B : ℝ) ≤ (#X : ℝ) ∧
        supNorm (expectConv (iterConv (normInd X) 2)
            (expectConv (diffConv (normInd A) (normInd A)) (indReal S)) -
          expectConv (diffConv (normInd A) (normInd A)) (indReal S)) ≤ 1 / 2 := by
  intro A B S
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hB : B.Nonempty := ⟨0, by simp [B]⟩
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hne : B - B ≠ Finset.univ := by decide
  have hK : (#(A + B) : ℝ) ≤ (5 / 4 : ℝ) * (#A : ℝ) := by
    have hAB : A + B = {0, 1, 2, 3, 4} := by decide
    have hcA : #A = 4 := by decide
    have hcAB : #(A + B) = 5 := by rw [hAB]; decide
    rw [hcAB, hcA]
    norm_num
  exact ⟨hne, schoenSisask_linfty_exp hA hA hB hS (by norm_num) hK (by norm_num) (by norm_num)⟩

end Witnesses

end AddChar
