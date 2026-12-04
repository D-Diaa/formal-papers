/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.KahaneCotype
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Cotype-$p$ Bounds for $\ell_r^N$ and $\ell_1$-Direct Sums

Proves scalar Khintchine lower bounds, cotype-$p$ (`2 ≤ r ≤ p ≤ 4`) for finite-dimensional
`PiLp` spaces `PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)`, and stability of Rademacher
cotype-$p$ under $\ell_1$-direct sums `lp X 1`.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Discrete Jensen inequality for `x ↦ x ^ q` (`1 ≤ q`) over `Fin n → Bool`. -/
theorem bool_mean_rpow_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ ε, 0 ≤ f ε) :
    ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε) ^ q ≤
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε ^ q := by
  let m : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε
  change m ^ q ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε ^ q
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hm_nonneg : 0 ≤ m :=
    mul_nonneg (inv_nonneg.mpr h2pos.le) (Finset.sum_nonneg fun ε _ ↦ hf ε)
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (inv_nonneg.mpr h2pos.le)
      (Finset.sum_nonneg fun ε _ ↦ Real.rpow_nonneg (hf ε) q)
  · rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp [m]
    · let q' : ℝ := q / (q - 1)
      have hpq : q.HolderConjugate q' := by
        refine Real.holderConjugate_iff.mpr ⟨hq_gt, ?_⟩
        dsimp [q']
        have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_gt.ne'
        field_simp [hq0]
        ring
      have hpt : ∀ ε : Fin n → Bool,
          f ε / m ≤ (f ε / m) ^ q / q + 1 / q' := fun ε ↦ by
        have h := Real.young_inequality (f ε / m) (1 : ℝ) hpq
        rw [mul_one, abs_of_nonneg (div_nonneg (hf ε) hm_pos.le), abs_one, Real.one_rpow] at h
        exact h
      have havg : (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε / m ≤
          (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ((f ε / m) ^ q / q + 1 / q') := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hpt ε) ?_
        positivity
      have hlhs : (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε / m = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
        have : (2 ^ n : ℝ)⁻¹ * (∑ ε, f ε) * m⁻¹ = m * m⁻¹ := rfl
        rw [this, mul_inv_cancel₀ hm_pos.ne']
      have hrhs : (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ((f ε / m) ^ q / q + 1 / q') =
          ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε ^ q) / (m ^ q * q) + 1 / q' := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hdiv : ∀ ε : Fin n → Bool, (f ε / m) ^ q / q = f ε ^ q / (m ^ q * q) := fun ε ↦ by
          rw [Real.div_rpow (hf ε) hm_pos.le, div_div]
        rw [Finset.sum_congr rfl fun ε _ ↦ hdiv ε, ← Finset.sum_div, mul_add]
        have hcancel : (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (1 / q')) = 1 / q' := by
          field_simp
        rw [hcancel]
        ring
      rw [hlhs, hrhs] at havg
      have hq' : 1 - 1 / q' = 1 / q := by
        have := hpq.inv_add_inv_eq_one
        simp only [one_div]
        linarith
      have h1 : 1 / q ≤ ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, f ε ^ q) / (m ^ q * q) := by
        linarith
      have hmq_pos : 0 < m ^ q := Real.rpow_pos_of_pos hm_pos q
      have hq_pos : 0 < q := by linarith
      rw [le_div_iff₀ (mul_pos hmq_pos hq_pos)] at h1
      nlinarith [show (1 / q) * (m ^ q * q) = m ^ q by field_simp]

/-- Superadditivity of `x ↦ x ^ q` (`1 ≤ q`) on nonnegative reals. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  let S : ℝ := ∑ i ∈ s, a i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ le_antisymm
      (le_trans (Finset.single_le_sum ha hi) hS0.symm.le) (ha i hi)
    have hsum0 : ∑ i ∈ s, a i ^ q = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [ha0 i hi, Real.zero_rpow (by linarith)]
    rw [hsum0]
    exact Real.rpow_nonneg hS_nonneg q
  · have hpt : ∀ i ∈ s, (a i / S) ^ q ≤ a i / S := fun i hi ↦ by
      refine Real.rpow_le_self_of_le_one (div_nonneg (ha i hi) hS_pos.le) ?_ hq
      exact div_le_one_of_le₀ (Finset.single_le_sum ha hi) hS_pos.le
    have hsum := Finset.sum_le_sum hpt
    have h1 : ∑ i ∈ s, a i / S = 1 := by
      rw [← Finset.sum_div]
      exact div_self hS_pos.ne'
    have h2 : ∑ i ∈ s, (a i / S) ^ q = (∑ i ∈ s, a i ^ q) / S ^ q := by
      have hpt_div : ∀ i ∈ s, (a i / S) ^ q = a i ^ q / S ^ q := fun i hi ↦
        Real.div_rpow (ha i hi) hS_pos.le q
      rw [Finset.sum_congr rfl hpt_div, ← Finset.sum_div]
    rw [h1, h2, div_le_one (Real.rpow_pos_of_pos hS_pos q)] at hsum
    exact hsum

/-- Orthogonality of distinct Rademacher characters over `Fin n → Bool`. -/
theorem sum_boolSign_mul {n : ℕ} (i j : Fin n) :
    ∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j) =
      if i = j then (2 ^ n : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, boolSign_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ε k ↦ if k = i then !(ε k) else ε k
        invFun := fun ε k ↦ if k = i then !(ε k) else ε k
        left_inv := fun ε ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk] }
    have hflip : ∀ ε : Fin n → Bool,
        boolSign (flip ε i) * boolSign (flip ε j) = -(boolSign (ε i) * boolSign (ε j)) := by
      intro ε
      have hi : flip ε i = !(ε i) := by simp [flip]
      have hj : flip ε j = ε j := by simp [flip, Ne.symm hij]
      rw [hi, hj]
      cases ε i <;> cases ε j <;> norm_num [boolSign_true, boolSign_false]
    have hsum := Fintype.sum_equiv flip
      (fun ε ↦ boolSign (flip ε i) * boolSign (flip ε j))
      (fun ε ↦ boolSign (ε i) * boolSign (ε j)) (fun _ ↦ rfl)
    have hneg : ∑ ε : Fin n → Bool, boolSign (flip ε i) * boolSign (flip ε j) =
        -(∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) := by
      rw [Finset.sum_congr rfl fun ε _ ↦ hflip ε, Finset.sum_neg_distrib]
    linarith

/-- Rademacher $L_2$ orthogonality: $2^{-n} \sum_\varepsilon (\sum_i \varepsilon_i a_i)^2
= \sum_i a_i^2$. -/
theorem rademacher_l2_scalar {n : ℕ} (a : Fin n → ℝ) :
    (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, (∑ i : Fin n, boolSign (ε i) * a i) ^ 2 =
      ∑ i : Fin n, a i ^ 2 := by
  have hsq : ∀ ε : Fin n → Bool, (∑ i : Fin n, boolSign (ε i) * a i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (boolSign (ε i) * boolSign (ε j)) * (a i * a j) := by
    intro ε
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl fun ε _ ↦ hsq ε, Finset.sum_comm]
  have hswap : ∑ i : Fin n, ∑ ε : Fin n → Bool, ∑ j : Fin n,
        (boolSign (ε i) * boolSign (ε j)) * (a i * a j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) * (a i * a j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
  rw [hswap]
  have hdiag : ∀ i : Fin n, ∑ j : Fin n,
      (∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) * (a i * a j) =
      (2 ^ n : ℝ) * a i ^ 2 := fun i ↦ by
    have : ∀ j : Fin n, (∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) * (a i * a j) =
        if j = i then (2 ^ n : ℝ) * a i ^ 2 else 0 := fun j ↦ by
      rw [sum_boolSign_mul i j]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij, Ne.symm hij]
    rw [Finset.sum_congr rfl fun j _ ↦ this j, Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, ← Finset.mul_sum]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  field_simp

/-- Scalar Khintchine $L_r$-$L_2$ lower bound (`2 ≤ r`):
$\left(\sum_i a_i^2\right)^{r/2} \le 2^{-n} \sum_\varepsilon |\sum_i \varepsilon_i a_i|^r$. -/
theorem khintchine_lower_scalar {n : ℕ} {r : ℝ} (hr : 2 ≤ r) (a : Fin n → ℝ) :
    (∑ i : Fin n, a i ^ 2) ^ (r / 2) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, |∑ i : Fin n, boolSign (ε i) * a i| ^ r := by
  have hq : 1 ≤ r / 2 := by linarith
  have hj := bool_mean_rpow_le hq (fun ε ↦ (∑ i : Fin n, boolSign (ε i) * a i) ^ 2)
    (fun _ ↦ sq_nonneg _)
  rw [rademacher_l2_scalar] at hj
  refine le_trans hj ?_
  gcongr with ε
  have h2 : (2 : ℝ) * (r / 2) = r := by ring
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), h2]

private theorem piLp_rpow_apply_sum {N n : ℕ} {r : ℝ}
    (x : Fin n → PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)) (ε : Fin n → Bool) (j : Fin N) :
    (rademacherSum x ε) j = ∑ i : Fin n, boolSign (ε i) * x i j := by
  rw [rademacherSum_def]
  have hadd : ∀ (s : Finset (Fin n))
      (f : Fin n → PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hadd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]

/-- Cotype-$r$ bound (`2 ≤ r`) for `PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)`
with constant `1`. -/
theorem piLp_cotype_self {N n : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (x : Fin n → PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)) :
    ∑ i : Fin n, ‖x i‖ ^ r ≤
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ r := by
  have hr1 : 1 ≤ r := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr1⟩
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hnorm_pow : ∀ y : PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ),
      ‖y‖ ^ r = ∑ j : Fin N, |y j| ^ r := fun y ↦ by
    rw [PiLp.norm_eq_sum (by simp [htoReal]; linarith)]
    simp only [htoReal, Real.norm_eq_abs, one_div]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ by positivity), inv_mul_cancel₀ (by linarith),
      Real.rpow_one]
  calc ∑ i : Fin n, ‖x i‖ ^ r
      = ∑ i : Fin n, ∑ j : Fin N, |x i j| ^ r := Finset.sum_congr rfl fun i _ ↦ hnorm_pow (x i)
    _ = ∑ j : Fin N, ∑ i : Fin n, (|x i j| ^ (2 : ℝ)) ^ (r / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
    _ ≤ ∑ j : Fin N, (∑ i : Fin n, x i j ^ 2) ^ (r / 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := sum_rpow_le_rpow_sum (Finset.univ : Finset (Fin n)) (by linarith : 1 ≤ r / 2)
          (fun i ↦ x i j ^ 2) (fun i _ ↦ sq_nonneg _)
        simpa [sq_abs] using h
    _ ≤ ∑ j : Fin N, (2 ^ n : ℝ)⁻¹ *
          ∑ ε : Fin n → Bool, |∑ i : Fin n, boolSign (ε i) * x i j| ^ r :=
        Finset.sum_le_sum fun j _ ↦ khintchine_lower_scalar hr (fun i ↦ x i j)
    _ = (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool,
          ∑ j : Fin N, |(rademacherSum x ε) j| ^ r := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [piLp_rpow_apply_sum]
    _ = (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ r := by
        congr 1
        refine Finset.sum_congr rfl fun ε _ ↦ (hnorm_pow (rademacherSum x ε)).symm

/-- Cotype-$p$ bound (`2 ≤ r ≤ p ≤ 4`) for `PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)`
against the `L_1` Rademacher average with universal constant `6`. -/
theorem piLp_cotype_l1 {N n : ℕ} {r p : ℝ} (hr : 2 ≤ r) (hrp : r ≤ p) (hp4 : p ≤ 4)
    (x : Fin n → PiLp (ENNReal.ofReal r) (fun _ : Fin N ↦ ℝ)) :
    (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) ≤
      6 * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖) := by
  have hr_pos : 0 < r := by linarith
  have hp_pos : 0 < p := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr1⟩
  have hstep1 : (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) ≤
      (∑ i : Fin n, ‖x i‖ ^ r) ^ (1 / r) := by
    have hq : 1 ≤ p / r := (one_le_div hr_pos).mpr hrp
    have hpow := sum_rpow_le_rpow_sum (Finset.univ : Finset (Fin n)) hq
      (fun i ↦ ‖x i‖ ^ r) (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
    have hrewrite : ∑ i : Fin n, (‖x i‖ ^ r) ^ (p / r) = ∑ i : Fin n, ‖x i‖ ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr_pos.ne']
    rw [hrewrite] at hpow
    have h1 : (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) ≤
        ((∑ i : Fin n, ‖x i‖ ^ r) ^ (p / r)) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        hpow (by positivity)
    refine le_trans h1 ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)]
    have hpr : p / r * (1 / p) = 1 / r := by field_simp
    rw [hpr]
  have hstep2 : (∑ i : Fin n, ‖x i‖ ^ r) ^ (1 / r) ≤
      ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ r) ^ (1 / r) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
      (piLp_cotype_self hr x) (by positivity)
  have h2pow_nonneg : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  have hmean_r_nonneg : 0 ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ r :=
    mul_nonneg h2pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
  have hmean_4_nonneg : 0 ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4 :=
    mul_nonneg h2pow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
  have hstep3 : ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ r) ^ (1 / r) ≤
      ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4) ^ ((1 : ℝ) / 4) := by
    have hq : 1 ≤ 4 / r := (one_le_div hr_pos).mpr (le_trans hrp hp4)
    have hj := bool_mean_rpow_le hq (fun ε ↦ ‖rademacherSum x ε‖ ^ r)
      (fun ε ↦ Real.rpow_nonneg (norm_nonneg _) r)
    have hr4 : ∀ ε : Fin n → Bool, (‖rademacherSum x ε‖ ^ r) ^ (4 / r) =
        ‖rademacherSum x ε‖ ^ 4 := fun ε ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr_pos.ne', ← Real.rpow_natCast]
      norm_num
    rw [Finset.sum_congr rfl fun ε _ ↦ hr4 ε] at hj
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmean_r_nonneg (4 / r)) hj
      (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hmean_r_nonneg] at hpow
    have hexp : 4 / r * (1 / 4) = 1 / r := by field_simp
    rwa [hexp] at hpow
  have hstep4 : ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
      6 * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖) := by
    let E1 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖
    let E2 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 2
    let E4 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4
    change E4 ^ ((1 : ℝ) / 4) ≤ 6 * E1
    have hl42 : Real.sqrt E4 ≤ 3 * E2 := kahane_l4_l2 x
    have hl21 : Real.sqrt E2 ≤ 3 * E1 := kahane_l2_l1 x
    have hE2_nonneg : 0 ≤ E2 :=
      mul_nonneg h2pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hE2_le : E2 ≤ 9 * E1 ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg E2) hl21 2
      rw [Real.sq_sqrt hE2_nonneg] at hsq
      linarith [show (3 * E1) ^ 2 = 9 * E1 ^ 2 by ring]
    have hsqrtE4 : Real.sqrt E4 ≤ 27 * E1 ^ 2 := by linarith
    have hsqrt2 : Real.sqrt (Real.sqrt E4) ≤ Real.sqrt (27 * E1 ^ 2) :=
      Real.sqrt_le_sqrt hsqrtE4
    have hE4_eq : E4 ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt E4) := by
      have hE4_nn : 0 ≤ E4 := hmean_4_nonneg
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hE4_nn]
      norm_num
    have hE1_nonneg : 0 ≤ E1 :=
      mul_nonneg h2pow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have h27 : Real.sqrt (27 * E1 ^ 2) ≤ 6 * E1 := by
      have hsub : 27 * E1 ^ 2 ≤ (6 * E1) ^ 2 := by
        have : (6 * E1) ^ 2 - 27 * E1 ^ 2 = 9 * E1 ^ 2 := by ring
        nlinarith [sq_nonneg E1]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsub⟩
    rw [hE4_eq]
    exact le_trans hsqrt2 h27
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Cotype-$p$ (`1 ≤ p`) is preserved under `lp X 1` direct sums against the `L_1` Rademacher
average. -/
theorem lp_one_cotype_l1 {α : Type*} {X : α → Type*}
    [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    {n : ℕ} {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hcotype : ∀ m (y : Fin n → X m),
      (∑ i : Fin n, ‖y i‖ ^ p) ^ (1 / p) ≤
        K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum y ε‖))
    (x : Fin n → lp X 1) :
    (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) ≤
      K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have htoReal_pos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact hp_pos
  have hfin : ∀ F : Finset α,
      (∑ i : Fin n, (∑ m ∈ F, ‖(x i) m‖) ^ p) ^ (1 / p) ≤
        K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖) := by
    intro F
    let v : α → PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) := fun m ↦
      (WithLp.equiv _ _).symm (fun i ↦ ‖(x i) m‖)
    have hv_norm : ∀ m : α, ‖v m‖ = (∑ i : Fin n, ‖(x i) m‖ ^ p) ^ (1 / p) := fun m ↦ by
      rw [PiLp.norm_eq_sum htoReal_pos]
      simp only [htoReal, Real.norm_eq_abs, abs_norm, one_div, v, WithLp.equiv_symm_apply]
    have hsum_v_norm : ‖∑ m ∈ F, v m‖ = (∑ i : Fin n, (∑ m ∈ F, ‖(x i) m‖) ^ p) ^ (1 / p) := by
      rw [PiLp.norm_eq_sum htoReal_pos]
      simp only [htoReal, one_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (∑ m ∈ F, v m) i = ∑ m ∈ F, ‖(x i) m‖ := by
        have hadd : ∀ (s : Finset α) (f : α → PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)),
            (∑ m ∈ s, f m) i = ∑ m ∈ s, f m i := fun s f ↦ by
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
        exact hadd F v
      rw [hcoord, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    have htri : ‖∑ m ∈ F, v m‖ ≤ ∑ m ∈ F, ‖v m‖ := norm_sum_le F v
    rw [hsum_v_norm] at htri
    have hcoord : ∀ (m : α) (ε : Fin n → Bool),
        (rademacherSum x ε) m = rademacherSum (fun i ↦ (x i) m) ε := fun m ε ↦ by
      rw [rademacherSum_def, rademacherSum_def]
      have hadd : ∀ (s : Finset (Fin n)) (f : Fin n → lp X 1),
          (∑ i ∈ s, f i) m = ∑ i ∈ s, (f i) m := fun s f ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
      rw [hadd]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply]
    have hterm : ∀ m ∈ F, ‖v m‖ ≤
        K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖(rademacherSum x ε) m‖) := fun m _ ↦ by
      rw [hv_norm m]
      refine le_trans (hcotype m (fun i ↦ (x i) m)) ?_
      gcongr with ε
      rw [hcoord m ε]
    have hbound : ∑ m ∈ F, ‖v m‖ ≤
        K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ∑ m ∈ F, ‖(rademacherSum x ε) m‖) := by
      calc ∑ m ∈ F, ‖v m‖
          ≤ ∑ m ∈ F, K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖(rademacherSum x ε) m‖) :=
            Finset.sum_le_sum hterm
        _ = K * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ∑ m ∈ F, ‖(rademacherSum x ε) m‖) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    refine le_trans htri (le_trans hbound ?_)
    gcongr with ε
    have hhas : HasSum (fun m ↦ ‖(rademacherSum x ε) m‖) ‖rademacherSum x ε‖ := by
      simpa using lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (rademacherSum x ε)
    exact sum_le_hasSum F (fun _ _ ↦ norm_nonneg _) hhas
  have hhas_i : ∀ i : Fin n, HasSum (fun m ↦ ‖(x i) m‖) ‖x i‖ := fun i ↦ by
    simpa using lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (x i)
  have htend_sum : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun F : Finset α ↦ ∑ i ∈ s, (∑ m ∈ F, ‖(x i) m‖) ^ p)
        Filter.atTop (nhds (∑ i ∈ s, ‖x i‖ ^ p)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Filter.Tendsto.add ?_ ih
      exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hp_pos.le).continuousAt.tendsto.comp
        (hhas_i a)
  have htend : Filter.Tendsto (fun F : Finset α ↦ (∑ i : Fin n, (∑ m ∈ F, ‖(x i) m‖) ^ p) ^ (1 / p))
      Filter.atTop (nhds ((∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p))) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by positivity)).continuousAt.tendsto.comp
      (htend_sum Finset.univ)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

end JohnsonSzankowski

end NormedSpace
