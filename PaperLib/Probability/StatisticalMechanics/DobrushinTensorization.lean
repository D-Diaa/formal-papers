module

public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Marton–Dobrushin Relative-Entropy Tensorization on Boolean Product Spaces

Two-point Boolean Pinsker and reverse-Pinsker inequalities, prefix-summed marginal chain-rule
disintegration on finite Boolean hypercubes, Marton's relative-entropy approximate tensorization
under Dobrushin uniqueness and bounded single-site flip ratios (K. Marton, *Ann. Probab.* **47**
(2019), no. 5, Theorem 1; H. Sambale and A. Sinulis, *Bernoulli* **26** (2020), no. 3, Theorem
2.1), the general discrete logarithmic Sobolev inequality for Dobrushin Boolean spin systems, and
an interacting two-spin non-vacuity witness.

## Main declarations

* `ProbabilityTheory.two_mul_tvDistVec_sq_le_bool_kl`,
  `ProbabilityTheory.bool_kl_le_two_div_mul_tvDistVec_sq`: Boolean Pinsker and reverse-Pinsker
  bounds.
* `ProbabilityTheory.dobrushin_kl_le_sum_cond_kl`: Marton's relative-entropy approximate
  tensorization on `{0, 1}^V`.
* `ProbabilityTheory.dobrushin_entropy_sq_le_sum_flip_sq`: discrete logarithmic Sobolev inequality
  for general Dobrushin Boolean spin systems with bounded single-site flip ratios.
* `ProbabilityTheory.dobrushin_entropy_sq_twoSpin_witness`: interacting two-spin
  non-vacuity witness.
-/

public section

open Finset
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Two-point Boolean Pinsker, reverse-Pinsker, and Bernoulli entropy helpers -/

private lemma two_mul_sq_sub_le_bin_kl {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let φ : ℝ → ℝ := fun x ↦
    x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) - 2 * (x - q) ^ 2
  let φ' : ℝ → ℝ := fun x ↦ Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)
  let φ'' : ℝ → ℝ := fun x ↦ x⁻¹ + (1 - x)⁻¹ - 4
  have hφ_q : φ q = 0 := by simp [φ, div_self hq0.ne', div_self h1q.ne']
  have hφ'_q : φ' q = 0 := by simp [φ', div_self hq0.ne', div_self h1q.ne']
  have hderiv1 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt φ (φ' x) x := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hd1 : HasDerivAt (fun w ↦ w * Real.log (w / q)) (Real.log (x / q) + 1) x :=
      ((hasDerivAt_id x).mul (((hasDerivAt_id x).div_const q).log
        (div_pos hx0 hq0).ne')).congr_deriv (by simp only [id_eq]; field_simp [hx0.ne', hq0.ne'])
    have hd2 : HasDerivAt (fun w ↦ (1 - w) * Real.log ((1 - w) / (1 - q)))
        (-Real.log ((1 - x) / (1 - q)) - 1) x := by
      have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hsub.mul ((hsub.div_const (1 - q)).log (div_pos h1x h1q).ne')).congr_deriv
        (by field_simp [h1x.ne', h1q.ne']; ring)
    have hd3 : HasDerivAt (fun w ↦ 2 * (w - q) ^ 2) (4 * (x - q)) x :=
      ((((hasDerivAt_id x).sub_const q).pow 2).const_mul (2 : ℝ)).congr_deriv
        (by simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one, pow_one]; ring)
    exact ((hd1.add hd2).sub hd3).congr_deriv (by dsimp only [φ']; ring)
  have hderiv2 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt φ' (φ'' x) x := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hd1 : HasDerivAt (fun w ↦ Real.log (w / q)) x⁻¹ x :=
      (((hasDerivAt_id x).div_const q).log (div_pos hx0 hq0).ne').congr_deriv
        (by simp only [id_eq]; field_simp [hx0.ne', hq0.ne'])
    have hd2 : HasDerivAt (fun w ↦ Real.log ((1 - w) / (1 - q))) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((hsub.div_const (1 - q)).log (div_pos h1x h1q).ne').congr_deriv
        (by field_simp [h1x.ne', h1q.ne'])
    have hd3 : HasDerivAt (fun w ↦ 4 * (w - q)) 4 x :=
      (((hasDerivAt_id x).sub_const q).const_mul 4).congr_deriv (by simp)
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by dsimp only [φ'']; ring)
  have hφ''_nn (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ φ'' x := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    rw [show φ'' x = (2 * x - 1) ^ 2 / (x * (1 - x)) by
      dsimp only [φ'']; field_simp [hx0.ne', h1x.ne']; ring]
    positivity
  suffices 0 ≤ φ p by dsimp only [φ] at this; linarith
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope φ φ' hpq
      (fun x hx ↦
        (hderiv1 x (hp0.trans_le hx.1) (hx.2.trans_lt hq1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv1 x (hp0.trans hx.1) (hx.2.trans hq1))
    obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc.2
      (fun x hx ↦ (hderiv2 x (hp0.trans (hc.1.trans_le hx.1))
        (hx.2.trans_lt hq1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv2 x (hp0.trans (hc.1.trans hx.1)) (hx.2.trans hq1))
    rw [eq_div_iff (sub_pos.mpr hpq).ne', hφ_q] at hsc
    rw [eq_div_iff (sub_pos.mpr hc.2).ne', hφ'_q] at hsd
    have hd_nn := hφ''_nn d (hp0.trans (hc.1.trans hd.1)) (hd.2.trans hq1)
    have hc_np : φ' c ≤ 0 := by linarith [mul_nonneg hd_nn (sub_pos.mpr hc.2).le]
    linarith [mul_nonpos_of_nonpos_of_nonneg hc_np (sub_pos.mpr hpq).le]
  · rw [hφ_q]
  · obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope φ φ' hqp
      (fun x hx ↦
        (hderiv1 x (hq0.trans_le hx.1) (hx.2.trans_lt hp1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv1 x (hq0.trans hx.1) (hx.2.trans hp1))
    obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc.1
      (fun x hx ↦ (hderiv2 x (hq0.trans_le hx.1)
        (hx.2.trans_lt (hc.2.trans hp1))).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv2 x (hq0.trans hx.1) (hx.2.trans (hc.2.trans hp1)))
    rw [eq_div_iff (sub_pos.mpr hqp).ne', hφ_q] at hsc
    rw [eq_div_iff (sub_pos.mpr hc.1).ne', hφ'_q] at hsd
    have hd_nn := hφ''_nn d (hq0.trans hd.1) (hd.2.trans (hc.2.trans hp1))
    have hc_nn : 0 ≤ φ' c := by linarith [mul_nonneg hd_nn (sub_pos.mpr hc.1).le]
    linarith [mul_nonneg hc_nn (sub_pos.mpr hqp).le]

/-- **Boolean Pinsker inequality**: for strictly positive probability laws `P, Q : Bool → ℝ`,
`2 * d_TV(P, Q)^2 ≤ ∑ u, P u * log(P u / Q u)`. -/
theorem two_mul_tvDistVec_sq_le_bool_kl {P Q : Bool → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) (hP_pos : ∀ u, 0 < P u) (hQ_pos : ∀ u, 0 < Q u) :
    2 * tvDistVec P Q ^ 2 ≤ ∑ u : Bool, P u * Real.log (P u / Q u) := by
  have hPs : P true + P false = 1 := by simpa [Fintype.sum_bool] using hP.sum_eq_one
  have hQs : Q true + Q false = 1 := by simpa [Fintype.sum_bool] using hQ.sum_eq_one
  rw [tvDistVec_bool_eq_abs_true hP hQ, sq_abs, Fintype.sum_bool,
    show P false = 1 - P true by linarith, show Q false = 1 - Q true by linarith]
  exact two_mul_sq_sub_le_bin_kl (hP_pos true) (by linarith [hP_pos false])
    (hQ_pos true) (by linarith [hQ_pos false])

/-- **Boolean reverse-Pinsker inequality**: if `P, Q : Bool → ℝ` are probability laws with `P > 0`
and `Q u ≥ δ > 0` for all `u : Bool`, then `∑ u, P u * log(P u / Q u) ≤ (2 / δ) * d_TV(P, Q)^2`. -/
theorem bool_kl_le_two_div_mul_tvDistVec_sq {P Q : Bool → ℝ} {δ : ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) (hP_pos : ∀ u, 0 < P u) (hδ : 0 < δ) (hQ_ge : ∀ u, δ ≤ Q u) :
    ∑ u : Bool, P u * Real.log (P u / Q u) ≤ (2 / δ) * tvDistVec P Q ^ 2 := by
  have hQ_pos (u : Bool) : 0 < Q u := lt_of_lt_of_le hδ (hQ_ge u)
  have hPs : P true + P false = 1 := by simpa [Fintype.sum_bool] using hP.sum_eq_one
  have hQs : Q true + Q false = 1 := by simpa [Fintype.sum_bool] using hQ.sum_eq_one
  have hlog (u : Bool) : P u * Real.log (P u / Q u) ≤ P u * (P u / Q u - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hP_pos u) (hQ_pos u)))
      (hP_pos u).le
  rw [tvDistVec_bool_eq_abs_true hP hQ, sq_abs, Fintype.sum_bool]
  calc P true * Real.log (P true / Q true) + P false * Real.log (P false / Q false)
      ≤ P true * (P true / Q true - 1) + P false * (P false / Q false - 1) :=
        add_le_add (hlog true) (hlog false)
    _ = (P true - Q true) ^ 2 / Q true + (P true - Q true) ^ 2 / Q false := by
        rw [show P false = 1 - P true by linarith, show Q false = 1 - Q true by linarith]
        have h1 : 1 - Q true ≠ 0 := by linarith [hQ_pos false]
        field_simp [(hQ_pos true).ne', h1]; ring
    _ ≤ (P true - Q true) ^ 2 / δ + (P true - Q true) ^ 2 / δ :=
        add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hδ (hQ_ge true))
          (div_le_div_of_nonneg_left (sq_nonneg _) hδ (hQ_ge false))
    _ = (2 / δ) * (P true - Q true) ^ 2 := by ring

private lemma bernoulli_ent_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    let m := p * a ^ 2 + (1 - p) * b ^ 2
    p * (a ^ 2 * Real.log (a ^ 2)) + (1 - p) * (b ^ 2 * Real.log (b ^ 2)) - m * Real.log m ≤
      (a - b) ^ 2 := by
  intro m; have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg hp0 (sq_nonneg a)) (mul_nonneg hq0 (sq_nonneg b))
  rcases hm0.eq_or_lt with hm_eq | hm_pos
  · have hpa : p * a ^ 2 = 0 := by
      nlinarith [mul_nonneg hp0 (sq_nonneg a), mul_nonneg hq0 (sq_nonneg b)]
    simp only [← mul_assoc, hpa, show (1 - p) * b ^ 2 = 0 by linarith, ← hm_eq, zero_mul, add_zero,
      sub_zero, sq_nonneg]
  · have hlog (x : ℝ) (hx : 0 ≤ x) : x * Real.log x - x * Real.log m ≤ x * (x / m - 1) := by
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp
      · rw [← mul_sub, ← Real.log_div hx_pos.ne' hm_pos.ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hm_pos)) hx
    have hfrac : p * (1 - p) * (a + b) ^ 2 / m ≤ 1 := (div_le_one hm_pos).mpr <| by
      nlinarith [sq_nonneg (p * a - (1 - p) * b),
        show m - p * (1 - p) * (a + b) ^ 2 = (p * a - (1 - p) * b) ^ 2 by dsimp only [m]; ring]
    calc p * (a ^ 2 * Real.log (a ^ 2)) + (1 - p) * (b ^ 2 * Real.log (b ^ 2)) - m * Real.log m
        = p * (a ^ 2 * Real.log (a ^ 2) - a ^ 2 * Real.log m) +
            (1 - p) * (b ^ 2 * Real.log (b ^ 2) - b ^ 2 * Real.log m) := by dsimp only [m]; ring
      _ ≤ p * (a ^ 2 * (a ^ 2 / m - 1)) + (1 - p) * (b ^ 2 * (b ^ 2 / m - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hlog _ (sq_nonneg a)) hp0)
            (mul_le_mul_of_nonneg_left (hlog _ (sq_nonneg b)) hq0)
      _ = p * (1 - p) * (a + b) ^ 2 / m * (a - b) ^ 2 := by field_simp [hm_pos.ne']; dsimp [m]; ring
      _ ≤ (a - b) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hfrac

private lemma sqrt_sq_add_sub_sq_le {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    (Real.sqrt (a ^ 2 + ε) - Real.sqrt (b ^ 2 + ε)) ^ 2 ≤ (a - b) ^ 2 := by
  set u := Real.sqrt (a ^ 2 + ε); set v := Real.sqrt (b ^ 2 + ε)
  have hu2 : u ^ 2 = a ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = b ^ 2 + ε := Real.sq_sqrt (by positivity)
  have huv_ge : a * b + ε ≤ u * v := by
    rcases le_or_gt (a * b + ε) 0 with hle | hgt
    · exact hle.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hsq : (a * b + ε) ^ 2 ≤ (u * v) ^ 2 := by
        rw [mul_pow, hu2, hv2]; nlinarith [sq_nonneg (a - b)]
      exact (Real.sqrt_sq hgt.le).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  nlinarith

/-! ### 2. Prefix-summed marginal chain rule on `Fin n → Bool` -/

private def boolFlipIf (c x : Bool) : Bool :=
  match c, x with
  | true, true => false
  | true, false => true
  | false, x => x

private lemma boolFlipIf_self (c x : Bool) : boolFlipIf c (boolFlipIf c x) = x := by
  cases c <;> cases x <;> rfl

private lemma boolFlipIf_comm (a b : Bool) : boolFlipIf a b = boolFlipIf b a := by
  cases a <;> cases b <;> rfl

private def patchPrefix {n : ℕ} (k : ℕ) (η : Fin k → Bool) (σ : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if h : (i : ℕ) < k then η ⟨i, h⟩ else σ i

private def xorPrefix {n : ℕ} (k : ℕ) (α : Fin k → Bool) (σ : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if h : (i : ℕ) < k then boolFlipIf (α ⟨i, h⟩) (σ i) else σ i

private def prefixMass {n : ℕ} (π : (Fin n → Bool) → ℝ) (k : ℕ) (σ : Fin n → Bool) : ℝ :=
  ∑ η : Fin k → Bool, π (patchPrefix k η σ)

private def finSuccBoolEquiv (k : ℕ) : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p j := if h : (j : ℕ) < k then p.1 ⟨j, h⟩ else p.2
  invFun η := (fun j ↦ η ⟨j.1, Nat.lt_succ_of_lt j.2⟩, η ⟨k, Nat.lt_succ_self k⟩)
  left_inv p := by
    ext j
    · simp [j.2]
    · simp
  right_inv η := by
    ext j; dsimp
    split_ifs with h
    · rfl
    · have hj : (j : ℕ) = k := by have := j.2; omega
      have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      rw [hjeq]

private lemma patchPrefix_finSuccBoolEquiv {n k : ℕ} (hk : k < n) (η : Fin k → Bool) (u : Bool)
    (σ : Fin n → Bool) :
    patchPrefix (k + 1) (finSuccBoolEquiv k (η, u)) σ =
      patchPrefix k η (Function.update σ ⟨k, hk⟩ u) := by
  ext i
  by_cases h1 : (i : ℕ) < k
  · have h2 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
    simp [patchPrefix, finSuccBoolEquiv, h1, h2]
  · by_cases h2 : (i : ℕ) < k + 1
    · have hik : (i : ℕ) = k := by omega
      have hi : i = ⟨k, hk⟩ := Fin.ext hik
      subst hi; simp [patchPrefix, finSuccBoolEquiv]
    · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ h2 (by subst heq; exact Nat.lt_succ_self k)
      simp [patchPrefix, h1, h2, hne]

private lemma prefixMass_pos {n : ℕ} {π : (Fin n → Bool) → ℝ} (hπ : ∀ τ, 0 < π τ) (k : ℕ)
    (σ : Fin n → Bool) : 0 < prefixMass π k σ :=
  sum_pos (fun _ _ ↦ hπ _) univ_nonempty

private lemma prefixMass_zero {n : ℕ} (π : (Fin n → Bool) → ℝ) (σ : Fin n → Bool) :
    prefixMass π 0 σ = π σ := by
  rw [prefixMass, Fintype.sum_unique]
  exact congrArg π (funext fun i ↦ by simp [patchPrefix])

private lemma prefixMass_self {n : ℕ} (π : (Fin n → Bool) → ℝ) (σ : Fin n → Bool) :
    prefixMass π n σ = ∑ η : Fin n → Bool, π η :=
  sum_congr rfl fun η _ ↦ congrArg π (funext fun i ↦ by simp [patchPrefix, i.isLt])

private lemma prefixMass_succ {n k : ℕ} (hk : k < n) (π : (Fin n → Bool) → ℝ) (σ : Fin n → Bool) :
    prefixMass π (k + 1) σ = siteCondMass (prefixMass π k) ⟨k, hk⟩ σ := by
  rw [prefixMass, ← Equiv.sum_comp (finSuccBoolEquiv k), Fintype.sum_prod_type_right]
  simp_rw [patchPrefix_finSuccBoolEquiv hk]; rfl

private lemma sum_sum_patchPrefix {n k : ℕ} (hk : k ≤ n) (F : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, ∑ η : Fin k → Bool, F (patchPrefix k η σ) =
      (2 : ℝ) ^ k * ∑ τ : Fin n → Bool, F τ := by
  have hinner (σ : Fin n → Bool) :
      ∑ η : Fin k → Bool, F (patchPrefix k η σ) = ∑ α : Fin k → Bool, F (xorPrefix k α σ) := by
    let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun α j ↦ boolFlipIf (σ ⟨j.1, j.2.trans_le hk⟩) (α j)
        invFun := fun η j ↦ boolFlipIf (σ ⟨j.1, j.2.trans_le hk⟩) (η j)
        left_inv := fun α ↦ by ext j; exact boolFlipIf_self _ _
        right_inv := fun η ↦ by ext j; exact boolFlipIf_self _ _ }
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun α _ ↦ congrArg F (funext fun i ↦ ?_)
    dsimp only [patchPrefix, xorPrefix, e, Equiv.coe_fn_mk]
    split_ifs with h
    · have hi : (⟨(i : ℕ), h.trans_le hk⟩ : Fin n) = i := Fin.ext rfl
      rw [hi, boolFlipIf_comm]
    · rfl
  simp_rw [hinner]; rw [sum_comm]
  have hout (α : Fin k → Bool) :
      ∑ σ : Fin n → Bool, F (xorPrefix k α σ) = ∑ τ : Fin n → Bool, F τ := by
    let eσ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := xorPrefix k α
        invFun := xorPrefix k α
        left_inv := fun σ ↦ by
          ext i; dsimp only [xorPrefix]
          split_ifs with h
          · exact boolFlipIf_self _ _
          · rfl
        right_inv := fun σ ↦ by
          ext i; dsimp only [xorPrefix]
          split_ifs with h
          · exact boolFlipIf_self _ _
          · rfl }
    exact Equiv.sum_comp eσ F
  simp_rw [hout, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma sum_eq_half_sum_update {n : ℕ} (i : Fin n) (G : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, G σ =
      2⁻¹ * ∑ σ : Fin n → Bool, ∑ u : Bool, G (Function.update σ i u) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨(isingFlipSite · i), (isingFlipSite · i),
      (isingFlipSite_isingFlipSite · i), (isingFlipSite_isingFlipSite · i)⟩
  have h2 : ∑ σ : Fin n → Bool, ∑ u : Bool, G (Function.update σ i u) =
      (∑ σ : Fin n → Bool, G σ) + ∑ σ : Fin n → Bool, G (isingFlipSite σ i) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun σ _ ↦ ?_
    rw [Fintype.sum_bool]
    cases hσ : σ i
    · rw [show Function.update σ i false = σ by rw [← hσ, Function.update_eq_self],
        show Function.update σ i true = isingFlipSite σ i by simp [isingFlipSite_def, hσ]]
      ring
    · rw [show Function.update σ i true = σ by rw [← hσ, Function.update_eq_self],
        show Function.update σ i false = isingFlipSite σ i by simp [isingFlipSite_def, hσ]]
  rw [h2, ← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk]; ring

private lemma sum_fin_sub {n : ℕ} (g : ℕ → ℝ) :
    ∑ i : Fin n, (g i.1 - g (i.1 + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

private lemma sum_mul_log_div_eq_sum_prefix_kl {n : ℕ} {p q : (Fin n → Bool) → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ σ, 0 < p σ) (hq_pos : ∀ σ, 0 < q σ) :
    ∑ τ : Fin n → Bool, p τ * Real.log (p τ / q τ) =
      ∑ ik : Fin n, ((2 : ℝ) ^ (ik.1 + 1))⁻¹ *
        ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
          ∑ u : Bool, siteCondDist (prefixMass p ik.1) ik σ u *
            Real.log (siteCondDist (prefixMass p ik.1) ik σ u /
              siteCondDist (prefixMass q ik.1) ik σ u) := by
  let L : Fin n → (Fin n → Bool) → ℝ := fun ik τ ↦
    Real.log (siteCondDist (prefixMass p ik.1) ik τ (τ ik) /
      siteCondDist (prefixMass q ik.1) ik τ (τ ik))
  have htele (τ : Fin n → Bool) : Real.log (p τ / q τ) = ∑ ik : Fin n, L ik τ := by
    let g : ℕ → ℝ := fun k ↦ Real.log (prefixMass p k τ / prefixMass q k τ)
    have hstep (ik : Fin n) : L ik τ = g ik.1 - g (ik.1 + 1) := by
      have hp0 := prefixMass_pos hp_pos ik.1 τ; have hp1 := prefixMass_pos hp_pos (ik.1 + 1) τ
      have hq0 := prefixMass_pos hq_pos ik.1 τ; have hq1 := prefixMass_pos hq_pos (ik.1 + 1) τ
      dsimp only [L, g]
      rw [siteCondDist_def, siteCondDist_def, Function.update_eq_self,
        ← prefixMass_succ ik.2 p τ, ← prefixMass_succ ik.2 q τ,
        show (prefixMass p ik.1 τ / prefixMass p (ik.1 + 1) τ) /
            (prefixMass q ik.1 τ / prefixMass q (ik.1 + 1) τ) =
          (prefixMass p ik.1 τ / prefixMass q ik.1 τ) /
            (prefixMass p (ik.1 + 1) τ / prefixMass q (ik.1 + 1) τ) by
          field_simp [hp0.ne', hp1.ne', hq0.ne', hq1.ne'],
        Real.log_div (div_pos hp0 hq0).ne' (div_pos hp1 hq1).ne']
    simp_rw [hstep]; rw [sum_fin_sub g]
    simp [g, prefixMass_zero, prefixMass_self, hp.sum_eq_one, hq.sum_eq_one]
  have hlhs : ∑ τ : Fin n → Bool, p τ * Real.log (p τ / q τ) =
      ∑ ik : Fin n, ∑ τ : Fin n → Bool, p τ * L ik τ := by
    rw [← sum_comm]; exact sum_congr rfl fun τ _ ↦ by rw [htele τ, mul_sum]
  rw [hlhs]; refine sum_congr rfl fun ik _ ↦ ?_
  have hpatch (η : Fin ik.1 → Bool) (σ : Fin n → Bool) :
      L ik (patchPrefix ik.1 η σ) = L ik σ := by
    have h1 : patchPrefix ik.1 η σ ik = σ ik := by simp [patchPrefix]
    have h2 (π : (Fin n → Bool) → ℝ) (u : Bool) :
        siteCondDist (prefixMass π ik.1) ik (patchPrefix ik.1 η σ) u =
          siteCondDist (prefixMass π ik.1) ik σ u := by
      have hm (v : Bool) :
          prefixMass π ik.1 (Function.update (patchPrefix ik.1 η σ) ik v) =
            prefixMass π ik.1 (Function.update σ ik v) :=
        sum_congr rfl fun η' _ ↦ congrArg π (funext fun j ↦ by
          by_cases hji : j = ik
          · subst hji; simp [patchPrefix]
          · by_cases hj : (j : ℕ) < ik.1 <;> simp [patchPrefix, hji, hj])
      simp only [siteCondDist_def, siteCondMass_def, hm]
    dsimp only [L]; rw [h1, h2 p, h2 q]
  have hsum1 := sum_sum_patchPrefix ik.2.le (fun τ ↦ p τ * L ik τ)
  simp_rw [hpatch, ← sum_mul] at hsum1
  change ∑ σ : Fin n → Bool, prefixMass p ik.1 σ * L ik σ =
    (2 : ℝ) ^ ik.1 * ∑ τ : Fin n → Bool, p τ * L ik τ at hsum1
  have hsum2 : ∑ τ : Fin n → Bool, p τ * L ik τ =
      ((2 : ℝ) ^ ik.1)⁻¹ * ∑ σ : Fin n → Bool, prefixMass p ik.1 σ * L ik σ := by
    rw [hsum1, inv_mul_cancel_left₀ (by positivity)]
  have hstep_sum : ∑ σ : Fin n → Bool, ∑ u : Bool,
        prefixMass p ik.1 (Function.update σ ik u) * L ik (Function.update σ ik u) =
      ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
        ∑ u : Bool, siteCondDist (prefixMass p ik.1) ik σ u *
          Real.log (siteCondDist (prefixMass p ik.1) ik σ u /
            siteCondDist (prefixMass q ik.1) ik σ u) := by
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
    have hp1_ne : prefixMass p (ik.1 + 1) σ ≠ 0 := (prefixMass_pos hp_pos (ik.1 + 1) σ).ne'
    have hmp : prefixMass p ik.1 (Function.update σ ik u) =
        prefixMass p (ik.1 + 1) σ * siteCondDist (prefixMass p ik.1) ik σ u := by
      rw [siteCondDist_def, ← prefixMass_succ ik.2 p σ, mul_div_cancel₀ _ hp1_ne]
    have hLu : L ik (Function.update σ ik u) =
        Real.log (siteCondDist (prefixMass p ik.1) ik σ u /
          siteCondDist (prefixMass q ik.1) ik σ u) := by
      dsimp only [L]; rw [Function.update_self, siteCondDist_update_self, siteCondDist_update_self]
    rw [hmp, hLu, mul_assoc]
  rw [hsum2, sum_eq_half_sum_update ik (fun σ ↦ prefixMass p ik.1 σ * L ik σ), hstep_sum,
    ← mul_assoc, show ((2 : ℝ) ^ ik.1)⁻¹ * 2⁻¹ = ((2 : ℝ) ^ (ik.1 + 1))⁻¹ by
      rw [pow_succ, mul_inv]]

/-! ### 3. Prefix-slice Dobrushin comparison and Marton tensorization -/

private lemma prefixMass_siteCondDist_ge {n : ℕ} {q : (Fin n → Bool) → ℝ} {R : ℝ}
    (hq_pos : ∀ σ, 0 < q σ) (hR : 0 ≤ R) (hflip : ∀ σ i, q (isingFlipSite σ i) ≤ R * q σ)
    (ik : Fin n) (σ : Fin n → Bool) (u : Bool) :
    (1 + R)⁻¹ ≤ siteCondDist (prefixMass q ik.1) ik σ u := by
  have hpt (η : Fin ik.1 → Bool) :
      q (patchPrefix ik.1 η (Function.update σ ik (!u))) ≤
        R * q (patchPrefix ik.1 η (Function.update σ ik u)) := by
    have heq : patchPrefix ik.1 η (Function.update σ ik (!u)) =
        isingFlipSite (patchPrefix ik.1 η (Function.update σ ik u)) ik := by
      ext j; rw [isingFlipSite_def]
      by_cases hji : j = ik
      · subst hji; simp [patchPrefix]
      · simp [patchPrefix, hji]
    rw [heq]; exact hflip _ ik
  have hsum : prefixMass q ik.1 (Function.update σ ik (!u)) ≤
      R * prefixMass q ik.1 (Function.update σ ik u) := by
    dsimp only [prefixMass]; rw [mul_sum]; exact sum_le_sum fun η _ ↦ hpt η
  have hmass : siteCondMass (prefixMass q ik.1) ik σ =
      prefixMass q ik.1 (Function.update σ ik u) +
        prefixMass q ik.1 (Function.update σ ik (!u)) := by
    rw [siteCondMass_def, Fintype.sum_bool]; cases u <;> simp [add_comm]
  have hm_pos := siteCondMass_pos (prefixMass_pos hq_pos ik.1) ik σ
  have hd_pos : 0 < 1 + R := by linarith
  rw [siteCondDist_def, inv_eq_one_div, div_le_div_iff₀ hd_pos hm_pos, one_mul, hmass]
  linarith

private lemma sum_fin_emb_le {n m : ℕ} (hm : m ≤ n) {g : Fin n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ j : Fin m, g ⟨j.1, j.2.trans_le hm⟩ ≤ ∑ x : Fin n, g x := by
  let emb : Fin m ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, j.2.trans_le hm⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : (∑ j : Fin m, g ⟨j.1, j.2.trans_le hm⟩) = ∑ x ∈ univ.map emb, g x :=
    (Finset.sum_map univ emb g).symm
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg hg

private lemma pow_nonneg_and_summable {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : ∀ x y, 0 ≤ A x y) {α : ℝ} (hα : α < 1)
    (hrow : ∀ x, ∑ y, A x y ≤ α) :
    (∀ (r : ℕ) (x y : I), 0 ≤ (A ^ r) x y) ∧
      ∀ x y : I, Summable (fun r : ℕ ↦ (A ^ r) x y) := by
  have hnn : ∀ (r : ℕ) (x y : I), 0 ≤ (A ^ r) x y := fun r ↦ by
    induction r with
    | zero => intro x y; by_cases hxy : x = y <;> simp [hxy]
    | succ r ih =>
      intro x y; rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hA z y)
  have hsum_r : ∀ (r : ℕ) (x : I), ∑ y, (A ^ r) x y ≤ α ^ r := fun r ↦ by
    induction r with
    | zero => intro x; simp [Matrix.one_apply]
    | succ r ih =>
      intro x; rw [pow_succ, pow_succ]
      calc ∑ y, (A ^ r * A) x y = ∑ z, (A ^ r) x z * ∑ y, A z y := by
            simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← mul_sum]
        _ ≤ (∑ z, (A ^ r) x z) * α := by
            rw [sum_mul]; exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hrow z) (hnn r x z)
        _ ≤ α ^ r * α :=
            mul_le_mul_of_nonneg_right (ih x) ((sum_nonneg fun y _ ↦ hA x y).trans (hrow x))
  exact ⟨hnn, fun x y ↦ Summable.of_nonneg_of_le (fun r ↦ hnn r x y)
    (fun r ↦ (single_le_sum (fun z _ ↦ hnn r x z) (mem_univ y)).trans (hsum_r r x))
    (summable_geometric_of_lt_one ((sum_nonneg fun z _ ↦ hA x z).trans (hrow x)) hα)⟩

private lemma dobrushinResolvent_submatrix_le {n m : ℕ} (hm : m ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ x y, 0 ≤ A x y) {α : ℝ} (hα : α < 1) (hrow : ∀ x, ∑ y, A x y ≤ α)
    (a b : Fin m) :
    dobrushinResolvent (Matrix.of fun x y : Fin m ↦ A ⟨x.1, x.2.trans_le hm⟩
      ⟨y.1, y.2.trans_le hm⟩) a b ≤
      dobrushinResolvent A ⟨a.1, a.2.trans_le hm⟩ ⟨b.1, b.2.trans_le hm⟩ := by
  let emb (j : Fin m) : Fin n := ⟨j.1, j.2.trans_le hm⟩
  set Am : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun x y ↦ A (emb x) (emb y)
  have hAm_nn (x y : Fin m) : 0 ≤ Am x y := hA (emb x) (emb y)
  have hAm_row (x : Fin m) : ∑ y : Fin m, Am x y ≤ α :=
    (sum_fin_emb_le hm fun z ↦ hA (emb x) z).trans (hrow (emb x))
  obtain ⟨hAnn, hAsum⟩ := pow_nonneg_and_summable hA hα hrow
  obtain ⟨_, hAmsum⟩ := pow_nonneg_and_summable hAm_nn hα hAm_row
  have hpow : ∀ (r : ℕ) (x y : Fin m), (Am ^ r) x y ≤ (A ^ r) (emb x) (emb y) := fun r ↦ by
    induction r with
    | zero =>
      intro x y; by_cases hxy : x = y
      · subst hxy; simp
      · have hemb : emb x ≠ emb y := fun h ↦ hxy (Fin.ext (by simpa [emb] using congrArg Fin.val h))
        simp [hxy, hemb]
    | succ r ih =>
      intro x y; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (ih x z) (hAm_nn z y)).trans
        (sum_fin_emb_le hm fun w ↦ mul_nonneg (hAnn r (emb x) w) (hA w (emb y)))
  exact (hAmsum a b).tsum_le_tsum (fun r ↦ hpow r a b) (hAsum (emb a) (emb b))

private lemma patchPrefix_update {n m : ℕ} (hm : m ≤ n) (η : Fin m → Bool) (j : Fin m) (u : Bool)
    (σ : Fin n → Bool) :
    patchPrefix m (Function.update η j u) σ =
      Function.update (patchPrefix m η σ) ⟨j.1, j.2.trans_le hm⟩ u := by
  ext i
  by_cases hij : i = ⟨j.1, j.2.trans_le hm⟩
  · subst hij; simp [patchPrefix, j.2]
  · by_cases hi : (i : ℕ) < m
    · have hne : (⟨(i : ℕ), hi⟩ : Fin m) ≠ j :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [patchPrefix, hi, hij, hne]
    · simp [patchPrefix, hi, hij]

private lemma tvDistVec_prefix_siteCondDist_le {n : ℕ} {q p : (Fin n → Bool) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : α < 1) (hq_pos : ∀ σ, 0 < q σ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hdob : ∀ i j, dobrushinMatrix q i j ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ α) (hp_pos : ∀ σ, 0 < p σ) (ik : Fin n) (σ : Fin n → Bool) :
    let emb : Fin (ik.1 + 1) → Fin n := fun j ↦ ⟨j.1, j.2.trans_le ik.2⟩
    tvDistVec (siteCondDist (prefixMass p ik.1) ik σ) (siteCondDist (prefixMass q ik.1) ik σ) ≤
      ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
        ∑ η : Fin (ik.1 + 1) → Bool,
          (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
            tvDistVec (siteCondDist p (emb j) (patchPrefix (ik.1 + 1) η σ))
              (siteCondDist q (emb j) (patchPrefix (ik.1 + 1) η σ)) := by
  intro emb
  have hMp_pos := prefixMass_pos hp_pos (ik.1 + 1) σ
  have hMq_pos := prefixMass_pos hq_pos (ik.1 + 1) σ
  let μS : (Fin (ik.1 + 1) → Bool) → ℝ := fun η ↦
    q (patchPrefix (ik.1 + 1) η σ) / prefixMass q (ik.1 + 1) σ
  let νS : (Fin (ik.1 + 1) → Bool) → ℝ := fun η ↦
    p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ
  have hμS_pos (η : Fin (ik.1 + 1) → Bool) : 0 < μS η := div_pos (hq_pos _) hMq_pos
  have hνS_pos (η : Fin (ik.1 + 1) → Bool) : 0 < νS η := div_pos (hp_pos _) hMp_pos
  have hμS_prob : IsProbDist μS := isProbDist_iff.mpr
    ⟨fun η ↦ (hμS_pos η).le, by simp only [μS, ← sum_div]; exact div_self hMq_pos.ne'⟩
  have hνS_prob : IsProbDist νS := isProbDist_iff.mpr
    ⟨fun η ↦ (hνS_pos η).le, by simp only [νS, ← sum_div]; exact div_self hMp_pos.ne'⟩
  have hcond_eq {π : (Fin n → Bool) → ℝ} (hπ_pos : ∀ τ, 0 < π τ) (j : Fin (ik.1 + 1))
      (η : Fin (ik.1 + 1) → Bool) (u : Bool) :
      siteCondDist (fun w ↦ π (patchPrefix (ik.1 + 1) w σ) / prefixMass π (ik.1 + 1) σ) j η u =
        siteCondDist π (emb j) (patchPrefix (ik.1 + 1) η σ) u := by
    have hM := (prefixMass_pos hπ_pos (ik.1 + 1) σ).ne'
    simp only [siteCondDist_def, siteCondMass_def, ← sum_div, patchPrefix_update ik.2, emb]
    exact div_div_div_cancel_right₀ hM _ _
  have hdob_le (a b : Fin (ik.1 + 1)) : dobrushinMatrix μS a b ≤ A (emb a) (emb b) := by
    by_cases hab : a = b
    · subst hab; rw [dobrushinMatrix_diag]; exact hA_nn _ _
    · have hemb : emb a ≠ emb b := fun h ↦ hab (Fin.ext (by simpa [emb] using congrArg Fin.val h))
      rw [dobrushinMatrix_bool_eq_sup'_abs_flip hμS_pos hab]
      refine Finset.sup'_le _ _ fun η _ ↦ ?_
      set τ := patchPrefix (ik.1 + 1) η σ
      have hτb : τ (emb b) = η b := by simp [τ, patchPrefix, emb, b.2]
      have hnot : patchPrefix (ik.1 + 1) (Function.update η b (!η b)) σ =
          Function.update τ (emb b) (!τ (emb b)) := by
        rw [patchPrefix_update ik.2, hτb]
      rw [hcond_eq hq_pos a η true, hcond_eq hq_pos a (Function.update η b (!η b)) true, hnot,
        ← tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist hq_pos (emb a) τ)
          (isProbDist_siteCondDist hq_pos (emb a) _)]
      exact (tvDistVec_siteCondDist_le_dobrushinMatrix q hemb τ _).trans (hdob (emb a) (emb b))
  have hrow_μS (a : Fin (ik.1 + 1)) : ∑ b : Fin (ik.1 + 1), dobrushinMatrix μS a b ≤ α :=
    (sum_le_sum fun b _ ↦ hdob_le a b).trans
      ((sum_fin_emb_le ik.2 fun y ↦ hA_nn (emb a) y).trans (hrow (emb a)))
  let lastIdx : Fin (ik.1 + 1) := ⟨ik.1, Nat.lt_succ_self ik.1⟩
  let fLast : (Fin (ik.1 + 1) → Bool) → ℝ := fun η ↦ if η lastIdx then 1 else 0
  have hexp {π : (Fin n → Bool) → ℝ} (hπ_pos : ∀ τ, 0 < π τ) :
      (∑ η : Fin (ik.1 + 1) → Bool,
          (π (patchPrefix (ik.1 + 1) η σ) / prefixMass π (ik.1 + 1) σ) * fLast η) =
        siteCondDist (prefixMass π ik.1) ik σ true := by
    rw [← Equiv.sum_comp (finSuccBoolEquiv ik.1), Fintype.sum_prod_type_right, Fintype.sum_bool]
    have hT (η' : Fin ik.1 → Bool) : fLast (finSuccBoolEquiv ik.1 (η', true)) = 1 := by
      simp [fLast, lastIdx, finSuccBoolEquiv]
    have hF (η' : Fin ik.1 → Bool) : fLast (finSuccBoolEquiv ik.1 (η', false)) = 0 := by
      simp [fLast, lastIdx, finSuccBoolEquiv]
    simp_rw [hT, hF, mul_one, mul_zero, sum_const_zero, add_zero, patchPrefix_finSuccBoolEquiv ik.2,
      ← sum_div, show (∑ x : Fin ik.1 → Bool, π (patchPrefix ik.1 x (Function.update σ ik true))) =
        prefixMass π ik.1 (Function.update σ ik true) from rfl,
      prefixMass_succ ik.2 π σ, siteCondDist_def]
  have hcomp := follmer_comparison hμS_prob hμS_pos hνS_prob hα hrow_μS fLast
  rw [hexp hq_pos, hexp hp_pos, abs_sub_comm,
    ← tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist (prefixMass_pos hp_pos ik.1) ik σ)
      (isProbDist_siteCondDist (prefixMass_pos hq_pos ik.1) ik σ)] at hcomp
  have hosc_zero {a : Fin (ik.1 + 1)} (ha : a ≠ lastIdx) : finSiteOsc fLast a = 0 :=
    le_antisymm (finSiteOsc_le_of_forall le_rfl fun η u ↦ by
      simp [fLast, Function.update_of_ne ha.symm]) (finSiteOsc_nonneg fLast a)
  have hosc_le : finSiteOsc fLast lastIdx ≤ 1 :=
    finSiteOsc_le_of_forall zero_le_one fun η u ↦ by dsimp [fLast]; split_ifs <;> norm_num
  rw [Fintype.sum_eq_single lastIdx (fun a ha ↦ by rw [hosc_zero ha, mul_zero])] at hcomp
  have hb_nn : 0 ≤ (dobrushinResolvent (dobrushinMatrix μS) *ᵥ fun k ↦
      ∑ z, νS z * tvDistVec (siteCondDist μS k z) (siteCondDist νS k z)) lastIdx := by
    dsimp only [Matrix.mulVec, dotProduct]
    exact sum_nonneg fun j _ ↦ mul_nonneg
      (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μS) _ j)
      (sum_nonneg fun z _ ↦ mul_nonneg (hνS_pos z).le (tvDistVec_nonneg _ _))
  refine (hcomp.trans (mul_le_of_le_one_right hb_nn hosc_le)).trans ?_
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_sum fun j _ ↦ ?_
  have hres : dobrushinResolvent (dobrushinMatrix μS) lastIdx j ≤
      dobrushinResolvent A ik (emb j) := by
    have h1 := dobrushinResolvent_mono (dobrushinMatrix_nonneg μS) hdob_le hα
      (fun a ↦ (sum_fin_emb_le ik.2 fun y ↦ hA_nn (emb a) y).trans (hrow (emb a))) lastIdx j
    have h2 := dobrushinResolvent_submatrix_le ik.2 hA_nn hα hrow lastIdx j
    have hlast : (⟨lastIdx.1, lastIdx.2.trans_le ik.2⟩ : Fin n) = ik := Fin.ext rfl
    exact h1.trans (h2.trans_eq (by rw [hlast]))
  have htv_eq (η : Fin (ik.1 + 1) → Bool) :
      tvDistVec (siteCondDist μS j η) (siteCondDist νS j η) =
        tvDistVec (siteCondDist p (emb j) (patchPrefix (ik.1 + 1) η σ))
          (siteCondDist q (emb j) (patchPrefix (ik.1 + 1) η σ)) := by
    have h1 : siteCondDist μS j η = siteCondDist q (emb j) (patchPrefix (ik.1 + 1) η σ) :=
      funext (hcond_eq hq_pos j η)
    have h2 : siteCondDist νS j η = siteCondDist p (emb j) (patchPrefix (ik.1 + 1) η σ) :=
      funext (hcond_eq hp_pos j η)
    rw [h1, h2]; simp only [tvDistVec_apply, abs_sub_comm]
  exact mul_le_mul hres
    (sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (htv_eq η).le (hνS_pos η).le)
    (sum_nonneg fun η _ ↦ mul_nonneg (hνS_pos η).le (tvDistVec_nonneg _ _))
    (dobrushinResolvent_nonneg hA_nn ik (emb j))

private lemma dobrushin_fin_kl_le_sum_cond_kl {n : ℕ} {q p : (Fin n → Bool) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {α R : ℝ} (hα : α < 1) (hq : IsProbDist q)
    (hq_pos : ∀ σ, 0 < q σ) (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hdob : ∀ i j, dobrushinMatrix q i j ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ α)
    (hR : 0 ≤ R) (hflip : ∀ σ i, q (isingFlipSite σ i) ≤ R * q σ)
    (hp : IsProbDist p) (hp_pos : ∀ σ, 0 < p σ) :
    ∑ τ : Fin n → Bool, p τ * Real.log (p τ / q τ) ≤
      (1 + R) / (1 - α) ^ 2 *
        ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ *
          ∑ u : Bool, siteCondDist p m τ u *
            Real.log (siteCondDist p m τ u / siteCondDist q m τ u) := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  set δ : ℝ := (1 + R)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hD_nn (x y : Fin n) : 0 ≤ dobrushinResolvent A x y := dobrushinResolvent_nonneg hA_nn x y
  have hD_row (x : Fin n) : ∑ y : Fin n, dobrushinResolvent A x y ≤ (1 - α)⁻¹ :=
    dobrushinResolvent_row_sum_le hA_nn hα hrow x
  have hD_col (y : Fin n) : ∑ x : Fin n, dobrushinResolvent A x y ≤ (1 - α)⁻¹ :=
    dobrushinResolvent_col_sum_le hA_nn hα
      (fun b ↦ (sum_congr rfl fun a _ ↦ hA_symm.apply b a).trans_le (hrow b)) y
  let Δ : Fin n → (Fin n → Bool) → ℝ :=
    fun m τ ↦ tvDistVec (siteCondDist p m τ) (siteCondDist q m τ)
  have hstep_ik (ik : Fin n) :
      ((2 : ℝ) ^ (ik.1 + 1))⁻¹ * ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
          tvDistVec (siteCondDist (prefixMass p ik.1) ik σ)
            (siteCondDist (prefixMass q ik.1) ik σ) ^ 2 ≤
        (1 - α)⁻¹ * ∑ m : Fin n, dobrushinResolvent A ik m *
          ∑ τ : Fin n → Bool, p τ * Δ m τ ^ 2 := by
    let emb : Fin (ik.1 + 1) → Fin n := fun j ↦ ⟨j.1, j.2.trans_le ik.2⟩
    have hpt (σ : Fin n → Bool) :
        tvDistVec (siteCondDist (prefixMass p ik.1) ik σ)
            (siteCondDist (prefixMass q ik.1) ik σ) ^ 2 ≤
          (1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
            ∑ η : Fin (ik.1 + 1) → Bool,
              (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2 := by
      let b : Fin (ik.1 + 1) → ℝ := fun j ↦
        ∑ η : Fin (ik.1 + 1) → Bool,
          (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
            Δ (emb j) (patchPrefix (ik.1 + 1) η σ)
      have htv := tvDistVec_prefix_siteCondDist_le hα hq_pos hA_nn hdob hrow hp_pos ik σ
      have hsq1 : tvDistVec (siteCondDist (prefixMass p ik.1) ik σ)
            (siteCondDist (prefixMass q ik.1) ik σ) ^ 2 ≤
          (∑ j, dobrushinResolvent A ik (emb j) * b j) ^ 2 :=
        pow_le_pow_left₀ (tvDistVec_nonneg _ _) htv 2
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun j : Fin (ik.1 + 1) ↦ Real.sqrt (dobrushinResolvent A ik (emb j)))
        (fun j : Fin (ik.1 + 1) ↦ Real.sqrt (dobrushinResolvent A ik (emb j)) * b j)
      have hl1 : ∑ j, Real.sqrt (dobrushinResolvent A ik (emb j)) *
            (Real.sqrt (dobrushinResolvent A ik (emb j)) * b j) =
          ∑ j, dobrushinResolvent A ik (emb j) * b j :=
        sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hD_nn ik (emb j))]
      have hr1 : ∑ j, Real.sqrt (dobrushinResolvent A ik (emb j)) ^ 2 =
          ∑ j, dobrushinResolvent A ik (emb j) :=
        sum_congr rfl fun j _ ↦ Real.sq_sqrt (hD_nn ik (emb j))
      have hr2 : ∑ j, (Real.sqrt (dobrushinResolvent A ik (emb j)) * b j) ^ 2 =
          ∑ j, dobrushinResolvent A ik (emb j) * b j ^ 2 :=
        sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hD_nn ik (emb j))]
      rw [hl1, hr1, hr2] at hcs1
      have hD_emb : ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) ≤ (1 - α)⁻¹ :=
        (sum_fin_emb_le ik.2 fun m ↦ hD_nn ik m).trans (hD_row ik)
      have hbj (j : Fin (ik.1 + 1)) : b j ^ 2 ≤
          ∑ η : Fin (ik.1 + 1) → Bool,
            (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
              Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2 := by
        let w : (Fin (ik.1 + 1) → Bool) → ℝ := fun η ↦
          p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ
        have hw_nn (η : Fin (ik.1 + 1) → Bool) : 0 ≤ w η :=
          div_nonneg (hp_pos _).le (prefixMass_pos hp_pos (ik.1 + 1) σ).le
        have hw_sum : ∑ η, w η = 1 := by
          simp only [w, ← sum_div]
          exact div_self (prefixMass_pos hp_pos (ik.1 + 1) σ).ne'
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun η ↦ Real.sqrt (w η))
          (fun η ↦ Real.sqrt (w η) * Δ (emb j) (patchPrefix (ik.1 + 1) η σ))
        have hl2 : ∑ η, Real.sqrt (w η) *
              (Real.sqrt (w η) * Δ (emb j) (patchPrefix (ik.1 + 1) η σ)) = b j :=
          sum_congr rfl fun η _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn η)]
        have hr2a : ∑ η, Real.sqrt (w η) ^ 2 = 1 :=
          (sum_congr rfl fun η _ ↦ Real.sq_sqrt (hw_nn η)).trans hw_sum
        have hr2b : ∑ η, (Real.sqrt (w η) * Δ (emb j) (patchPrefix (ik.1 + 1) η σ)) ^ 2 =
            ∑ η, w η * Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2 :=
          sum_congr rfl fun η _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn η)]
        rw [hl2, hr2a, one_mul, hr2b] at hcs2; exact hcs2
      exact hsq1.trans <| hcs1.trans <| (mul_le_mul_of_nonneg_right hD_emb
        (sum_nonneg fun j _ ↦ mul_nonneg (hD_nn ik (emb j)) (sq_nonneg _))).trans <|
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hbj j) (hD_nn ik (emb j))) (inv_nonneg.mpr h1m.le)
    have hswap : ((2 : ℝ) ^ (ik.1 + 1))⁻¹ * ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
          ((1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
            ∑ η : Fin (ik.1 + 1) → Bool,
              (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) =
        (1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
          (((2 : ℝ) ^ (ik.1 + 1))⁻¹ * ∑ σ : Fin n → Bool, ∑ η : Fin (ik.1 + 1) → Bool,
            p (patchPrefix (ik.1 + 1) η σ) *
              Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) := by
      have hinner_σ (σ : Fin n → Bool) :
          prefixMass p (ik.1 + 1) σ *
            ((1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
              ∑ η : Fin (ik.1 + 1) → Bool,
                (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                  Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) =
          ∑ j : Fin (ik.1 + 1), (1 - α)⁻¹ * dobrushinResolvent A ik (emb j) *
            ∑ η : Fin (ik.1 + 1) → Bool,
              p (patchPrefix (ik.1 + 1) η σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2 := by
        rw [← mul_assoc, mul_comm (prefixMass p (ik.1 + 1) σ), mul_assoc, mul_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        have hM := (prefixMass_pos hp_pos (ik.1 + 1) σ).ne'
        have hsum_cancel : prefixMass p (ik.1 + 1) σ *
            (∑ η : Fin (ik.1 + 1) → Bool,
              (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) =
            ∑ η : Fin (ik.1 + 1) → Bool,
              p (patchPrefix (ik.1 + 1) η σ) * Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun η _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hM]
        rw [show (1 - α)⁻¹ *
            (prefixMass p (ik.1 + 1) σ * (dobrushinResolvent A ik (emb j) *
              ∑ η, (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2)) =
          (1 - α)⁻¹ * dobrushinResolvent A ik (emb j) *
            (prefixMass p (ik.1 + 1) σ *
              ∑ η, (p (patchPrefix (ik.1 + 1) η σ) / prefixMass p (ik.1 + 1) σ) *
                Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) by ring, hsum_cancel]
      simp_rw [hinner_σ]; rw [← sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sum]; ring
    have heval : (1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
          (((2 : ℝ) ^ (ik.1 + 1))⁻¹ * ∑ σ : Fin n → Bool, ∑ η : Fin (ik.1 + 1) → Bool,
            p (patchPrefix (ik.1 + 1) η σ) *
              Δ (emb j) (patchPrefix (ik.1 + 1) η σ) ^ 2) =
        (1 - α)⁻¹ * ∑ j : Fin (ik.1 + 1), dobrushinResolvent A ik (emb j) *
          ∑ τ : Fin n → Bool, p τ * Δ (emb j) τ ^ 2 := by
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_sum_patchPrefix ik.2 (fun τ ↦ p τ * Δ (emb j) τ ^ 2),
        inv_mul_cancel_left₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (hpt σ) (prefixMass_pos hp_pos (ik.1 + 1) σ).le)
      (by positivity)).trans ((hswap.trans heval).trans_le
        (mul_le_mul_of_nonneg_left (sum_fin_emb_le ik.2 fun m ↦
          mul_nonneg (hD_nn ik m) (sum_nonneg fun τ _ ↦ mul_nonneg (hp_pos τ).le (sq_nonneg _)))
          (inv_nonneg.mpr h1m.le)))
  rw [sum_mul_log_div_eq_sum_prefix_kl hp hq hp_pos hq_pos]
  have hrev : ∑ ik : Fin n, ((2 : ℝ) ^ (ik.1 + 1))⁻¹ *
        ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
          ∑ u : Bool, siteCondDist (prefixMass p ik.1) ik σ u *
            Real.log (siteCondDist (prefixMass p ik.1) ik σ u /
              siteCondDist (prefixMass q ik.1) ik σ u) ≤
      (2 / δ) * ∑ ik : Fin n, ((2 : ℝ) ^ (ik.1 + 1))⁻¹ *
        ∑ σ : Fin n → Bool, prefixMass p (ik.1 + 1) σ *
          tvDistVec (siteCondDist (prefixMass p ik.1) ik σ)
            (siteCondDist (prefixMass q ik.1) ik σ) ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun ik _ ↦ ?_
    rw [← mul_assoc, mul_comm (2 / δ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]; refine sum_le_sum fun σ _ ↦ ?_
    rw [← mul_assoc, mul_comm (2 / δ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (bool_kl_le_two_div_mul_tvDistVec_sq
        (isProbDist_siteCondDist (prefixMass_pos hp_pos ik.1) ik σ)
        (isProbDist_siteCondDist (prefixMass_pos hq_pos ik.1) ik σ)
        (siteCondDist_pos (prefixMass_pos hp_pos ik.1) ik σ) hδ_pos
        (prefixMass_siteCondDist_ge hq_pos hR hflip ik σ))
      (prefixMass_pos hp_pos (ik.1 + 1) σ).le
  have hcol_sum : ∑ ik : Fin n, ((1 - α)⁻¹ * ∑ m : Fin n,
        dobrushinResolvent A ik m * ∑ τ, p τ * Δ m τ ^ 2) ≤
      (1 - α)⁻¹ * ((1 - α)⁻¹ * ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ * Δ m τ ^ 2) := by
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1m.le)
    rw [sum_comm, mul_sum]; refine sum_le_sum fun m _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hD_col m)
      (sum_nonneg fun τ _ ↦ mul_nonneg (hp_pos τ).le (sq_nonneg _))
  have hpinsker : ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ * Δ m τ ^ 2 ≤
      2⁻¹ * ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ *
        ∑ u : Bool, siteCondDist p m τ u *
          Real.log (siteCondDist p m τ u / siteCondDist q m τ u) := by
    rw [mul_sum]; refine sum_le_sum fun m _ ↦ ?_
    rw [mul_sum]; refine sum_le_sum fun τ _ ↦ ?_
    rw [← mul_assoc, mul_comm 2⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp_pos τ).le
    have hkl := two_mul_tvDistVec_sq_le_bool_kl (isProbDist_siteCondDist hp_pos m τ)
      (isProbDist_siteCondDist hq_pos m τ) (siteCondDist_pos hp_pos m τ)
      (siteCondDist_pos hq_pos m τ)
    dsimp only [Δ]; linarith
  have h1R : 1 + R ≠ 0 := by linarith
  calc _ ≤ (2 / δ) * ((1 - α)⁻¹ * ((1 - α)⁻¹ * ∑ m : Fin n, ∑ τ, p τ * Δ m τ ^ 2)) :=
        hrev.trans (mul_le_mul_of_nonneg_left
          ((sum_le_sum fun ik _ ↦ hstep_ik ik).trans hcol_sum) (by positivity))
    _ ≤ (2 / δ) * ((1 - α)⁻¹ * ((1 - α)⁻¹ * (2⁻¹ *
          ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ *
            ∑ u : Bool, siteCondDist p m τ u *
              Real.log (siteCondDist p m τ u / siteCondDist q m τ u)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hpinsker (inv_nonneg.mpr h1m.le)) (inv_nonneg.mpr h1m.le)) (by positivity)
    _ = (1 + R) / (1 - α) ^ 2 *
          ∑ m : Fin n, ∑ τ : Fin n → Bool, p τ *
            ∑ u : Bool, siteCondDist p m τ u *
              Real.log (siteCondDist p m τ u / siteCondDist q m τ u) := by
        dsimp only [δ]; field_simp [h1m.ne', h1R]

/-- **Marton's Dobrushin relative-entropy approximate tensorization** (K. Marton, *Ann. Probab.*
**47** (2019), no. 5, Theorem 1): if `q : (V → Bool) → ℝ` is a strictly positive probability
distribution whose Dobrushin interdependence matrix is dominated entrywise by a symmetric
nonnegative matrix `A` with row sums `≤ α < 1` and whose single-site spin flips satisfy
`q (isingFlipSite σ i) ≤ R * q σ` (`0 ≤ R`), then for every strictly positive probability
distribution `p : (V → Bool) → ℝ`, `D_KL(p ‖ q)` is bounded by `(1 + R) / (1 - α)^2` times the
sum of `p`-averaged single-site conditional relative entropies. -/
theorem dobrushin_kl_le_sum_cond_kl {V : Type*} [Fintype V] [DecidableEq V]
    {q p : (V → Bool) → ℝ} {A : Matrix V V ℝ} {α R : ℝ} (hα : α < 1)
    (hq : IsProbDist q) (hq_pos : ∀ σ, 0 < q σ)
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hdob : ∀ i j, dobrushinMatrix q i j ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ α)
    (hR : 0 ≤ R) (hflip : ∀ σ i, q (isingFlipSite σ i) ≤ R * q σ)
    (hp : IsProbDist p) (hp_pos : ∀ σ, 0 < p σ) :
    ∑ σ : V → Bool, p σ * Real.log (p σ / q σ) ≤
      (1 + R) / (1 - α) ^ 2 *
        ∑ i : V, ∑ σ : V → Bool, p σ *
          ∑ u : Bool, siteCondDist p i σ u *
            Real.log (siteCondDist p i σ u / siteCondDist q i σ u) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Φ : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    { toFun := fun σ' v ↦ σ' (e v)
      invFun := fun σ a ↦ σ (e.symm a)
      left_inv := fun σ' ↦ by ext a; simp
      right_inv := fun σ ↦ by ext v; simp }
  let q' : (Fin (Fintype.card V) → Bool) → ℝ := fun σ' ↦ q (Φ σ')
  let p' : (Fin (Fintype.card V) → Bool) → ℝ := fun σ' ↦ p (Φ σ')
  let A' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    Matrix.of fun a b ↦ A (e.symm a) (e.symm b)
  have hq'_pos (σ' : Fin (Fintype.card V) → Bool) : 0 < q' σ' := hq_pos _
  have hp'_pos (σ' : Fin (Fintype.card V) → Bool) : 0 < p' σ' := hp_pos _
  have hq'_prob : IsProbDist q' := isProbDist_iff.mpr
    ⟨fun σ' ↦ (hq'_pos σ').le, by simpa [q', ← Equiv.sum_comp Φ] using hq.sum_eq_one⟩
  have hp'_prob : IsProbDist p' := isProbDist_iff.mpr
    ⟨fun σ' ↦ (hp'_pos σ').le, by simpa [p', ← Equiv.sum_comp Φ] using hp.sum_eq_one⟩
  have hupd (σ' : Fin (Fintype.card V) → Bool) (a : Fin (Fintype.card V)) (u : Bool) :
      Φ (Function.update σ' a u) = Function.update (Φ σ') (e.symm a) u := by
    ext v; by_cases hv : v = e.symm a
    · subst hv; simp [Φ]
    · have hev : e v ≠ a := fun h ↦ hv (by rw [← h]; simp)
      simp [Φ, hv, hev]
  have hcond {π : (V → Bool) → ℝ} (a : Fin (Fintype.card V))
      (σ' : Fin (Fintype.card V) → Bool) (u : Bool) :
      siteCondDist (fun w ↦ π (Φ w)) a σ' u = siteCondDist π (e.symm a) (Φ σ') u := by
    simp only [siteCondDist_def, siteCondMass_def, hupd]
  have hdob' (a b : Fin (Fintype.card V)) : dobrushinMatrix q' a b ≤ A' a b := by
    by_cases hab : a = b
    · subst hab; rw [dobrushinMatrix_diag]; exact hA_nn _ _
    · have heab : e.symm a ≠ e.symm b := fun h ↦ hab (e.symm.injective h)
      rw [dobrushinMatrix_bool_eq_sup'_abs_flip hq'_pos hab]
      refine Finset.sup'_le _ _ fun σ' _ ↦ ?_
      have hnot : Φ (Function.update σ' b (!σ' b)) =
          Function.update (Φ σ') (e.symm b) (!(Φ σ' (e.symm b))) := by
        rw [hupd]; congr 2; simp [Φ]
      rw [hcond a σ' true, hcond a _ true, hnot,
        ← tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist hq_pos (e.symm a) (Φ σ'))
          (isProbDist_siteCondDist hq_pos (e.symm a) _)]
      exact (tvDistVec_siteCondDist_le_dobrushinMatrix q heab (Φ σ') _).trans
        (hdob (e.symm a) (e.symm b))
  have hflip' (σ' : Fin (Fintype.card V) → Bool) (a : Fin (Fintype.card V)) :
      q' (isingFlipSite σ' a) ≤ R * q' σ' := by
    have heq : Φ (isingFlipSite σ' a) = isingFlipSite (Φ σ') (e.symm a) := by
      rw [isingFlipSite_def, isingFlipSite_def, hupd]; congr 2; simp [Φ]
    dsimp only [q']; rw [heq]; exact hflip (Φ σ') (e.symm a)
  have hmain := dobrushin_fin_kl_le_sum_cond_kl hα hq'_prob hq'_pos
    (by ext a b; exact hA_symm.apply (e.symm a) (e.symm b))
    (fun a b ↦ hA_nn (e.symm a) (e.symm b)) hdob'
    (fun a ↦ by simpa [A', ← Equiv.sum_comp e.symm] using hrow (e.symm a))
    hR hflip' hp'_prob hp'_pos
  have hlhs : ∑ σ : V → Bool, p σ * Real.log (p σ / q σ) =
      ∑ σ', p' σ' * Real.log (p' σ' / q' σ') := by
    rw [← Equiv.sum_comp Φ]
  have hrhs : (∑ m : Fin (Fintype.card V), ∑ τ, p' τ *
        ∑ u : Bool, siteCondDist p' m τ u *
          Real.log (siteCondDist p' m τ u / siteCondDist q' m τ u)) =
      ∑ i : V, ∑ σ : V → Bool, p σ *
        ∑ u : Bool, siteCondDist p i σ u *
          Real.log (siteCondDist p i σ u / siteCondDist q i σ u) := by
    rw [← Equiv.sum_comp e.symm]; refine sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp Φ]; refine sum_congr rfl fun σ' _ ↦ ?_
    simp only [p', q', hcond]
  rw [hlhs, ← hrhs]; exact hmain

/-! ### 4. Functional-entropy discrete Log-Sobolev inequality and `Fin 2` witness -/

private lemma sum_stationary_heatBathSite {V : Type*} [Fintype V] [DecidableEq V]
    {π : (V → Bool) → ℝ} (hπ : ∀ σ, 0 < π σ) (m : V) (ψ : (V → Bool) → ℝ) :
    ∑ τ : V → Bool, π τ * (heatBathSite π m *ᵥ ψ) τ = ∑ τ : V → Bool, π τ * ψ τ := by
  have hstat := (isReversibleMeasure_heatBathSite π m).isStationaryMeasure
    (isStochasticMatrix_heatBathSite hπ m)
  calc ∑ τ, π τ * (heatBathSite π m *ᵥ ψ) τ
      = π ⬝ᵥ (heatBathSite π m *ᵥ ψ) := rfl
    _ = (π ᵥ* heatBathSite π m) ⬝ᵥ ψ := Matrix.dotProduct_mulVec π (heatBathSite π m) ψ
    _ = π ⬝ᵥ ψ := by rw [hstat]
    _ = ∑ τ, π τ * ψ τ := rfl

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {F : ℕ → ι → ℝ} {g : ι → ℝ}
    (hF : ∀ i ∈ s, Filter.Tendsto (fun r ↦ F r i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun r ↦ ∑ i ∈ s, F r i) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

/-- **Discrete logarithmic Sobolev inequality for Dobrushin Boolean spin systems** (K. Marton,
*Ann. Probab.* **47** (2019), no. 5, Theorem 1; H. Sambale and A. Sinulis, *Bernoulli* **26**
(2020), no. 3, Theorem 2.1): if `q : (V → Bool) → ℝ` is a strictly positive probability law whose
Dobrushin interdependence matrix is dominated by a symmetric nonnegative matrix `A` with row sums
`≤ α < 1` and single-site spin-flip ratio `q (isingFlipSite σ i) ≤ R * q σ` (`0 ≤ R`), then every
observable `g : (V → Bool) → ℝ` satisfies the discrete logarithmic Sobolev inequality with
constant `(1 + R) / (1 - α)^2`. -/
theorem dobrushin_entropy_sq_le_sum_flip_sq {V : Type*} [Fintype V] [DecidableEq V]
    {q : (V → Bool) → ℝ} {A : Matrix V V ℝ} {α R : ℝ} (hα : α < 1)
    (hq : IsProbDist q) (hq_pos : ∀ σ, 0 < q σ)
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hdob : ∀ i j, dobrushinMatrix q i j ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ α)
    (hR : 0 ≤ R) (hflip : ∀ σ i, q (isingFlipSite σ i) ≤ R * q σ)
    (g : (V → Bool) → ℝ) :
    (∑ σ : V → Bool, q σ * (g σ ^ 2 * Real.log (g σ ^ 2))) -
        (∑ σ : V → Bool, q σ * g σ ^ 2) * Real.log (∑ σ : V → Bool, q σ * g σ ^ 2) ≤
      (1 + R) / (1 - α) ^ 2 *
        ∑ i : V, ∑ σ : V → Bool, q σ * (g σ - g (isingFlipSite σ i)) ^ 2 := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  set K : ℝ := (1 + R) / (1 - α) ^ 2
  have hK_nn : 0 ≤ K := div_nonneg (by linarith) (sq_nonneg _)
  let f : ℕ → (V → Bool) → ℝ := fun r σ ↦ g σ ^ 2 + ((r : ℝ) + 1)⁻¹
  have hf_bound (r : ℕ) :
      (∑ σ : V → Bool, q σ * (f r σ * Real.log (f r σ))) -
          (∑ σ : V → Bool, q σ * f r σ) * Real.log (∑ σ : V → Bool, q σ * f r σ) ≤
        K * ∑ i : V, ∑ σ : V → Bool, q σ * (g σ - g (isingFlipSite σ i)) ^ 2 := by
    have hf_pos (σ : V → Bool) : 0 < f r σ := by dsimp [f]; positivity
    set Z : ℝ := ∑ σ : V → Bool, q σ * f r σ
    have hZ_pos : 0 < Z := sum_pos (fun σ _ ↦ mul_pos (hq_pos σ) (hf_pos σ)) univ_nonempty
    let p : (V → Bool) → ℝ := fun σ ↦ q σ * f r σ / Z
    have hp_pos (σ : V → Bool) : 0 < p σ := div_pos (mul_pos (hq_pos σ) (hf_pos σ)) hZ_pos
    have hp_prob : IsProbDist p := isProbDist_iff.mpr
      ⟨fun σ ↦ (hp_pos σ).le, by simp only [p, ← sum_div]; exact div_self hZ_pos.ne'⟩
    have hent_eq :
        (∑ σ : V → Bool, q σ * (f r σ * Real.log (f r σ))) - Z * Real.log Z =
          Z * ∑ τ : V → Bool, p τ * Real.log (p τ / q τ) := by
      rw [mul_sum]
      have hterm (τ : V → Bool) : Z * (p τ * Real.log (p τ / q τ)) =
          q τ * (f r τ * Real.log (f r τ)) - (q τ * f r τ) * Real.log Z := by
        have h1 : Z * p τ = q τ * f r τ := mul_div_cancel₀ _ hZ_pos.ne'
        have h2 : p τ / q τ = f r τ / Z := by
          dsimp only [p]; field_simp [(hq_pos τ).ne', hZ_pos.ne']
        rw [← mul_assoc, h1, h2, Real.log_div (hf_pos τ).ne' hZ_pos.ne']; ring
      simp_rw [hterm, sum_sub_distrib, ← sum_mul]; dsimp only [Z]
    have hcond_le (m : V) :
        Z * ∑ τ : V → Bool, p τ * ∑ u : Bool, siteCondDist p m τ u *
            Real.log (siteCondDist p m τ u / siteCondDist q m τ u) ≤
          ∑ σ : V → Bool, q σ * (g σ - g (isingFlipSite σ m)) ^ 2 := by
      let Bf : (V → Bool) → ℝ := heatBathSite q m *ᵥ f r
      have hBf_pos (τ : V → Bool) : 0 < Bf τ := by
        dsimp only [Bf]; rw [heatBathSite_mulVec]
        exact sum_pos (fun u _ ↦ mul_pos (siteCondDist_pos hq_pos m τ u) (hf_pos _)) univ_nonempty
      have hBf_upd (τ : V → Bool) (u : Bool) : Bf (Function.update τ m u) = Bf τ := by
        simp [Bf, heatBathSite_mulVec]
      have hrat (τ : V → Bool) (u : Bool) :
          siteCondDist p m τ u / siteCondDist q m τ u = f r (Function.update τ m u) / Bf τ := by
        have hq_mass : siteCondMass q m τ ≠ 0 := (siteCondMass_pos hq_pos m τ).ne'
        have hmp : siteCondMass p m τ = siteCondMass q m τ * Bf τ / Z := by
          dsimp only [Bf]
          rw [siteCondMass_def, heatBathSite_mulVec, mul_sum, ← sum_div]
          refine congrArg (· / Z) (sum_congr rfl fun v _ ↦ ?_)
          rw [siteCondDist_def, ← mul_assoc, mul_div_cancel₀ _ hq_mass]
        have hqu : q (Function.update τ m u) ≠ 0 := (hq_pos _).ne'
        have hBf_ne : Bf τ ≠ 0 := (hBf_pos τ).ne'
        rw [siteCondDist_def, siteCondDist_def, hmp]
        dsimp only [p]
        field_simp [hqu, hq_mass, hBf_ne, hZ_pos.ne']
      let ψ : (V → Bool) → ℝ := fun w ↦ Real.log (f r w / Bf w)
      have hinner (τ : V → Bool) :
          (∑ u : Bool, siteCondDist p m τ u *
            Real.log (siteCondDist p m τ u / siteCondDist q m τ u)) =
            (heatBathSite p m *ᵥ ψ) τ := by
        rw [heatBathSite_mulVec]; refine sum_congr rfl fun u _ ↦ ?_
        rw [hrat, ← hBf_upd τ u]
      simp_rw [hinner]
      rw [sum_stationary_heatBathSite hp_pos m ψ, mul_sum]
      have hZp (τ : V → Bool) : Z * (p τ * ψ τ) = q τ * (f r τ * ψ τ) := by
        dsimp only [p]; rw [← mul_assoc, mul_div_cancel₀ _ hZ_pos.ne', mul_assoc]
      simp_rw [hZp, ← sum_stationary_heatBathSite hq_pos m (fun w ↦ f r w * ψ w)]
      refine sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (hq_pos σ).le
      rw [heatBathSite_mulVec, Fintype.sum_bool]
      have hlog_eq (u : Bool) : f r (Function.update σ m u) * ψ (Function.update σ m u) =
          f r (Function.update σ m u) * Real.log (f r (Function.update σ m u)) -
            f r (Function.update σ m u) * Real.log (Bf σ) := by
        dsimp only [ψ]; rw [hBf_upd, Real.log_div (hf_pos _).ne' (hBf_pos σ).ne', mul_sub]
      have hsum_q : siteCondDist q m σ false = 1 - siteCondDist q m σ true := by
        have := sum_siteCondDist hq_pos m σ; rw [Fintype.sum_bool] at this; linarith
      have hBf_eq : Bf σ = siteCondDist q m σ true * f r (Function.update σ m true) +
          (1 - siteCondDist q m σ true) * f r (Function.update σ m false) := by
        dsimp only [Bf]; rw [heatBathSite_mulVec, Fintype.sum_bool, hsum_q]
      set a := Real.sqrt (f r (Function.update σ m true))
      set b := Real.sqrt (f r (Function.update σ m false))
      have ha2 : a ^ 2 = f r (Function.update σ m true) := Real.sq_sqrt (hf_pos _).le
      have hb2 : b ^ 2 = f r (Function.update σ m false) := Real.sq_sqrt (hf_pos _).le
      have hbern := bernoulli_ent_sq_le (siteCondDist_pos hq_pos m σ true).le
        (by linarith [siteCondDist_pos hq_pos m σ false]) a b
      dsimp only at hbern
      rw [hlog_eq true, hlog_eq false, hsum_q, ← ha2, ← hb2]
      have lhs_eq : siteCondDist q m σ true * (a ^ 2 * Real.log (a ^ 2) - a ^ 2 * Real.log (Bf σ)) +
            (1 - siteCondDist q m σ true) * (b ^ 2 * Real.log (b ^ 2) - b ^ 2 * Real.log (Bf σ)) =
          siteCondDist q m σ true * (a ^ 2 * Real.log (a ^ 2)) +
            (1 - siteCondDist q m σ true) * (b ^ 2 * Real.log (b ^ 2)) -
              (siteCondDist q m σ true * a ^ 2 + (1 - siteCondDist q m σ true) * b ^ 2) *
                Real.log (siteCondDist q m σ true * a ^ 2 +
                  (1 - siteCondDist q m σ true) * b ^ 2) := by
        rw [hBf_eq, ← ha2, ← hb2]; ring
      rw [lhs_eq]
      refine hbern.trans ((sqrt_sq_add_sub_sq_le (by positivity) _ _).trans_eq ?_)
      cases hσ : σ m
      · rw [show Function.update σ m false = σ by rw [← hσ, Function.update_eq_self],
          show Function.update σ m true = isingFlipSite σ m by simp [isingFlipSite_def, hσ]]; ring
      · rw [show Function.update σ m true = σ by rw [← hσ, Function.update_eq_self],
          show Function.update σ m false = isingFlipSite σ m by simp [isingFlipSite_def, hσ]]
    rw [hent_eq]
    calc Z * ∑ τ, p τ * Real.log (p τ / q τ)
        ≤ Z * (K * ∑ m : V, ∑ τ, p τ * ∑ u : Bool, siteCondDist p m τ u *
            Real.log (siteCondDist p m τ u / siteCondDist q m τ u)) :=
          mul_le_mul_of_nonneg_left
            (dobrushin_kl_le_sum_cond_kl hα hq hq_pos hA_symm hA_nn hdob hrow hR hflip
              hp_prob hp_pos) hZ_pos.le
      _ = K * ∑ m : V, (Z * ∑ τ, p τ * ∑ u : Bool, siteCondDist p m τ u *
            Real.log (siteCondDist p m τ u / siteCondDist q m τ u)) := by
          rw [← mul_assoc, mul_comm Z K, mul_assoc, mul_sum]
      _ ≤ K * ∑ m : V, ∑ σ : V → Bool, q σ * (g σ - g (isingFlipSite σ m)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ hcond_le m) hK_nn
  have hcont : Continuous (fun x : ℝ ↦ x * Real.log x) := by fun_prop
  have ht_f (σ : V → Bool) : Filter.Tendsto (fun r : ℕ ↦ f r σ) Filter.atTop (𝓝 (g σ ^ 2)) := by
    simpa [f, one_div] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_sum1 : Filter.Tendsto (fun r : ℕ ↦ ∑ σ, q σ * (f r σ * Real.log (f r σ))) Filter.atTop
      (𝓝 (∑ σ, q σ * (g σ ^ 2 * Real.log (g σ ^ 2)))) :=
    tendsto_sum_atTop univ fun σ _ ↦
      (hcont.continuousAt.tendsto.comp (ht_f σ)).const_mul (q σ)
  have ht_sum2 : Filter.Tendsto (fun r : ℕ ↦ ∑ σ, q σ * f r σ) Filter.atTop
      (𝓝 (∑ σ, q σ * g σ ^ 2)) :=
    tendsto_sum_atTop univ fun σ _ ↦ (ht_f σ).const_mul (q σ)
  have ht_ent : Filter.Tendsto
      (fun r : ℕ ↦ (∑ σ, q σ * (f r σ * Real.log (f r σ))) -
        (∑ σ, q σ * f r σ) * Real.log (∑ σ, q σ * f r σ))
      Filter.atTop
      (𝓝 ((∑ σ, q σ * (g σ ^ 2 * Real.log (g σ ^ 2))) -
        (∑ σ, q σ * g σ ^ 2) * Real.log (∑ σ, q σ * g σ ^ 2))) :=
    ht_sum1.sub (hcont.continuousAt.tendsto.comp ht_sum2)
  exact le_of_tendsto ht_ent (Filter.Eventually.of_forall hf_bound)

/-- Concrete non-vacuity witness on the interacting two-spin Gibbs distribution assigning mass
`3 / 8` to aligned pairs and `1 / 8` to anti-aligned pairs (`0 < C_{0, 1} = 1 / 2 < 1`, spin-flip
ratio `R = 3`): verifies strict positivity of functional entropy and the Marton–Dobrushin discrete
LSI with `(1 + R) / (1 - α)^2 = 16` on the first-coordinate indicator `g(z) = 1_{z_0 = true}`. -/
theorem dobrushin_entropy_sq_twoSpin_witness :
    let q : (Fin 2 → Bool) → ℝ := fun z ↦ if z 0 = z 1 then 3 / 8 else 1 / 8
    let g : (Fin 2 → Bool) → ℝ := fun z ↦ if z 0 then 1 else 0
    IsProbDist q ∧ (∀ z, 0 < q z) ∧ 0 < dobrushinMatrix q 0 1 ∧
      0 < (∑ σ : Fin 2 → Bool, q σ * (g σ ^ 2 * Real.log (g σ ^ 2))) -
        (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) * Real.log (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) ∧
      (∑ σ : Fin 2 → Bool, q σ * (g σ ^ 2 * Real.log (g σ ^ 2))) -
          (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) * Real.log (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) ≤
        16 * ∑ i : Fin 2, ∑ σ : Fin 2 → Bool, q σ * (g σ - g (isingFlipSite σ i)) ^ 2 := by
  intro q g
  let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun t i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2
      invFun := fun σ ↦ (σ 0, σ 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun σ ↦ by ext i; fin_cases i <;> rfl }
  have hq_pos (z : Fin 2 → Bool) : 0 < q z := by dsimp only [q]; split_ifs <;> norm_num
  have hq_prob : IsProbDist q := isProbDist_iff.mpr ⟨fun z ↦ (hq_pos z).le, by
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [e2, q]⟩
  have hmass (i : Fin 2) (z : Fin 2 → Bool) : siteCondMass q i z = 1 / 2 := by
    rw [siteCondMass_def, Fintype.sum_bool]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [q, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases z 1 <;> norm_num
    · simp only [q, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases z 0 <;> norm_num
  have hoff {i j : Fin 2} (hij : i ≠ j) : dobrushinMatrix q i j = 1 / 2 := by
    rw [dobrushinMatrix_bool_eq_sup'_abs_flip hq_pos hij]
    have hterm (z : Fin 2 → Bool) :
        |siteCondDist q i z true - siteCondDist q i (Function.update z j (!z j)) true| = 1 / 2 := by
      simp only [siteCondDist_def, hmass]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simp only [q, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        cases z 1 <;> norm_num
      · simp only [q, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        cases z 0 <;> norm_num
      · exact absurd rfl hij
    simp [hterm]
  have hC01 : dobrushinMatrix q 0 1 = 1 / 2 := hoff (by decide)
  have hC10 : dobrushinMatrix q 1 0 = 1 / 2 := hoff (by decide)
  have hC_symm : (dobrushinMatrix q).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hC01, hC10]
  have hC_row (i : Fin 2) : ∑ j : Fin 2, dobrushinMatrix q i j ≤ 1 / 2 := by
    fin_cases i <;> simp [Fin.sum_univ_two, hC01, hC10]
  have hflip (σ : Fin 2 → Bool) (i : Fin 2) : q (isingFlipSite σ i) ≤ 3 * q σ := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [q, isingFlipSite_def, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases σ 0 <;> cases σ 1 <;> norm_num
    · simp only [q, isingFlipSite_def, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases σ 0 <;> cases σ 1 <;> norm_num
  have hlsi := dobrushin_entropy_sq_le_sum_flip_sq (by norm_num : (1 / 2 : ℝ) < 1)
    hq_prob hq_pos hC_symm (dobrushinMatrix_nonneg q) (fun _ _ ↦ le_rfl) hC_row
    (by norm_num : (0 : ℝ) ≤ 3) hflip g
  rw [show (1 + 3 : ℝ) / (1 - 1 / 2) ^ 2 = 16 by norm_num] at hlsi
  have hsum_zero : ∑ σ : Fin 2 → Bool, q σ * (g σ ^ 2 * Real.log (g σ ^ 2)) = 0 :=
    sum_eq_zero fun σ _ ↦ by dsimp [g]; split_ifs <;> simp
  have hmean : ∑ σ : Fin 2 → Bool, q σ * g σ ^ 2 = 1 / 2 := by
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [e2, q, g]
  have hent_pos : 0 < (∑ σ : Fin 2 → Bool, q σ * (g σ ^ 2 * Real.log (g σ ^ 2))) -
      (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) * Real.log (∑ σ : Fin 2 → Bool, q σ * g σ ^ 2) := by
    rw [hsum_zero, hmean, zero_sub, one_div, Real.log_inv]
    nlinarith [Real.log_pos one_lt_two]
  exact ⟨hq_prob, hq_pos, by linarith, hent_pos, hlsi⟩

end ProbabilityTheory
