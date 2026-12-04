module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Monic Polynomial Circle Lower Bounds and Countable Vanishing-Product Polynomials

This module establishes the Cauchy circle-integral leading-coefficient identity for complex
polynomials, the resulting circle-supremum lower bound for monic polynomials, and an unconditional
vanishing-product polynomial construction valid for every countable bounded subset of `ℂ`:

1. **Circle-integral leading-coefficient identity and sphere lower bound**:
   `Complex.circleIntegral_inv_sub_pow_mul_polynomial_eval` recovers `P.coeff n` as the normalized
   circle integral of `((z - w₀) ^ (n + 1))⁻¹ * P.eval z` over `Metric.sphere w₀ |δ|` whenever
   `P.natDegree ≤ n` and `δ ≠ 0`. From this identity and the circle-integral norm estimate,
   `Complex.exists_mem_sphere_norm_leadingCoeff_mul_pow_le_norm_eval` and
   `Complex.exists_mem_sphere_pow_le_norm_eval_of_monic` show that every monic complex polynomial
   `P` attains `δ ^ P.natDegree ≤ ‖P.eval w‖` at some point `w ∈ Metric.sphere w₀ δ` (`0 < δ`).
2. **Countable vanishing-product polynomials**:
   `Complex.vanishingProdPoly` forms the degree-`n` monic polynomial
   `∏ j ∈ Finset.range n, (X - C (e j))` associated with an enumeration `e : ℕ → ℂ`.
   For any countable subset `E ⊆ Metric.closedBall (0 : ℂ) R`,
   `Complex.exists_monic_poly_seq_for_countable` produces a sequence `T : ℕ → ℂ[X]` of monic
   polynomials of degree `n` that eventually vanish pointwise on `E`, satisfy the uniform disc
   bound `‖(T n).eval w‖ ≤ (2 * R) ^ n` on `Metric.closedBall (0 : ℂ) R`, and satisfy the sphere
   lower bound `∃ w ∈ Metric.sphere w₀ δ, δ ^ n ≤ ‖(T n).eval w‖` on every circle `δ > 0`.
3. **Sharpness and non-vacuity witnesses**:
   `Complex.norm_monomial_pow_eval_eq_of_mem_sphere` verifies that `X ^ n` achieves equality on
   `Metric.sphere 0 δ`, `Complex.not_exists_mem_sphere_pow_le_norm_eval_zero` verifies that the
   monic/nonzero-leading-coefficient hypothesis cannot be dropped, and
   `Complex.not_exists_nonzero_poly_seq_eventually_eval_eq_zero_of_uncountable` together with
   `Complex.not_exists_nonzero_poly_seq_eventually_eval_eq_zero_ball` shows that countability of
   `E` is sharp.

## Main declarations

* `Complex.circleIntegral_inv_sub_pow_mul_polynomial_eval`: normalized circle integral recovering
  `P.coeff n` for `P.natDegree ≤ n` and `δ ≠ 0`.
* `Complex.exists_mem_sphere_norm_leadingCoeff_mul_pow_le_norm_eval`,
  `Complex.exists_mem_sphere_pow_le_norm_eval_of_monic`: sphere maximum lower bounds for complex
  and monic polynomials.
* `Complex.vanishingProdPoly`, `Complex.vanishingProdPoly_def`, `Complex.vanishingProdPoly_eval`,
  `Complex.vanishingProdPoly_zero`, `Complex.vanishingProdPoly_succ`,
  `Complex.vanishingProdPoly_monic`, `Complex.vanishingProdPoly_natDegree`,
  `Complex.vanishingProdPoly_eval_eq_zero_of_lt`, `Complex.norm_vanishingProdPoly_eval_le`,
  `Complex.exists_mem_sphere_pow_le_norm_vanishingProdPoly_eval`: vanishing-product polynomials and
  their algebraic and analytic API.
* `Complex.exists_monic_poly_seq_for_countable`: unconditional monic vanishing sequence for any
  countable subset of a closed disc.
* `Complex.norm_monomial_pow_eval_eq_of_mem_sphere`,
  `Complex.not_exists_mem_sphere_pow_le_norm_eval_zero`,
  `Complex.not_exists_nonzero_poly_seq_eventually_eval_eq_zero_of_uncountable`,
  `Complex.not_exists_nonzero_poly_seq_eventually_eval_eq_zero_ball`: sharpness and non-vacuity
  witnesses.
-/

@[expose] public section

open Filter Metric Polynomial Set
open scoped Real

namespace Complex

section CircleLowerBound

private lemma comp_X_add_C_natDegree (P : ℂ[X]) (w₀ : ℂ) :
    (P.comp (X + C w₀)).natDegree = P.natDegree := by
  have hdeg : (X + C w₀ : ℂ[X]).natDegree = 1 := natDegree_X_add_C w₀
  rw [natDegree_comp, hdeg, mul_one]

private lemma comp_X_add_C_coeff_eq {P : ℂ[X]} {n : ℕ} (w₀ : ℂ) (hn : P.natDegree ≤ n) :
    (P.comp (X + C w₀)).coeff n = P.coeff n := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (by rwa [comp_X_add_C_natDegree])]
  · have hmonic : (X + C w₀ : ℂ[X]).Monic := monic_X_add_C w₀
    have hdeg : (P.comp (X + C w₀)).natDegree = P.natDegree := comp_X_add_C_natDegree P w₀
    calc
      (P.comp (X + C w₀)).coeff P.natDegree
          = (P.comp (X + C w₀)).leadingCoeff := by rw [← hdeg, coeff_natDegree]
      _ = P.leadingCoeff * (X + C w₀).leadingCoeff ^ P.natDegree := by
          rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero)]
      _ = P.leadingCoeff := by rw [hmonic.leadingCoeff, one_pow, mul_one]
      _ = P.coeff P.natDegree := by rw [coeff_natDegree]

/-- **Circle-integral leading-coefficient identity**: for any complex polynomial `P : ℂ[X]`,
center `w₀ : ℂ`, nonzero radius `δ : ℝ`, and `n : ℕ` with `P.natDegree ≤ n`,
`(2 * π * I)⁻¹ * ∮ z in C(w₀, δ), ((z - w₀) ^ (n + 1))⁻¹ * P.eval z = P.coeff n`. -/
theorem circleIntegral_inv_sub_pow_mul_polynomial_eval (P : ℂ[X]) (w₀ : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(w₀, δ), ((z - w₀) ^ (n + 1))⁻¹ * P.eval z = P.coeff n := by
  let Q : ℂ[X] := P.comp (X + C w₀)
  have hQdeg : Q.natDegree < n + 1 := by
    rw [comp_X_add_C_natDegree]
    exact Nat.lt_succ_of_le hn
  have hQcoeff : Q.coeff n = P.coeff n := comp_X_add_C_coeff_eq w₀ hn
  have hcongr :
      (∮ z in C(w₀, δ), ((z - w₀) ^ (n + 1))⁻¹ * P.eval z) =
        ∮ z in C(w₀, δ), ∑ k ∈ Finset.range (n + 1),
          Q.coeff k * (z - w₀) ^ ((k : ℤ) - (n + 1 : ℤ)) := by
    refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ hδ
    filter_upwards [self_mem_codiscreteWithin (sphere w₀ |δ|)] with z hz
    have hz_ne : z - w₀ ≠ 0 := by
      rw [mem_sphere_iff_norm] at hz
      intro h0
      rw [h0, norm_zero] at hz
      exact hδ (abs_eq_zero.mp hz.symm)
    have hPeval : P.eval z = ∑ k ∈ Finset.range (n + 1), Q.coeff k * (z - w₀) ^ k := by
      have h1 : Q.eval (z - w₀) = P.eval z := by simp [Q, eval_comp]
      rw [← h1, eval_eq_sum_range' hQdeg]
    rw [hPeval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_sub₀ hz_ne]
    norm_cast
    ring
  have hint : ∀ k ∈ Finset.range (n + 1),
      CircleIntegrable (fun z : ℂ ↦ Q.coeff k * (z - w₀) ^ ((k : ℤ) - (n + 1 : ℤ))) w₀ δ := by
    intro k _
    refine ContinuousOn.circleIntegrable' ?_
    refine continuousOn_const.mul ?_
    refine ContinuousOn.zpow₀ (continuous_id.sub continuous_const).continuousOn _ fun z hz ↦ ?_
    left
    rw [mem_sphere_iff_norm] at hz
    intro h0
    change z - w₀ = 0 at h0
    rw [h0, norm_zero] at hz
    exact hδ (abs_eq_zero.mp hz.symm)
  have hsum :
      (∮ z in C(w₀, δ), ∑ k ∈ Finset.range (n + 1),
          Q.coeff k * (z - w₀) ^ ((k : ℤ) - (n + 1 : ℤ))) =
        Q.coeff n * (2 * π * I) := by
    rw [circleIntegral.integral_fun_sum hint]
    rw [Finset.sum_eq_single n]
    · rw [circleIntegral.integral_const_mul]
      have hexp : (n : ℤ) - (n + 1 : ℤ) = -1 := by omega
      simp [hexp, circleIntegral.integral_sub_center_inv w₀ hδ]
    · intro k _ hkn
      rw [circleIntegral.integral_const_mul]
      have hexp : (k : ℤ) - (n + 1 : ℤ) ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hexp, mul_zero]
    · intro hn'
      exact False.elim (hn' (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  rw [hcongr, hsum, hQcoeff]
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [h2piI]

/-- Every complex polynomial `P : ℂ[X]` attains at least `‖P.leadingCoeff‖ * δ ^ P.natDegree`
in modulus at some point of every circle `Metric.sphere w₀ δ` (`0 < δ`). -/
theorem exists_mem_sphere_norm_leadingCoeff_mul_pow_le_norm_eval (P : ℂ[X]) (w₀ : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ w ∈ Metric.sphere w₀ δ, ‖P.leadingCoeff‖ * δ ^ P.natDegree ≤ ‖P.eval w‖ := by
  have hcomp : IsCompact (Metric.sphere w₀ δ) := isCompact_sphere w₀ δ
  have hne : (Metric.sphere w₀ δ).Nonempty := NormedSpace.sphere_nonempty.mpr hδ.le
  obtain ⟨w, hw, hmax⟩ :=
    hcomp.exists_isMaxOn hne P.continuous.norm.continuousOn
  refine ⟨w, hw, ?_⟩
  have hid := circleIntegral_inv_sub_pow_mul_polynomial_eval P w₀ hδ.ne' (n := P.natDegree) le_rfl
  rw [coeff_natDegree] at hid
  have hbound :
      ‖(2 * π * I : ℂ)⁻¹ •
          ∮ z in C(w₀, δ), ((z - w₀) ^ (P.natDegree + 1))⁻¹ * P.eval z‖ ≤
        δ * ((δ ^ (P.natDegree + 1))⁻¹ * ‖P.eval w‖) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ.le fun z hz ↦ ?_
    have hz_norm : ‖z - w₀‖ = δ := mem_sphere_iff_norm.mp hz
    rw [norm_mul, norm_inv, norm_pow, hz_norm]
    exact mul_le_mul_of_nonneg_left (hmax hz) (by positivity)
  rw [smul_eq_mul, hid] at hbound
  have hpow_pos : 0 < δ ^ P.natDegree := pow_pos hδ _
  have hrhs :
      δ * ((δ ^ (P.natDegree + 1))⁻¹ * ‖P.eval w‖) = (δ ^ P.natDegree)⁻¹ * ‖P.eval w‖ := by
    rw [pow_succ]
    field_simp [hδ.ne', hpow_pos.ne']
  rw [hrhs] at hbound
  calc
    ‖P.leadingCoeff‖ * δ ^ P.natDegree
        ≤ ((δ ^ P.natDegree)⁻¹ * ‖P.eval w‖) * δ ^ P.natDegree :=
          mul_le_mul_of_nonneg_right hbound hpow_pos.le
    _ = ‖P.eval w‖ := by field_simp [hpow_pos.ne']

/-- Every monic complex polynomial `P : ℂ[X]` attains at least `δ ^ P.natDegree` in modulus at
some point of every circle `Metric.sphere w₀ δ` (`0 < δ`). -/
theorem exists_mem_sphere_pow_le_norm_eval_of_monic {P : ℂ[X]} (hP : P.Monic) (w₀ : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ w ∈ Metric.sphere w₀ δ, δ ^ P.natDegree ≤ ‖P.eval w‖ := by
  obtain ⟨w, hw, hle⟩ := exists_mem_sphere_norm_leadingCoeff_mul_pow_le_norm_eval P w₀ hδ
  rw [hP.leadingCoeff, norm_one, one_mul] at hle
  exact ⟨w, hw, hle⟩

end CircleLowerBound

section VanishingProdPoly

/-- The degree-`n` monic polynomial `∏ j ∈ Finset.range n, (X - C (e j))` vanishing on the first
`n` terms of a complex sequence `e : ℕ → ℂ`. -/
noncomputable def vanishingProdPoly (e : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range n, (X - C (e j))

/-- Definitional formula for `Complex.vanishingProdPoly`. -/
theorem vanishingProdPoly_def (e : ℕ → ℂ) (n : ℕ) :
    vanishingProdPoly e n = ∏ j ∈ Finset.range n, (X - C (e j)) :=
  rfl

/-- Evaluation of `Complex.vanishingProdPoly` at `w : ℂ`. -/
@[simp, grind =]
theorem vanishingProdPoly_eval (e : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    (vanishingProdPoly e n).eval w = ∏ j ∈ Finset.range n, (w - e j) := by
  simp [vanishingProdPoly, eval_prod]

/-- The degree-`0` vanishing-product polynomial is `1`. -/
@[simp]
theorem vanishingProdPoly_zero (e : ℕ → ℂ) : vanishingProdPoly e 0 = 1 := by
  simp [vanishingProdPoly]

/-- Successor recurrence for `Complex.vanishingProdPoly`. -/
theorem vanishingProdPoly_succ (e : ℕ → ℂ) (n : ℕ) :
    vanishingProdPoly e (n + 1) = vanishingProdPoly e n * (X - C (e n)) := by
  simp [vanishingProdPoly, Finset.prod_range_succ]

/-- Every vanishing-product polynomial is monic. -/
theorem vanishingProdPoly_monic (e : ℕ → ℂ) (n : ℕ) : (vanishingProdPoly e n).Monic := by
  rw [vanishingProdPoly_def]
  exact monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (e j)

/-- The degree of `vanishingProdPoly e n` equals `n`. -/
theorem vanishingProdPoly_natDegree (e : ℕ → ℂ) (n : ℕ) :
    (vanishingProdPoly e n).natDegree = n := by
  rw [vanishingProdPoly_def,
    natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (e j)]
  simp

/-- `vanishingProdPoly e n` vanishes at `e j` for every `j < n`. -/
theorem vanishingProdPoly_eval_eq_zero_of_lt (e : ℕ → ℂ) {j n : ℕ} (h : j < n) :
    (vanishingProdPoly e n).eval (e j) = 0 := by
  rw [vanishingProdPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (e j))

/-- Uniform disc upper bound: if `‖e j‖ ≤ R` for all `j < n` and `‖w‖ ≤ R`, then
`‖(vanishingProdPoly e n).eval w‖ ≤ (2 * R) ^ n`. -/
theorem norm_vanishingProdPoly_eval_le (e : ℕ → ℂ) (n : ℕ) {R : ℝ}
    (he : ∀ j < n, ‖e j‖ ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(vanishingProdPoly e n).eval w‖ ≤ (2 * R) ^ n := by
  rw [vanishingProdPoly_eval, norm_prod]
  calc
    ∏ j ∈ Finset.range n, ‖w - e j‖
        ≤ ∏ _ ∈ Finset.range n, (2 * R) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j hj ↦ ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          calc
            ‖w - e j‖ ≤ ‖w‖ + ‖e j‖ := norm_sub_le w (e j)
            _ ≤ R + R := add_le_add hw (he j hj_lt)
            _ = 2 * R := (two_mul R).symm
    _ = (2 * R) ^ n := by rw [Finset.prod_const, Finset.card_range]

/-- Every vanishing-product polynomial `vanishingProdPoly e n` attains modulus at least `δ ^ n` on
every circle `Metric.sphere w₀ δ` (`0 < δ`). -/
theorem exists_mem_sphere_pow_le_norm_vanishingProdPoly_eval (e : ℕ → ℂ) (n : ℕ) (w₀ : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ w ∈ Metric.sphere w₀ δ, δ ^ n ≤ ‖(vanishingProdPoly e n).eval w‖ := by
  have h := exists_mem_sphere_pow_le_norm_eval_of_monic (vanishingProdPoly_monic e n) w₀ hδ
  rwa [vanishingProdPoly_natDegree] at h

/-- **Unconditional vanishing monic polynomial sequence for any countable bounded set**:
for every countable subset `E ⊆ Metric.closedBall (0 : ℂ) R`, there exists a sequence
`T : ℕ → ℂ[X]` of monic polynomials of degree `n` that eventually vanish at every `w ∈ E`,
satisfy `‖(T n).eval w‖ ≤ (2 * R) ^ n` on `Metric.closedBall (0 : ℂ) R`, and attain modulus at
least `δ ^ n` on every circle `Metric.sphere w₀ δ` (`0 < δ`). -/
theorem exists_monic_poly_seq_for_countable {E : Set ℂ} {R : ℝ} (hE : E.Countable)
    (hER : E ⊆ Metric.closedBall (0 : ℂ) R) :
    ∃ T : ℕ → ℂ[X],
      (∀ n, (T n).Monic ∧ (T n).natDegree = n) ∧
      (∀ w ∈ E, ∀ᶠ n in atTop, (T n).eval w = 0) ∧
      (∀ n, ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖(T n).eval w‖ ≤ (2 * R) ^ n) ∧
      (∀ n (w₀ : ℂ) {δ : ℝ}, 0 < δ → ∃ w ∈ Metric.sphere w₀ δ, δ ^ n ≤ ‖(T n).eval w‖) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · refine ⟨vanishingProdPoly (fun _ ↦ 0),
      fun n ↦ ⟨vanishingProdPoly_monic _ n, vanishingProdPoly_natDegree _ n⟩,
      fun _ hw ↦ False.elim hw, fun n w hw ↦ ?_,
      fun n w₀ δ hδ ↦ exists_mem_sphere_pow_le_norm_vanishingProdPoly_eval _ n w₀ hδ⟩
    have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
    refine norm_vanishingProdPoly_eval_le _ n (fun _ _ ↦ ?_) hw'
    rw [norm_zero]
    exact (norm_nonneg w).trans hw'
  · obtain ⟨e, rfl⟩ := hE.exists_eq_range hne
    refine ⟨vanishingProdPoly e,
      fun n ↦ ⟨vanishingProdPoly_monic e n, vanishingProdPoly_natDegree e n⟩,
      ?_, ?_, fun n w₀ δ hδ ↦ exists_mem_sphere_pow_le_norm_vanishingProdPoly_eval e n w₀ hδ⟩
    · rintro _ ⟨j, rfl⟩
      rw [eventually_atTop]
      exact ⟨j + 1, fun n hn ↦ vanishingProdPoly_eval_eq_zero_of_lt e (Nat.lt_of_succ_le hn)⟩
    · intro n w hw
      have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
      refine norm_vanishingProdPoly_eval_le e n (fun j _ ↦ ?_) hw'
      have hj : e j ∈ Metric.closedBall (0 : ℂ) R := hER (mem_range_self j)
      simpa [mem_closedBall_zero_iff] using hj

end VanishingProdPoly

section Witnesses

/-- Equality witness for `Complex.exists_mem_sphere_pow_le_norm_eval_of_monic`: the monic monomial
`X ^ n` has constant modulus `δ ^ n` on `Metric.sphere 0 δ`. -/
theorem norm_monomial_pow_eval_eq_of_mem_sphere (n : ℕ) {δ : ℝ} {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) δ) :
    ‖((X : ℂ[X]) ^ n).eval w‖ = δ ^ n := by
  have hwn : ‖w‖ = δ := by simpa [mem_sphere_zero_iff_norm] using hw
  rw [eval_pow, eval_X, norm_pow, hwn]

/-- Negative witness showing the monic / nonzero leading coefficient hypothesis in
`Complex.exists_mem_sphere_pow_le_norm_eval_of_monic` is essential: the zero polynomial fails
`δ ^ 1 ≤ ‖(0 : ℂ[X]).eval w‖` on every positive-radius circle. -/
theorem not_exists_mem_sphere_pow_le_norm_eval_zero (w₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ w ∈ Metric.sphere w₀ δ, δ ^ 1 ≤ ‖(0 : ℂ[X]).eval w‖ := by
  rintro ⟨w, -, hle⟩
  rw [eval_zero, norm_zero, pow_one] at hle
  exact not_le_of_gt hδ hle

/-- Sharpness of countability: on any uncountable set `E : Set ℂ`, no sequence of nonzero
polynomials can eventually vanish at every point of `E`. -/
theorem not_exists_nonzero_poly_seq_eventually_eval_eq_zero_of_uncountable {E : Set ℂ}
    (hE : ¬ E.Countable) :
    ¬ ∃ T : ℕ → ℂ[X], (∀ n, T n ≠ 0) ∧ (∀ w ∈ E, ∀ᶠ n in atTop, (T n).eval w = 0) := by
  rintro ⟨T, hT, hzero⟩
  apply hE
  have hsub : E ⊆ ⋃ n : ℕ, {w : ℂ | (T n).IsRoot w} := by
    intro w hw
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero w hw)
    exact mem_iUnion.mpr ⟨N, hN N le_rfl⟩
  exact (countable_iUnion fun n ↦ (finite_setOfPred_isRoot (hT n)).countable).mono hsub

/-- Concrete sharpness witness on the open unit disc `Metric.ball (0 : ℂ) 1`: no sequence of
nonzero polynomials can eventually vanish pointwise on `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_nonzero_poly_seq_eventually_eval_eq_zero_ball :
    ¬ ∃ T : ℕ → ℂ[X],
        (∀ n, T n ≠ 0) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ᶠ n in atTop, (T n).eval w = 0) := by
  refine not_exists_nonzero_poly_seq_eventually_eval_eq_zero_of_uncountable fun hcnt ↦ ?_
  have hsub : (Complex.ofReal '' Ioo (0 : ℝ) 1) ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hIoo : (Ioo (0 : ℝ) 1).Countable :=
    countable_of_injective_of_countable_image Complex.ofReal_injective.injOn (hcnt.mono hsub)
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real zero_lt_one] at hIoo
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hIoo

end Witnesses

end Complex
