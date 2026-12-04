module

public import PaperLib.Optimization.ConsensusBased.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Deterministic Stability and Moment Bounds for Empirical Gibbs–Boltzmann Softmin

This module establishes purely deterministic, dimension-free and particle-count-uniform estimates
for the empirical Gibbs–Boltzmann softmin consensus operator `ConsensusBased.softminPoint` under
Fornasier–Klock–Riedl objective regularity (`ConsensusBased.IsFKRRegularObjective`):

1. **Unified local Lipschitz and quadratic growth**: any FKR-regular objective satisfies
   `|f x - f y| ≤ L_f * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖` and
   `f x - f xStar ≤ L_f * (1 + 2 * ‖x - xStar‖^2)`.
2. **Uniform-in-`N` fourth-moment consensus bound** (`norm_softminPoint_sub_pow_four_le`):
   `‖softminPoint f β x - xStar‖^4 ≤ C_m * (1 + N⁻¹ ∑_i ‖x_i - xStar‖^4)` for a constant `C_m > 0`
   independent of `N ≥ 1`, using a Markov-cancellation argument in the quadratically coercive
   regime.
3. **Shifted-weight partition-function lower bound** (`softmin_denom_lower_bound`):
   whenever `N⁻¹ ∑_i ‖x_i - xStar‖^4 ≤ R₄`, the shifted partition average
   `N⁻¹ ∑_i exp(-(β * (f (x_i) - f xStar)))` is uniformly bounded below by `z_min > 0` independent
   of `N ≥ 1`.
4. **Local Lipschitz stability of empirical softmin** (`norm_softminPoint_sub_softminPoint_sq_le`):
   on the fourth-moment ball `N⁻¹ ∑_i ‖x_i - xStar‖^4 ≤ R₄`,
   `‖softminPoint f β x - softminPoint f β y‖^2 ≤ L_s * (N⁻¹ ∑_i ‖x_i - y_i‖^2)` with `L_s > 0`
   independent of `N ≥ 1`.

## Main results

- `PaperLib.ConsensusBased.local_lipschitz_of_isFKRRegularObjective`: unified local Lipschitz
  bound.
- `PaperLib.ConsensusBased.norm_softminPoint_sub_pow_four_le`: uniform-in-`N` fourth-moment
  consensus bound.
- `PaperLib.ConsensusBased.softmin_denom_lower_bound`: uniform-in-`N` shifted partition-function
  lower bound.
- `PaperLib.ConsensusBased.norm_softminPoint_sub_softminPoint_sq_le`: local Lipschitz stability of
  `softminPoint` on fourth-moment balls.

## References

- M. Fornasier, T. Klock, and K. Riedl, *Consensus-Based Optimization Methods Converge Globally*,
  SIAM Journal on Optimization, 34(3), 2024, pp. 2973–3004,
  DOI: `10.1137/22m1527805`.
- J. A. Carrillo, Y.-P. Choi, C. Totzeck, and O. Tse, *An analytical framework for consensus-based
  global optimization method*, Mathematical Models and Methods in Applied Sciences, 28(6), 2018,
  pp. 1037–1066, DOI: `10.1142/s0218202518500276`.
-/

public section

open scoped BigOperators

open ConsensusBased

namespace PaperLib.ConsensusBased

/-! ### Unified objective growth and elementary exponential Lipschitz estimate -/

/-- Unified at-most-quadratic local Lipschitz bound valid in both branches of
`IsFKRRegularObjective`. -/
theorem local_lipschitz_of_isFKRRegularObjective {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar) :
    ∃ L_f > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      |f x - f y| ≤ L_f * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖ := by
  rcases hf.growthOrCoercive with ⟨L_f, hL_f, _, _, hlip, _⟩ | ⟨L_f, hL_f, _, _, _, _, hlip, _⟩
  · refine ⟨L_f, hL_f, fun x y ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖x - xStar‖ + ‖y - xStar‖ := by
      linarith [norm_nonneg (x - xStar), norm_nonneg (y - xStar)]
    calc
      |f x - f y| ≤ L_f * ‖x - y‖ := hlip x y
      _ = L_f * 1 * ‖x - y‖ := by ring
      _ ≤ L_f * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL_f.le) (norm_nonneg _)
  · exact ⟨L_f, hL_f, hlip⟩

/-- Quadratic upper bound `f x - f xStar ≤ L_f * (1 + 2 * ‖x - xStar‖ ^ 2)` from a unified local
Lipschitz bound. -/
lemma sub_le_quadratic_of_local_lipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {L_f : ℝ} (hL_f : 0 ≤ L_f)
    (hlip : ∀ x y, |f x - f y| ≤ L_f * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    f x - f xStar ≤ L_f * (1 + 2 * ‖x - xStar‖ ^ 2) := by
  have h1 := (le_abs_self _).trans (hlip x xStar)
  rw [sub_self, norm_zero, add_zero] at h1
  have h2 : (1 + ‖x - xStar‖) * ‖x - xStar‖ ≤ 1 + 2 * ‖x - xStar‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - xStar‖ - 1)]
  exact h1.trans (by
    calc L_f * (1 + ‖x - xStar‖) * ‖x - xStar‖ = L_f * ((1 + ‖x - xStar‖) * ‖x - xStar‖) := by ring
      _ ≤ L_f * (1 + 2 * ‖x - xStar‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hL_f)

/-- On `[0, ∞)`, `t ↦ Real.exp (-t)` is `1`-Lipschitz: `|exp (-a) - exp (-b)| ≤ |a - b|`. -/
lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hab)]
  have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have hexp1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have hdiff : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith
  have hea_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [hfac]
  calc
    Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
      mul_le_mul hea_le hdiff hdiff_nn zero_le_one
    _ = -(a - b) := by ring

/-! ### Shift-invariant softmax representation and Cauchy–Schwarz moment inequality -/

/-- Shifted Gibbs weight `Real.exp (-(β * (f x - f xStar)))`. -/
@[expose] noncomputable def shiftGibbsWeight {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(β * (f x - f xStar)))

lemma shiftGibbsWeight_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shiftGibbsWeight f xStar β x = Real.exp (-(β * (f x - f xStar))) := rfl

lemma shiftGibbsWeight_pos {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < shiftGibbsWeight f xStar β x :=
  Real.exp_pos _

lemma shiftGibbsWeight_le_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : ∀ x, f xStar ≤ f x) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    shiftGibbsWeight f xStar β x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (sub_nonneg.mpr (hf x))))

/-- Shift invariance of `Finset.univ.softmax` with respect to subtracting `f xStar`. -/
lemma softmax_eq_shiftGibbsWeight_div {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    Finset.univ.softmax (fun j ↦ -(β * f (x j))) i =
      shiftGibbsWeight f xStar β (x i) / ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) := by
  rw [Finset.softmax_apply]
  have hshift (j : Fin N) :
      Real.exp (-(β * f (x j))) =
        Real.exp (-(β * f xStar)) * shiftGibbsWeight f xStar β (x j) := by
    rw [shiftGibbsWeight, ← Real.exp_add]
    congr 1; ring
  simp_rw [hshift, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Shifted-weight identity for `softminPoint f β x - y` when `N ≥ 1`. -/
lemma softminPoint_sub_eq_inv_sum_smul {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    softminPoint f β x - y =
      (((N : ℝ)⁻¹ * ∑ j : Fin N, shiftGibbsWeight f xStar β (x j))⁻¹) •
        ((N : ℝ)⁻¹ • ∑ i : Fin N, shiftGibbsWeight f xStar β (x i) • (x i - y)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hZpos : 0 < ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) :=
    Finset.sum_pos (fun j _ ↦ shiftGibbsWeight_pos f xStar β (x j)) Finset.univ_nonempty
  have hsum1 : ∑ i : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i = 1 :=
    Finset.sum_softmax Finset.univ_nonempty _
  have hsub : softminPoint f β x - y =
      ∑ i : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i • (x i - y) := by
    rw [softminPoint_def]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
  rw [hsub]
  simp_rw [softmax_eq_shiftGibbsWeight_div f xStar β x, div_eq_inv_mul, mul_smul,
    ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp [hN, hZpos.ne']

/-- Weighted fourth-moment Jensen bound for `softminPoint`:
`‖softminPoint f β x - xStar‖^4 ≤ ∑_i softmax_i * ‖x_i - xStar‖^4`. -/
theorem norm_softminPoint_sub_pow_four_le_weighted {d N : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) :
    ‖softminPoint f β x - xStar‖ ^ 4 ≤
      ∑ i : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i * ‖x i - xStar‖ ^ 4 := by
  let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) i
  have hw_nn (i : Fin N) : 0 ≤ w i := Finset.univ.softmax_nonneg _ i
  have hw_sum : ∑ i : Fin N, w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
  have hsub : softminPoint f β x - xStar = ∑ i : Fin N, w i • (x i - xStar) := by
    rw [softminPoint_def]
    change ∑ i : Fin N, w i • x i - xStar = ∑ i : Fin N, w i • (x i - xStar)
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  have h1 : ‖softminPoint f β x - xStar‖ ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ := by
    rw [hsub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
  have hcs1 : (∑ i : Fin N, w i * ‖x i - xStar‖) ^ 2 ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2 := by
    have hrew : (∑ i : Fin N, w i * ‖x i - xStar‖) =
        ∑ i : Fin N, Real.sqrt (w i) * (Real.sqrt (w i) * ‖x i - xStar‖) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * ‖x i - xStar‖)
    have hs1 : ∑ i : Fin N, Real.sqrt (w i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
    have hs2 : ∑ i : Fin N, (Real.sqrt (w i) * ‖x i - xStar‖) ^ 2 =
        ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn i)]
    rw [hs1, hs2, one_mul] at hcs
    exact hcs
  have hcs2 : (∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2) ^ 2 ≤
      ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 4 := by
    have hrew : (∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2) =
        ∑ i : Fin N, Real.sqrt (w i) * (Real.sqrt (w i) * ‖x i - xStar‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * ‖x i - xStar‖ ^ 2)
    have hs1 : ∑ i : Fin N, Real.sqrt (w i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
    have hs2 : ∑ i : Fin N, (Real.sqrt (w i) * ‖x i - xStar‖ ^ 2) ^ 2 =
        ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 4 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn i)]; ring
    rw [hs1, hs2, one_mul] at hcs
    exact hcs
  have hsq : ‖softminPoint f β x - xStar‖ ^ 2 ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs1
  calc
    ‖softminPoint f β x - xStar‖ ^ 4 = (‖softminPoint f β x - xStar‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 4 := hcs2

/-- Elementary finite-set Markov counting lemma: for `a : Fin N → ℝ` with `a i ≥ 0` and
`Q = N⁻¹ ∑_i a i`, at least `N / 2` indices satisfy `a i ≤ 2 * Q`. -/
private lemma card_filter_le_two_avg_ge_half {N : ℕ} [NeZero N] (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (N : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin N ↦ a i ≤ 2 * ((N : ℝ)⁻¹ * ∑ j, a j)).card :
      ℝ) := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set Q : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, a j
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ a i ≤ 2 * Q
  have hQ_nn : 0 ≤ Q := mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun j _ ↦ ha j)
  rcases hQ_nn.eq_or_lt with hQ0 | hQpos
  · have hS_univ : S = Finset.univ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hsum0 : ∑ j : Fin N, a j = 0 := by
        have hmul : (N : ℝ) * Q = ∑ j : Fin N, a j := by
          dsimp [Q]; rw [mul_inv_cancel_left₀ hN.ne']
        rw [← hmul, ← hQ0, mul_zero]
      have hai0 : a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha j).mp hsum0 i (Finset.mem_univ i)
      linarith
    change (N : ℝ) / 2 ≤ (S.card : ℝ)
    rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    linarith
  · have hcompl_sum : (Sᶜ.card : ℝ) * (2 * Q) ≤ ∑ j : Fin N, a j := by
      calc
        (Sᶜ.card : ℝ) * (2 * Q) = ∑ _i ∈ Sᶜ, (2 * Q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Sᶜ, a i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_le] at hi
          exact hi.le
        _ ≤ ∑ j : Fin N, a j :=
          Finset.sum_le_univ_sum_of_nonneg ha
    have hsum_eq : ∑ j : Fin N, a j = (N : ℝ) * Q := by
      dsimp [Q]; rw [mul_inv_cancel_left₀ hN.ne']
    have hcompl_le : (Sᶜ.card : ℝ) * 2 ≤ (N : ℝ) := by
      have : (Sᶜ.card : ℝ) * 2 * Q ≤ (N : ℝ) * Q := by linarith
      exact le_of_mul_le_mul_right this hQpos
    have hcard_sum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (N : ℝ) := by
      have hnat : S.card + Sᶜ.card = N := by
        simp [Fintype.card_fin]
      exact_mod_cast hnat
    linarith

/-! ### Uniform-in-`N` fourth-moment bound and local Lipschitz stability -/

/-- **Uniform-in-`N` fourth-moment consensus bound**: under `IsFKRRegularObjective f xStar` and
`β > 0`, there exists `C_m > 0` (independent of `N`) such that for all `N ≥ 1` and all particle
configurations `x : Fin N → EuclideanSpace ℝ (Fin d)`,
`‖softminPoint f β x - xStar‖ ^ 4 ≤ C_m * (1 + N⁻¹ * ∑ i, ‖x i - xStar‖ ^ 4)`. -/
theorem norm_softminPoint_sub_pow_four_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C_m > 0, ∀ (N : ℕ) [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)),
      ‖softminPoint f β x - xStar‖ ^ 4 ≤
        C_m * (1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4) := by
  classical
  rcases hf.growthOrCoercive with
    ⟨L_f, hL_f, M_f, hM_f, _, hbdd⟩ | ⟨L_f, hL_f, R_q, hR_q, c_q, hc_q, hlip, hcoerc⟩
  · -- Branch 1: f x - f xStar ≤ M_f globally, so every softmax weight is ≤ exp(β M_f) / N
    refine ⟨Real.exp (β * M_f), Real.exp_pos _, fun N _ x ↦ ?_⟩
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hZ_ge : (N : ℝ) * Real.exp (-(β * M_f)) ≤
        ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) := by
      calc
        (N : ℝ) * Real.exp (-(β * M_f)) = ∑ _j : Fin N, Real.exp (-(β * M_f)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
          have := hbdd (x j)
          nlinarith
    have hwt (i : Fin N) :
        Finset.univ.softmax (fun j ↦ -(β * f (x j))) i ≤ Real.exp (β * M_f) * (N : ℝ)⁻¹ := by
      rw [softmax_eq_shiftGibbsWeight_div f xStar β x i]
      have hnum : shiftGibbsWeight f xStar β (x i) ≤ 1 :=
        shiftGibbsWeight_le_one hf.le hβ.le (x i)
      have hden_pos : 0 < (N : ℝ) * Real.exp (-(β * M_f)) := mul_pos hN (Real.exp_pos _)
      calc
        shiftGibbsWeight f xStar β (x i) / ∑ j : Fin N, shiftGibbsWeight f xStar β (x j)
          ≤ 1 / ((N : ℝ) * Real.exp (-(β * M_f))) :=
            div_le_div₀ zero_le_one hnum hden_pos hZ_ge
        _ = Real.exp (β * M_f) * (N : ℝ)⁻¹ := by
            rw [Real.exp_neg]; field_simp [hN.ne', (Real.exp_pos (β * M_f)).ne']
    have hbase := norm_softminPoint_sub_pow_four_le_weighted f β x xStar
    have hsum_le :
        ∑ i : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i * ‖x i - xStar‖ ^ 4 ≤
          Real.exp (β * M_f) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hwt i) (by positivity)
    have hexp_pos : 0 ≤ Real.exp (β * M_f) := (Real.exp_pos _).le
    linarith
  · -- Branch 2: quadratic coercivity outside R_q + Markov-cancellation!
    set C₀ : ℝ := 2 * (R_q ^ 2 + L_f / c_q) ^ 2
    set C₁ : ℝ := 2 * (4 * L_f / c_q) ^ 2
    set C_m : ℝ := C₀ + C₁ + 2
    have hCm_pos : 0 < C_m := by dsimp [C_m, C₀, C₁]; positivity
    refine ⟨C_m, hCm_pos, fun N _ x ↦ ?_⟩
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    set u : Fin N → ℝ := fun i ↦ ‖x i - xStar‖
    set Q : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, u j ^ 2
    set U₄ : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, u j ^ 4
    have hU₄_nn : 0 ≤ U₄ := mul_nonneg (inv_nonneg.mpr hN.le)
      (Finset.sum_nonneg fun j _ ↦ by positivity)
    have hQ2_le : Q ^ 2 ≤ U₄ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
        (fun j ↦ u j ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hpow4 : ∑ j : Fin N, (u j ^ 2) ^ 2 = ∑ j : Fin N, u j ^ 4 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpow4] at hcs
      dsimp [Q, U₄]
      rw [mul_pow, inv_pow]
      have h1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
      have h2 : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ j : Fin N, u j ^ 4) =
          (N : ℝ)⁻¹ * ∑ j : Fin N, u j ^ 4 := by field_simp [hN.ne']
      linarith
    set A : ℝ := L_f * (1 + 4 * Q)
    let S_good : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ u j ^ 2 ≤ 2 * Q
    have hcard : (N : ℝ) / 2 ≤ (S_good.card : ℝ) :=
      card_filter_le_two_avg_ge_half (fun j ↦ u j ^ 2) (fun j ↦ sq_nonneg _)
    have hZ_ge : ((N : ℝ) / 2) * Real.exp (-(β * A)) ≤
        ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) := by
      calc
        ((N : ℝ) / 2) * Real.exp (-(β * A))
          ≤ (S_good.card : ℝ) * Real.exp (-(β * A)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
        _ = ∑ _j ∈ S_good, Real.exp (-(β * A)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S_good, shiftGibbsWeight f xStar β (x j) := by
            refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
            have huj : u j ^ 2 ≤ 2 * Q := (Finset.mem_filter.mp hj).2
            have hf_le : f (x j) - f xStar ≤ A := by
              have hq := sub_le_quadratic_of_local_lipschitz hL_f.le hlip (x j)
              dsimp [A, u] at huj ⊢
              nlinarith
            nlinarith
        _ ≤ ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ (shiftGibbsWeight_pos f xStar β (x j)).le
    let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) i
    have hw_nn (i : Fin N) : 0 ≤ w i := Finset.univ.softmax_nonneg _ i
    have hw_sum : ∑ i : Fin N, w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
    have hpt (i : Fin N) :
        w i * u i ^ 4 ≤ w i * (C₀ + C₁ * U₄) + 2 * (N : ℝ)⁻¹ * u i ^ 4 := by
      by_cases hfar : R_q < u i ∧ A < c_q * u i ^ 2
      · -- Case 2: coercive tail ⇒ w_i ≤ 2 / N by exact cancellation of exp(-β A)
        have hfi : A ≤ f (x i) - f xStar := hfar.2.le.trans (hcoerc (x i) hfar.1)
        have hwi : w i ≤ 2 * (N : ℝ)⁻¹ := by
          dsimp [w]
          rw [softmax_eq_shiftGibbsWeight_div f xStar β x i]
          have hnum : shiftGibbsWeight f xStar β (x i) ≤ Real.exp (-(β * A)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hden_pos : 0 < ((N : ℝ) / 2) * Real.exp (-(β * A)) :=
            mul_pos (half_pos hN) (Real.exp_pos _)
          calc
            shiftGibbsWeight f xStar β (x i) / ∑ j : Fin N, shiftGibbsWeight f xStar β (x j)
              ≤ Real.exp (-(β * A)) / (((N : ℝ) / 2) * Real.exp (-(β * A))) :=
                div_le_div₀ (Real.exp_nonneg _) hnum hden_pos hZ_ge
            _ = 2 * (N : ℝ)⁻¹ := by
                field_simp [hN.ne', (Real.exp_pos (-(β * A))).ne']
        have h1 : w i * u i ^ 4 ≤ 2 * (N : ℝ)⁻¹ * u i ^ 4 :=
          mul_le_mul_of_nonneg_right hwi (by positivity)
        have h2 : 0 ≤ w i * (C₀ + C₁ * U₄) := mul_nonneg (hw_nn i) (by dsimp [C₀, C₁]; positivity)
        linarith
      · -- Case 1: u_i ≤ R_q or c_q u_i^2 ≤ A ⇒ u_i^4 ≤ C₀ + C₁ * U₄
        have hu2_le : u i ^ 2 ≤ (R_q ^ 2 + L_f / c_q) + (4 * L_f / c_q) * Q := by
          by_cases h1 : u i ≤ R_q
          · have hsq : u i ^ 2 ≤ R_q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hQ_nn : 0 ≤ Q := mul_nonneg (inv_nonneg.mpr hN.le)
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
            have : 0 ≤ L_f / c_q + 4 * L_f / c_q * Q := by positivity
            linarith
          · have h2 : c_q * u i ^ 2 ≤ A := by
              by_contra hgt
              exact hfar ⟨lt_of_not_ge h1, lt_of_not_ge hgt⟩
            have hdiv : u i ^ 2 ≤ A / c_q := (le_div_iff₀' hc_q).mpr h2
            have hAe : A / c_q = L_f / c_q + (4 * L_f / c_q) * Q := by dsimp [A]; ring
            linarith [sq_nonneg R_q]
        have hu4_le : u i ^ 4 ≤ C₀ + C₁ * U₄ := by
          have hsq4 : u i ^ 4 ≤ ((R_q ^ 2 + L_f / c_q) + (4 * L_f / c_q) * Q) ^ 2 := by
            simpa only [show (u i ^ 2) ^ 2 = u i ^ 4 by ring] using
              pow_le_pow_left₀ (sq_nonneg (u i)) hu2_le 2
          have htwo : ((R_q ^ 2 + L_f / c_q) + (4 * L_f / c_q) * Q) ^ 2 ≤
              2 * (R_q ^ 2 + L_f / c_q) ^ 2 + 2 * (4 * L_f / c_q) ^ 2 * Q ^ 2 := by
            nlinarith [sq_nonneg ((R_q ^ 2 + L_f / c_q) - (4 * L_f / c_q) * Q)]
          have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
          have hQ_sub := mul_le_mul_of_nonneg_left hQ2_le hC1_nn
          dsimp [C₀, C₁] at hQ_sub ⊢
          linarith
        have h1 : w i * u i ^ 4 ≤ w i * (C₀ + C₁ * U₄) :=
          mul_le_mul_of_nonneg_left hu4_le (hw_nn i)
        have h2 : 0 ≤ 2 * (N : ℝ)⁻¹ * u i ^ 4 := by positivity
        linarith
    have hbase := norm_softminPoint_sub_pow_four_le_weighted f β x xStar
    have hsum :
        ∑ i : Fin N, w i * u i ^ 4 ≤ (C₀ + C₁ * U₄) + 2 * U₄ := by
      calc
        ∑ i : Fin N, w i * u i ^ 4
          ≤ ∑ i : Fin N, (w i * (C₀ + C₁ * U₄) + 2 * (N : ℝ)⁻¹ * u i ^ 4) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (∑ i : Fin N, w i) * (C₀ + C₁ * U₄) + 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, u i ^ 4) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (C₀ + C₁ * U₄) + 2 * U₄ := by rw [hw_sum, one_mul]
    have hfinal : (C₀ + C₁ * U₄) + 2 * U₄ ≤ C_m * (1 + U₄) := by
      dsimp [C_m]
      have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
      have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
      nlinarith
    exact hbase.trans (hsum.trans hfinal)

/-- **Uniform-in-`N` shifted partition-function lower bound** on any fourth-moment ball:
whenever `N⁻¹ ∑_i ‖x_i - xStar‖^4 ≤ R₄`, the shifted partition average is at least `z_min > 0`
(independent of `N`). -/
theorem softmin_denom_lower_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar)
    {β R₄ : ℝ} (hβ : 0 < β) (_hR₄ : 0 ≤ R₄) :
    ∃ z_min > 0, ∀ (N : ℕ) [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)),
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4 ≤ R₄ →
      z_min ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, shiftGibbsWeight f xStar β (x i) := by
  classical
  obtain ⟨L_f, hL_f, hlip⟩ := local_lipschitz_of_isFKRRegularObjective hf
  set M_A : ℝ := L_f * (3 + 4 * R₄)
  set z_min : ℝ := (1 / 2) * Real.exp (-(β * M_A))
  refine ⟨z_min, by dsimp [z_min]; positivity, fun N _ x hU₄ ↦ ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set U₄ : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - xStar‖ ^ 4
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ‖x j - xStar‖ ^ 4 ≤ 2 * U₄
  have hcard : (N : ℝ) / 2 ≤ (S.card : ℝ) :=
    card_filter_le_two_avg_ge_half (fun j ↦ ‖x j - xStar‖ ^ 4) (fun j ↦ by positivity)
  have hsum_ge : ((N : ℝ) / 2) * Real.exp (-(β * M_A)) ≤
      ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) := by
    calc
      ((N : ℝ) / 2) * Real.exp (-(β * M_A))
        ≤ (S.card : ℝ) * Real.exp (-(β * M_A)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = ∑ _j ∈ S, Real.exp (-(β * M_A)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, shiftGibbsWeight f xStar β (x j) := by
          refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
          have hj4 : ‖x j - xStar‖ ^ 4 ≤ 2 * R₄ :=
            (Finset.mem_filter.mp hj).2.trans (by linarith)
          have hj2 : ‖x j - xStar‖ ^ 2 ≤ 1 + 2 * R₄ := by
            have : ‖x j - xStar‖ ^ 2 ≤ 1 + ‖x j - xStar‖ ^ 4 := by
              nlinarith [sq_nonneg (‖x j - xStar‖ ^ 2 - 1)]
            linarith
          have hf_le : f (x j) - f xStar ≤ M_A := by
            have hq := sub_le_quadratic_of_local_lipschitz hL_f.le hlip (x j)
            dsimp [M_A]
            nlinarith
          nlinarith
      _ ≤ ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ (shiftGibbsWeight_pos f xStar β (x j)).le
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hN.le)
  have hlhs : (N : ℝ)⁻¹ * (((N : ℝ) / 2) * Real.exp (-(β * M_A))) = z_min := by
    dsimp [z_min]; field_simp [hN.ne']
  linarith

/-- **Local Lipschitz stability of empirical softmin on fourth-moment balls**:
under `IsFKRRegularObjective f xStar`, `β > 0`, and `R₄ ≥ 0`, there exists `L_s > 0`
(independent of `N`) such that for all `N ≥ 1` and all `x, y : Fin N → E d` with fourth-moment
averages bounded by `R₄`,
`‖softminPoint f β x - softminPoint f β y‖ ^ 2 ≤ L_s * (N⁻¹ * ∑ i, ‖x i - y i‖ ^ 2)`. -/
theorem norm_softminPoint_sub_softminPoint_sq_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar)
    {β R₄ : ℝ} (hβ : 0 < β) (hR₄ : 0 ≤ R₄) :
    ∃ L_s > 0, ∀ (N : ℕ) [NeZero N] (x y : Fin N → EuclideanSpace ℝ (Fin d)),
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4 ≤ R₄ →
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i - xStar‖ ^ 4 ≤ R₄ →
      ‖softminPoint f β x - softminPoint f β y‖ ^ 2 ≤
        L_s * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
  obtain ⟨L_f, hL_f, hlip⟩ := local_lipschitz_of_isFKRRegularObjective hf
  obtain ⟨C_m, hC_m, hmom⟩ := norm_softminPoint_sub_pow_four_le hf hβ
  obtain ⟨z_min, hz_min, hden⟩ := softmin_denom_lower_bound hf hβ hR₄
  set M_m : ℝ := (C_m * (1 + R₄)) ^ ((1 : ℝ) / 4)
  have hMm_nn : 0 ≤ M_m := Real.rpow_nonneg (by positivity) _
  set K_lin : ℝ := 1 + β * L_f * (1 + 3 * M_m)
  set K_quad : ℝ := β * L_f * (3 + M_m)
  set C_A : ℝ := 2 * K_lin ^ 2 + 4 * K_quad ^ 2
  set L_s : ℝ := z_min⁻¹ ^ 2 * (C_A * (1 + 2 * R₄)) + 1
  refine ⟨L_s, by dsimp [L_s, C_A, K_lin, K_quad]; positivity, fun N _ x y hx4 hy4 ↦ ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set w_x : Fin N → ℝ := fun i ↦ shiftGibbsWeight f xStar β (x i)
  set w_y : Fin N → ℝ := fun i ↦ shiftGibbsWeight f xStar β (y i)
  set Z_x : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, w_x j
  set m_y : EuclideanSpace ℝ (Fin d) := softminPoint f β y
  have hZx_ge : z_min ≤ Z_x := hden N x hx4
  have hZx_pos : 0 < Z_x := hz_min.trans_le hZx_ge
  have hmy_le : ‖m_y - xStar‖ ≤ M_m := by
    have h4 : ‖m_y - xStar‖ ^ 4 ≤ C_m * (1 + R₄) := by
      have h1 := hmom N y
      have h2 : 1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i - xStar‖ ^ 4 ≤ 1 + R₄ := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_m.le)
    have h4_rpow : ‖m_y - xStar‖ = (‖m_y - xStar‖ ^ 4) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ‖m_y - xStar‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [h4_rpow]
    exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hwy_zero : ∑ i : Fin N, w_y i • (y i - m_y) = 0 := by
    have hmy_self := softminPoint_sub_eq_inv_sum_smul f xStar β y m_y
    rw [sub_self] at hmy_self
    have hZy_pos : 0 < (N : ℝ)⁻¹ * ∑ j : Fin N, w_y j :=
      mul_pos (inv_pos.mpr hN)
        (Finset.sum_pos (fun j _ ↦ shiftGibbsWeight_pos f xStar β (y j)) Finset.univ_nonempty)
    have hinv_ne : ((N : ℝ)⁻¹ * ∑ j : Fin N, w_y j)⁻¹ ≠ 0 := inv_ne_zero hZy_pos.ne'
    have hstep1 := (smul_eq_zero.mp hmy_self.symm).resolve_left hinv_ne
    exact (smul_eq_zero.mp hstep1).resolve_left (inv_ne_zero hN.ne')
  have hdiff_eq :
      softminPoint f β x - m_y =
        Z_x⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N,
          (w_x i • (x i - y i) + (w_x i - w_y i) • (y i - m_y))) := by
    rw [softminPoint_sub_eq_inv_sum_smul f xStar β x m_y]
    congr 2
    have hsplit : ∑ i : Fin N, w_x i • (x i - m_y) =
        ∑ i : Fin N, (w_x i • (x i - y i) + w_x i • (y i - m_y)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add, sub_add_sub_cancel]
    rw [hsplit, Finset.sum_add_distrib]
    have hsub0 : ∑ i : Fin N, w_x i • (y i - m_y) =
        ∑ i : Fin N, (w_x i - w_y i) • (y i - m_y) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hwy_zero, sub_zero]
    rw [hsub0, ← Finset.sum_add_distrib]
  let A : Fin N → ℝ := fun i ↦
    1 + β * L_f * (1 + ‖x i - xStar‖ + ‖y i - xStar‖) * (‖y i - xStar‖ + M_m)
  have hA_nn (i : Fin N) : 0 ≤ A i := by dsimp [A]; positivity
  have hterm_bd (i : Fin N) :
      ‖w_x i • (x i - y i) + (w_x i - w_y i) • (y i - m_y)‖ ≤ A i * ‖x i - y i‖ := by
    have hwx1 : |w_x i| ≤ 1 := by
      rw [abs_of_pos (shiftGibbsWeight_pos f xStar β (x i))]
      exact shiftGibbsWeight_le_one hf.le hβ.le (x i)
    have hdw : |w_x i - w_y i| ≤
        β * L_f * (1 + ‖x i - xStar‖ + ‖y i - xStar‖) * ‖x i - y i‖ := by
      have ha : 0 ≤ β * (f (x i) - f xStar) := mul_nonneg hβ.le (sub_nonneg.mpr (hf.le (x i)))
      have hb : 0 ≤ β * (f (y i) - f xStar) := mul_nonneg hβ.le (sub_nonneg.mpr (hf.le (y i)))
      have h1 := abs_exp_neg_sub_exp_neg_le ha hb
      have h2 : |β * (f (x i) - f xStar) - β * (f (y i) - f xStar)| = β * |f (x i) - f (y i)| := by
        rw [show β * (f (x i) - f xStar) - β * (f (y i) - f xStar) = β * (f (x i) - f (y i)) by
          ring, abs_mul, abs_of_pos hβ]
      rw [h2] at h1
      calc
        |w_x i - w_y i| ≤ β * |f (x i) - f (y i)| := h1
        _ ≤ β * (L_f * (1 + ‖x i - xStar‖ + ‖y i - xStar‖) * ‖x i - y i‖) :=
            mul_le_mul_of_nonneg_left (hlip (x i) (y i)) hβ.le
        _ = β * L_f * (1 + ‖x i - xStar‖ + ‖y i - xStar‖) * ‖x i - y i‖ := by ring
    have hym : ‖y i - m_y‖ ≤ ‖y i - xStar‖ + M_m := by
      have htri : ‖y i - m_y‖ ≤ ‖y i - xStar‖ + ‖m_y - xStar‖ := by
        simpa only [norm_sub_rev xStar m_y] using norm_sub_le_norm_sub_add_norm_sub (y i) xStar m_y
      linarith
    have h1 : ‖w_x i • (x i - y i)‖ ≤ 1 * ‖x i - y i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hwx1 (norm_nonneg _)
    have h2 : ‖(w_x i - w_y i) • (y i - m_y)‖ ≤
        (β * L_f * (1 + ‖x i - xStar‖ + ‖y i - xStar‖) * (‖y i - xStar‖ + M_m)) * ‖x i - y i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul hdw hym (norm_nonneg _) (by positivity)
      linarith
    have htri := norm_add_le (w_x i • (x i - y i)) ((w_x i - w_y i) • (y i - m_y))
    dsimp [A]
    linarith
  have hnorm_le :
      ‖softminPoint f β x - m_y‖ ≤
        z_min⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, A i * ‖x i - y i‖) := by
    rw [hdiff_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hZx_pos), abs_of_pos (inv_pos.mpr hN)]
    have hinv_le : Z_x⁻¹ ≤ z_min⁻¹ := inv_anti₀ hz_min hZx_ge
    have hsum_le :
        ‖∑ i : Fin N, (w_x i • (x i - y i) + (w_x i - w_y i) • (y i - m_y))‖ ≤
          ∑ i : Fin N, A i * ‖x i - y i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_bd i)
    exact mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le))
      (mul_nonneg (inv_nonneg.mpr hN.le) (norm_nonneg _)) (inv_nonneg.mpr hz_min.le)
  have hsq :
      ‖softminPoint f β x - m_y‖ ^ 2 ≤
        z_min⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (fun i ↦ ‖x i - y i‖)
    have hcs_avg :
        ((N : ℝ)⁻¹ * ∑ i : Fin N, A i * ‖x i - y i‖) ^ 2 ≤
          ((N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
      rw [mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (N : ℝ)⁻¹)
      linarith
    rw [mul_pow] at h1
    exact h1.trans (by
      calc z_min⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, A i * ‖x i - y i‖) ^ 2
            ≤ z_min⁻¹ ^ 2 * (((N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs_avg (sq_nonneg _)
        _ = _ := by ring)
  have hA2_bd (i : Fin N) : A i ^ 2 ≤ C_A * (1 + ‖x i - xStar‖ ^ 4 + ‖y i - xStar‖ ^ 4) := by
    set a := ‖x i - xStar‖
    set b := ‖y i - xStar‖
    have ha1 : a ≤ 1 + a ^ 2 := by nlinarith only [sq_nonneg (a - 1)]
    have hb1 : b ≤ 1 + b ^ 2 := by nlinarith only [sq_nonneg (b - 1)]
    have hab : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    have hpoly_lin : (1 + a + b) * (b + M_m) ≤ (1 + 3 * M_m) + (3 + M_m) * (a ^ 2 + b ^ 2) := by
      have haM : a * M_m ≤ (1 + a ^ 2) * M_m := mul_le_mul_of_nonneg_right ha1 hMm_nn
      have hbM : b * M_m ≤ (1 + b ^ 2) * M_m := mul_le_mul_of_nonneg_right hb1 hMm_nn
      have hsqa : 0 ≤ a ^ 2 := sq_nonneg a
      have hsqb : 0 ≤ b ^ 2 := sq_nonneg b
      have he1 : (1 + a + b) * (b + M_m) = b + M_m + a * b + a * M_m + b ^ 2 + b * M_m := by ring
      have he2 : (1 + 3 * M_m) + (3 + M_m) * (a ^ 2 + b ^ 2) =
          1 + 3 * M_m + 3 * a ^ 2 + 3 * b ^ 2 + M_m * a ^ 2 + M_m * b ^ 2 := by ring
      have he3 : (1 + a ^ 2) * M_m = M_m + M_m * a ^ 2 := by ring
      have he4 : (1 + b ^ 2) * M_m = M_m + M_m * b ^ 2 := by ring
      linarith only [hb1, hab, haM, hbM, hsqa, hsqb, he1, he2, he3, he4]
    have hA_le : A i ≤ K_lin + K_quad * (a ^ 2 + b ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hpoly_lin (mul_nonneg hβ.le hL_f.le)
      have he : 1 + β * L_f * ((1 + 3 * M_m) + (3 + M_m) * (a ^ 2 + b ^ 2)) =
          K_lin + K_quad * (a ^ 2 + b ^ 2) := by dsimp [K_lin, K_quad]; ring
      change 1 + β * L_f * (1 + a + b) * (b + M_m) ≤ K_lin + K_quad * (a ^ 2 + b ^ 2)
      have he0 : 1 + β * L_f * (1 + a + b) * (b + M_m) =
          1 + β * L_f * ((1 + a + b) * (b + M_m)) := by ring
      linarith only [hmul, he, he0]
    have hA_sq : A i ^ 2 ≤ 2 * K_lin ^ 2 + 2 * K_quad ^ 2 * (a ^ 2 + b ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (hA_nn i) hA_le 2
      have h2 : (K_lin + K_quad * (a ^ 2 + b ^ 2)) ^ 2 ≤
          2 * K_lin ^ 2 + 2 * (K_quad * (a ^ 2 + b ^ 2)) ^ 2 := by
        nlinarith only [sq_nonneg (K_lin - K_quad * (a ^ 2 + b ^ 2))]
      have h3 : (K_quad * (a ^ 2 + b ^ 2)) ^ 2 = K_quad ^ 2 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      linarith only [h1, h2, h3]
    have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
      nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]
    have hstep : 2 * K_quad ^ 2 * (a ^ 2 + b ^ 2) ^ 2 ≤ 4 * K_quad ^ 2 * (a ^ 4 + b ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * K_quad ^ 2)
      have he : 2 * K_quad ^ 2 * (2 * (a ^ 4 + b ^ 4)) = 4 * K_quad ^ 2 * (a ^ 4 + b ^ 4) := by ring
      linarith only [hm, he]
    have hCA1 : 2 * K_lin ^ 2 ≤ C_A := by
      have hnn : 0 ≤ 4 * K_quad ^ 2 := by positivity
      have he : C_A = 2 * K_lin ^ 2 + 4 * K_quad ^ 2 := rfl
      linarith only [hnn, he]
    have hCA2 : 4 * K_quad ^ 2 ≤ C_A := by
      have hnn : 0 ≤ 2 * K_lin ^ 2 := by positivity
      have he : C_A = 2 * K_lin ^ 2 + 4 * K_quad ^ 2 := rfl
      linarith only [hnn, he]
    have hstep2 : 4 * K_quad ^ 2 * (a ^ 4 + b ^ 4) ≤ C_A * (a ^ 4 + b ^ 4) :=
      mul_le_mul_of_nonneg_right hCA2 (by positivity)
    have he_rhs : C_A * (1 + a ^ 4 + b ^ 4) = C_A + C_A * (a ^ 4 + b ^ 4) := by ring
    linarith only [hA_sq, hstep, hCA1, hstep2, he_rhs]
  have havg_A2 : (N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2 ≤ C_A * (1 + 2 * R₄) := by
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, C_A * (1 + ‖x i - xStar‖ ^ 4 + ‖y i - xStar‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hA2_bd i) (inv_nonneg.mpr hN.le)
      _ = C_A * (1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4 +
            (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i - xStar‖ ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [hN.ne']
      _ ≤ C_A * (1 + 2 * R₄) := by
          have hCA_nn : 0 ≤ C_A := by dsimp [C_A, K_lin, K_quad]; positivity
          exact mul_le_mul_of_nonneg_left (by linarith) hCA_nn
  have hL_ge : z_min⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, A i ^ 2) ≤ L_s := by
    have h1 := mul_le_mul_of_nonneg_left havg_A2 (sq_nonneg z_min⁻¹)
    dsimp [L_s]
    linarith
  exact hsq.trans (mul_le_mul_of_nonneg_right hL_ge
    (mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)))

end PaperLib.ConsensusBased
