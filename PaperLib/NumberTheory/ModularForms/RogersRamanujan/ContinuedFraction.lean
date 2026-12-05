module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Analytic Rogers--Ramanujan Identities and Continued Fraction Convergence

Analytic theory of the Rogers--Ramanujan identities, Schur's finite Gaussian $q$-binomial
continuants, Rogers' (1894) continued fraction convergence theorem over complete normed fields, and
the canonical real and upper-half-plane Rogers--Ramanujan continued fractions:

1. **Analytic Rogers--Ramanujan sum--product identities (`QSeries`)**: modulo-$5$ base-splitting of
   `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`, the first and second Rogers--Ramanujan
   identities over any complete normed field `𝕜` for $\lVert q \rVert < 1$ via
   `QCalculus.tsum_weak_bailey_lemma`, Euler's and Slater's pentagonal Bailey pairs, and Jacobi's
   triple product, and the infinite-product expansion `qPochhammerInf_rogersRamanujan_div_eq_tprod`.
2. **Generalized continued fraction and Rogers' convergence theorem (`GenContFract`)**:
   `GenContFract.rogersRamanujanCore` and `GenContFract.rogersRamanujan`, Schur's continuant
   polynomials `rogersRamanujanNum` and `rogersRamanujanDen`, dominated-convergence limits, and
   `GenContFract.tendsto_convs_rogersRamanujan` over any complete normed field `𝕜`.
3. **Real and upper-half-plane Rogers--Ramanujan functions (`Real`, `ModularForm`)**:
   `Real.fifthRoot`, `Real.rogersRamanujanCF` on $|q| < 1$ with infinite-product and positivity
   theorems, and `ModularForm.rogersRamanujan` on `UpperHalfPlane` with Siegel-function quotient
   representation, manifold holomorphy `MDiff`, and imaginary-axis compatibility.

## Main declarations

* `QSeries.qPochhammer_five_mul`, `QSeries.qPochhammerInf_eq_mul_mod5`,
  `QSeries.summable_rogersRamanujan_first`, `QSeries.tsum_rogersRamanujan_first`,
  `QSeries.summable_rogersRamanujan_second`, `QSeries.tsum_rogersRamanujan_second`,
  `QSeries.qPochhammerInf_rogersRamanujan_div_eq_tprod`.
* `GenContFract.rogersRamanujanCore`, `GenContFract.rogersRamanujan`,
  `GenContFract.convs_rogersRamanujan_succ`, `GenContFract.rogersRamanujanNum`,
  `GenContFract.rogersRamanujanDen`, `GenContFract.nums_rogersRamanujanCore_succ`,
  `GenContFract.dens_rogersRamanujanCore_succ`, `GenContFract.convs_rogersRamanujanCore_succ`,
  `GenContFract.tendsto_rogersRamanujanNum_tsum`, `GenContFract.tendsto_rogersRamanujanDen_tsum`,
  `GenContFract.tendsto_rogersRamanujanNum`, `GenContFract.tendsto_rogersRamanujanDen`,
  `GenContFract.tendsto_convs_rogersRamanujanCore`, `GenContFract.tendsto_convs_rogersRamanujan`.
* `Real.fifthRoot`, `Real.rogersRamanujanCF`, `Real.tendsto_convs_rogersRamanujan`,
  `Real.tendsto_convs_rogersRamanujan_of_nonneg`, `Real.rogersRamanujanCF_eq_qPochhammerInf`,
  `Real.rogersRamanujanCF_eq_tprod`, `Real.rogersRamanujanCF_ne_zero`,
  `Real.rogersRamanujanCF_pos`, `Real.rogersRamanujanCF_one_half_pos`,
  `Real.rogersRamanujanCF_neg_one_half_neg`.
* `ModularForm.rogersRamanujan`, `ModularForm.tendsto_convs_rogersRamanujan`,
  `ModularForm.rogersRamanujan_eq_qPochhammerInf`, `ModularForm.rogersRamanujan_ne_zero`,
  `ModularForm.rogersRamanujan_eq_siegelFunction_div`,
  `ModularForm.mdifferentiable_rogersRamanujan`, `ModularForm.rogersRamanujan_imagAxis`.
-/

@[expose] public section

private lemma qPochhammerInf_pow_five_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) : TauCeti.qPochhammerInf (q ^ r) (q ^ 5) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr.ne')

private lemma rogersRamanujan_quotient_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) ≠ 0 := by
  have h1 := qPochhammerInf_pow_five_ne_zero hq one_pos; rw [pow_one] at h1
  exact div_ne_zero (mul_ne_zero h1 (qPochhammerInf_pow_five_ne_zero hq (by decide)))
    (mul_ne_zero (qPochhammerInf_pow_five_ne_zero hq two_pos)
      (qPochhammerInf_pow_five_ne_zero hq (by decide)))

/-! ### Part 1: Analytic First and Second Rogers--Ramanujan Identities -/

namespace QSeries

/-- Modulo-$5$ finite $q$-Pochhammer base-splitting identity in any commutative ring `R`. -/
theorem qPochhammer_five_mul {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (5 * k) =
      TauCeti.qPochhammer a (q ^ 5) k * TauCeti.qPochhammer (a * q) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) k * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 5 * (k + 1) = ((((5 * k + 1) + 1) + 1) + 1) + 1 by omega,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_mul,
      pow_succ q (5 * k + 3), pow_succ q (5 * k + 2), pow_succ q (5 * k + 1), pow_succ q (5 * k)]
    ring

section AnalyticRogersRamanujan

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Modulo-$5$ infinite $q$-Pochhammer base-splitting identity for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem qPochhammerInf_eq_mul_mod5 (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 5) * TauCeti.qPochhammerInf (a * q) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (a * q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 4) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h5 : Filter.Tendsto (fun k : ℕ ↦ 5 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 5 h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by decide)⟩
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq a).comp h5)
    ((((((TauCeti.tendsto_qPochhammer hq5 a).mul (TauCeti.tendsto_qPochhammer hq5 (a * q))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 2))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 3))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 4))).congr
        fun k ↦ (qPochhammer_five_mul a q k).symm)

private lemma qPochhammerInf_self_eq_mod5 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
  have h := qPochhammerInf_eq_mul_mod5 q hq
  rwa [← sq, ← pow_succ' q 2, ← pow_succ' q 3, ← pow_succ' q 4] at h

omit [CompleteSpace 𝕜] in
private lemma summable_eulerPentagonal_weight {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖QCalculus.eulerPentagonalAlpha q r‖ * ‖(1 : 𝕜)‖ ^ r * ‖q‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  have hpow : ‖q‖ ^ (r ^ 2) ≤ ‖q‖ ^ r := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hα : ‖QCalculus.eulerPentagonalAlpha q r‖ ≤ 2 := by
    cases r with
    | zero => simp
    | succ m =>
      rw [QCalculus.eulerPentagonalAlpha_succ, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_pow]
      have h1 : ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have h2 : ‖1 + q ^ (m + 1)‖ ≤ 2 := (norm_add_le _ _).trans (by
        rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := m + 1)])
      nlinarith [norm_nonneg (1 + q ^ (m + 1))]
  rw [norm_one, one_pow, mul_one]; exact mul_le_mul hα hpow (by positivity) (by norm_num)

omit [CompleteSpace 𝕜] in
private lemma summable_slaterPentagonal_weight {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖QCalculus.slaterPentagonalAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) := by
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 / ‖1 - q‖))
  have hpow : ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) ≤ ‖q‖ ^ r :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hα : ‖QCalculus.slaterPentagonalAlpha q r‖ ≤ 2 / ‖1 - q‖ := by
    rw [QCalculus.slaterPentagonalAlpha_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_pow]
    refine div_le_div_of_nonneg_right ?_ h1q.le
    have h1 : ‖q‖ ^ (r * (3 * r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h2 : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)])
    nlinarith [norm_nonneg (1 - q ^ (2 * r + 1))]
  rw [mul_assoc]; exact mul_le_mul hα hpow (by positivity) (by positivity)

/-- Summability of the series in the first Rogers--Ramanujan identity for $\lVert q \rVert < 1$
over any complete normed field `𝕜`. -/
theorem summable_rogersRamanujan_first {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2) / TauCeti.qPochhammer q q n := by
  refine (QCalculus.summable_weak_bailey_lemma_lhs
    (QCalculus.isBaileyPair_eulerPentagonal
      (fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m))
    hq (by rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (summable_eulerPentagonal_weight hq)).congr fun n ↦ ?_
  rw [QCalculus.eulerPentagonalBeta_def, one_pow, one_mul, div_eq_mul_inv]

/-- Summability of the series in the second Rogers--Ramanujan identity for $\lVert q \rVert < 1$
over any complete normed field `𝕜`. -/
theorem summable_rogersRamanujan_second {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n := by
  have hqq : ‖q * q‖ < 1 := by simpa only [sq] using norm_pow_lt_one_of_pos hq two_pos
  refine (QCalculus.summable_weak_bailey_lemma_lhs
    (QCalculus.isBaileyPair_slaterPentagonal
      (fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m))
    hq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqq)
    (summable_slaterPentagonal_weight hq)).congr fun n ↦ ?_
  rw [QCalculus.slaterPentagonalBeta_def, ← pow_add, add_comm n (n ^ 2), div_eq_mul_inv]

private lemma int_tri_natCast (r : ℕ) :
    ((r : ℤ) * ((r : ℤ) - 1) / 2) = ((r * (r - 1) / 2 : ℕ) : ℤ) := by
  rcases r with _ | k; · simp
  rw [Nat.cast_succ, add_sub_cancel_right, Nat.add_sub_cancel]; norm_cast

private lemma int_tri_neg_natCast (r : ℕ) :
    (-(r : ℤ)) * (-(r : ℤ) - 1) / 2 = ((r * (r + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (-(r : ℤ)) * (-(r : ℤ) - 1) = ((r * (r + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h1]; norm_cast

omit [CompleteSpace 𝕜] in
private lemma jtp_pentagonal_pair_first {q : 𝕜} (hq0 : q ≠ 0) (m : ℕ) :
    (1 : 𝕜) ^ (m + 1) * q ^ ((m + 1) ^ 2) * QCalculus.eulerPentagonalAlpha q (m + 1) =
      ((-1 : 𝕜) ^ ((m + 1 : ℕ) : ℤ) *
        (q ^ 5) ^ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2) *
        (q ^ 2) ^ ((m + 1 : ℕ) : ℤ)) +
      ((-1 : 𝕜) ^ (-((m + 1 : ℕ) : ℤ)) *
        (q ^ 5) ^ ((-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) - 1) / 2) *
        (q ^ 2) ^ (-((m + 1 : ℕ) : ℤ))) := by
  rw [QCalculus.eulerPentagonalAlpha_succ, one_pow, one_mul]; set r : ℕ := m + 1
  have ht1 : 2 ∣ r * (r - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self r)
  have ht2 : 2 ∣ r * (r + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
  have ht3 : 2 ∣ r * (3 * r - 1) := by
    obtain ⟨u, hu⟩ := ht1
    exact ⟨r ^ 2 + u, by rw [show 3 * r - 1 = 2 * r + (r - 1) by omega, mul_add]; linarith⟩
  have hr3 : r * (3 * r - 1) + r = 3 * r ^ 2 := by
    cases r with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
  have hexp1 : 5 * (r * (r - 1) / 2) + 2 * r = r ^ 2 + r * (3 * r - 1) / 2 := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    have hr1 : r * (r - 1) + r = r ^ 2 := by cases r with | zero => simp | succ k => simp; ring
    linarith [Nat.mul_div_cancel' ht1, Nat.mul_div_cancel' ht3]
  have hexp2 : r ^ 2 + r * (3 * r - 1) / 2 + r + 2 * r = 5 * (r * (r + 1) / 2) :=
    Nat.eq_of_mul_eq_mul_left two_pos
      (by linarith [Nat.mul_div_cancel' ht2, Nat.mul_div_cancel' ht3])
  have hsign : (-1 : 𝕜) ^ (-(r : ℤ)) = (-1 : 𝕜) ^ r := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [int_tri_natCast r, int_tri_neg_natCast r, hsign]
  simp only [zpow_neg, zpow_natCast, ← pow_mul]
  have hcancel : q ^ (5 * (r * (r + 1) / 2)) * (q ^ (2 * r))⁻¹ =
      q ^ (r ^ 2 + r * (3 * r - 1) / 2) * q ^ r := by
    rw [← hexp2, pow_add q _ (2 * r), mul_inv_cancel_right₀ (pow_ne_zero _ hq0), pow_add]
  rw [mul_assoc ((-1 : 𝕜) ^ r) (q ^ (5 * (r * (r - 1) / 2))), ← pow_add, hexp1,
    mul_assoc ((-1 : 𝕜) ^ r) (q ^ (5 * (r * (r + 1) / 2))), hcancel, pow_add q (r ^ 2)]; ring

/-- **First Analytic Rogers--Ramanujan Identity**: for $\lVert q \rVert < 1$ in any complete normed
field `𝕜`, $\sum_{n = 0}^\infty q^{n^2} / (q; q)_n = ((q; q^5)_\infty (q^4; q^5)_\infty)^{-1}$. -/
theorem tsum_rogersRamanujan_first {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0; rw [tsum_eq_single 0 (fun n hn ↦ ?_)]; · simp
    rcases n with _ | m; · exact absurd rfl hn
    simp [zero_pow (show (m + 1) ^ 2 ≠ 0 by positivity)]
  · have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hbailey := QCalculus.tsum_weak_bailey_lemma
      (QCalculus.isBaileyPair_eulerPentagonal
        (fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m))
      hq (by rwa [one_mul]) (summable_eulerPentagonal_weight hq)
    rw [tsum_congr (fun n ↦ by
      rw [div_eq_mul_inv, ← QCalculus.eulerPentagonalBeta_def, ← one_mul (q ^ (n ^ 2)),
        ← one_pow n]), hbailey, one_mul]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    let f : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * (q ^ 5) ^ (k * (k - 1) / 2) * (q ^ 2) ^ k
    have hf : Summable f := (QCalculus.summable_norm_jacobi_triple_product hq5 hq2_ne).of_norm
    have hf_succ : Summable fun m : ℕ ↦ f ((m : ℤ) + 1) := hf.comp_injective fun _ _ h ↦ by omega
    have hf_neg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) := hf.comp_injective fun _ _ h ↦ by omega
    have hrhs_sum := QCalculus.summable_weak_bailey_lemma_rhs (summable_eulerPentagonal_weight hq)
    have hfold : (∑' r : ℕ, (1 : 𝕜) ^ r * q ^ (r ^ 2) * QCalculus.eulerPentagonalAlpha q r) =
        ∑' k : ℤ, f k := by
      have hpair : ∀ m : ℕ,
          (1 : 𝕜) ^ (m + 1) * q ^ ((m + 1) ^ 2) * QCalculus.eulerPentagonalAlpha q (m + 1) =
            f ((m : ℤ) + 1) + f (-((m : ℤ) + 1)) := fun m ↦ by
        simpa only [f, Nat.cast_add, Nat.cast_one] using jtp_pentagonal_pair_first hq0 m
      rw [hrhs_sum.tsum_eq_zero_add,
        show (1 : 𝕜) ^ 0 * q ^ (0 ^ 2) * QCalculus.eulerPentagonalAlpha q 0 = f 0 by simp [f],
        tsum_congr hpair, hf_succ.tsum_add hf_neg, tsum_of_add_one_of_neg_add_one hf_succ hf_neg]
      ring
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 hq2_ne
    rw [show q ^ 5 / q ^ 2 = q ^ 3 by
      rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]; exact mul_div_cancel_right₀ _ hq2_ne] at hjtp
    rw [hfold, show (∑' k : ℤ, f k) = _ from hjtp, qPochhammerInf_self_eq_mod5 hq]
    have h1 := qPochhammerInf_pow_five_ne_zero hq one_pos; rw [pow_one] at h1
    field_simp [h1, qPochhammerInf_pow_five_ne_zero hq two_pos,
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 3),
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 4),
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 5)]

omit [CompleteSpace 𝕜] in
private lemma jtp_pentagonal_pair_second {q : 𝕜} (hq0 : q ≠ 0) (r : ℕ) :
    (-1 : 𝕜) ^ r * q ^ (r ^ 2 + r) * q ^ (r * (3 * r + 1) / 2) * (1 - q ^ (2 * r + 1)) =
      ((-1 : 𝕜) ^ (r : ℤ) * (q ^ 5) ^ ((r : ℤ) * ((r : ℤ) - 1) / 2) * (q ^ 4) ^ (r : ℤ)) +
      ((-1 : 𝕜) ^ (-((r : ℤ) + 1)) *
        (q ^ 5) ^ ((-((r : ℤ) + 1)) * ((-((r : ℤ) + 1)) - 1) / 2) *
        (q ^ 4) ^ (-((r : ℤ) + 1))) := by
  have ht1 : 2 ∣ r * (r - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self r)
  have ht2 : 2 ∣ (r + 1) * (r + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
  have ht3 : 2 ∣ r * (3 * r + 1) := by
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    exact ⟨r ^ 2 + u, by rw [show 3 * r + 1 = 2 * r + (r + 1) by omega, mul_add]; linarith⟩
  have hexp1 : 5 * (r * (r - 1) / 2) + 4 * r = r ^ 2 + r + r * (3 * r + 1) / 2 := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    have hr1 : r * (r - 1) + r = r ^ 2 := by cases r with | zero => simp | succ k => simp; ring
    linarith [Nat.mul_div_cancel' ht1, Nat.mul_div_cancel' ht3]
  have hexp2 : r ^ 2 + r + r * (3 * r + 1) / 2 + (2 * r + 1) + 4 * (r + 1) =
      5 * ((r + 1) * (r + 2) / 2) :=
    Nat.eq_of_mul_eq_mul_left two_pos
      (by linarith [Nat.mul_div_cancel' ht2, Nat.mul_div_cancel' ht3])
  have h1z : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hsign : (-1 : 𝕜) ^ (-((r + 1 : ℕ) : ℤ)) = -((-1 : 𝕜) ^ r) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, pow_succ, mul_neg, mul_one]
  rw [int_tri_natCast r, h1z, int_tri_neg_natCast (r + 1), hsign]
  simp only [zpow_neg, zpow_natCast, ← pow_mul]
  have hcancel : q ^ (5 * ((r + 1) * (r + 1 + 1) / 2)) * (q ^ (4 * (r + 1)))⁻¹ =
      q ^ (r ^ 2 + r + r * (3 * r + 1) / 2) * q ^ (2 * r + 1) := by
    rw [show r + 1 + 1 = r + 2 by omega, ← hexp2, pow_add q _ (4 * (r + 1)),
      mul_inv_cancel_right₀ (pow_ne_zero _ hq0), pow_add]
  rw [mul_assoc ((-1 : 𝕜) ^ r) (q ^ (5 * (r * (r - 1) / 2))), ← pow_add, hexp1,
    mul_assoc (-((-1 : 𝕜) ^ r)) (q ^ (5 * ((r + 1) * (r + 1 + 1) / 2))), hcancel,
    pow_add q (r ^ 2 + r)]; ring

/-- **Second Analytic Rogers--Ramanujan Identity**: for $\lVert q \rVert < 1$ in any complete normed
field `𝕜`, $\sum_{n = 0}^\infty q^{n^2 + n} / (q; q)_n
= ((q^2; q^5)_\infty (q^3; q^5)_\infty)^{-1}$. -/
theorem tsum_rogersRamanujan_second {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0; rw [tsum_eq_single 0 (fun n hn ↦ ?_)]; · simp
    rcases n with _ | m; · exact absurd rfl hn
    simp [zero_pow (show (m + 1) ^ 2 + (m + 1) ≠ 0 by positivity)]
  · have hqq : ‖q * q‖ < 1 := by simpa only [sq] using norm_pow_lt_one_of_pos hq two_pos
    have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqq
    have hbailey := QCalculus.tsum_weak_bailey_lemma
      (QCalculus.isBaileyPair_slaterPentagonal
        (fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m))
      hq hqq_ne (summable_slaterPentagonal_weight hq)
    rw [tsum_congr (fun n ↦ by
      rw [div_eq_mul_inv, ← QCalculus.slaterPentagonalBeta_def, add_comm (n ^ 2) n, pow_add]),
      hbailey]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hq4_ne : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    let g : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * (q ^ 5) ^ (k * (k - 1) / 2) * (q ^ 4) ^ k
    have hg : Summable g := (QCalculus.summable_norm_jacobi_triple_product hq5 hq4_ne).of_norm
    have hg_nat : Summable fun r : ℕ ↦ g r := hg.comp_injective Nat.cast_injective
    have hg_neg : Summable fun r : ℕ ↦ g (-((r : ℤ) + 1)) := hg.comp_injective fun _ _ h ↦ by omega
    have hpull : (∑' r : ℕ, q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r) =
        (∑' k : ℤ, g k) / (1 - q) := by
      have hterm : (fun r : ℕ ↦ q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r) =
          fun r : ℕ ↦ (g r + g (-((r : ℤ) + 1))) / (1 - q) := funext fun r ↦ by
        rw [QCalculus.slaterPentagonalAlpha_def, ← mul_div_assoc]; congr 1
        rw [show q ^ r * q ^ (r ^ 2) *
            ((-1 : 𝕜) ^ r * q ^ (r * (3 * r + 1) / 2) * (1 - q ^ (2 * r + 1))) =
          (-1 : 𝕜) ^ r * (q ^ (r ^ 2) * q ^ r) * q ^ (r * (3 * r + 1) / 2) *
            (1 - q ^ (2 * r + 1)) by ring, ← pow_add q (r ^ 2) r]
        exact jtp_pentagonal_pair_second hq0 r
      rw [hterm, tsum_div_const, hg_nat.tsum_add hg_neg,
        ← (hg_nat.hasSum.of_nat_of_neg_add_one hg_neg.hasSum).tsum_eq]
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 hq4_ne
    rw [show q ^ 5 / q ^ 4 = q by
      rw [show (5 : ℕ) = 1 + 4 by decide, pow_add, pow_one]
      exact mul_div_cancel_right₀ _ hq4_ne] at hjtp
    rw [hpull, show (∑' k : ℤ, g k) = _ from hjtp, inv_mul_eq_div, div_div,
      ← TauCeti.qPochhammerInf_eq_mul_shift hq q, qPochhammerInf_self_eq_mod5 hq]
    have h1 := qPochhammerInf_pow_five_ne_zero hq one_pos; rw [pow_one] at h1
    field_simp [h1, qPochhammerInf_pow_five_ne_zero hq two_pos,
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 3),
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 4),
      qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 5)]

/-- Infinite-product quotient expansion of the Rogers--Ramanujan $q$-Pochhammer ratio for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_rogersRamanujan_div_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) =
      ∏' n : ℕ, ((1 - q ^ (5 * n + 4)) * (1 - q ^ (5 * n + 1)) /
        ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2)))) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  let u : ℕ → 𝕜 := fun n ↦ -q ^ (5 * n + 1) * (1 - q) * (1 - q ^ 2) /
    ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2)))
  have h1q_pow : ∀ m : ℕ, 0 < m → 1 - ‖q‖ ≤ ‖1 - q ^ m‖ := fun m hm ↦ by
    have hp : ‖q ^ m‖ ≤ ‖q‖ := by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le hm.ne'
    have htri := norm_sub_norm_le (1 : 𝕜) (q ^ m); rw [norm_one] at htri; linarith
  have hden_lb : ∀ n : ℕ, (1 - ‖q‖) ^ 2 ≤ ‖(1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2))‖ :=
    fun n ↦ by
      rw [norm_mul, sq]
      exact mul_le_mul (h1q_pow _ (by omega)) (h1q_pow _ (by omega)) (by linarith) (norm_nonneg _)
  have hu_sum : Summable fun n : ℕ ↦ ‖u n‖ := by
    let C : ℝ := ‖q‖ * ‖1 - q‖ * ‖1 - q ^ 2‖ / (1 - ‖q‖) ^ 2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (by rwa [← norm_pow] : ‖q‖ ^ 5 < 1)).mul_left C)
    dsimp only [u, C]
    rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, pow_add, pow_one, pow_mul]
    calc (‖q‖ ^ 5) ^ n * ‖q‖ * ‖1 - q‖ * ‖1 - q ^ 2‖ /
            ‖(1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2))‖
        ≤ (‖q‖ ^ 5) ^ n * ‖q‖ * ‖1 - q‖ * ‖1 - q ^ 2‖ / (1 - ‖q‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith)) (hden_lb n)
      _ = (‖q‖ * ‖1 - q‖ * ‖1 - q ^ 2‖ / (1 - ‖q‖) ^ 2) * (‖q‖ ^ 5) ^ n := by ring
  have h1u : ∀ n : ℕ, 1 + u n = ((1 - q ^ (5 * n + 4)) * (1 - q ^ (5 * n + 1))) /
      ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2))) := fun n ↦ by
    have hne : (1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2)) ≠ 0 :=
      norm_pos_iff.mp ((sq_pos_of_pos (by linarith : 0 < 1 - ‖q‖)).trans_le (hden_lb n))
    dsimp only [u]; rw [one_add_div hne]; congr 1
    rw [show 5 * n + 4 = 5 * n + 1 + 3 by omega, show 5 * n + 3 = 5 * n + 1 + 2 by omega,
      show 5 * n + 2 = 5 * n + 1 + 1 by omega,
      pow_add q (5 * n + 1) 3, pow_add q (5 * n + 1) 2, pow_add q (5 * n + 1) 1]; ring
  have hm : Multipliable fun n : ℕ ↦ ((1 - q ^ (5 * n + 4)) * (1 - q ^ (5 * n + 1))) /
      ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2))) :=
    (multipliable_one_add_of_summable hu_sum).congr h1u
  have hpart : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, ((1 - q ^ (5 * n + 4)) * (1 - q ^ (5 * n + 1)) /
        ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2))))) =
      TauCeti.qPochhammer q (q ^ 5) N * TauCeti.qPochhammer (q ^ 4) (q ^ 5) N /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 5) N *
          TauCeti.qPochhammer (q ^ 3) (q ^ 5) N) := fun N ↦ by
    have hp : ∀ r : ℕ, (∏ n ∈ Finset.range N, (1 - q ^ (5 * n + r))) =
        TauCeti.qPochhammer (q ^ r) (q ^ 5) N := fun r ↦ by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_congr rfl fun n _ ↦ by rw [add_comm (5 * n) r, pow_add, pow_mul]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      hp 4, hp 1, hp 3, hp 2, pow_one, mul_comm (TauCeti.qPochhammer (q ^ 4) (q ^ 5) N),
      mul_comm (TauCeti.qPochhammer (q ^ 3) (q ^ 5) N)]
  have hden_ne := mul_ne_zero (qPochhammerInf_pow_five_ne_zero hq two_pos)
    (qPochhammerInf_pow_five_ne_zero hq (by decide : 0 < 3))
  have hlim := ((TauCeti.tendsto_qPochhammer hq5 q).mul
    (TauCeti.tendsto_qPochhammer hq5 (q ^ 4))).div
    ((TauCeti.tendsto_qPochhammer hq5 (q ^ 2)).mul
      (TauCeti.tendsto_qPochhammer hq5 (q ^ 3))) hden_ne
  exact tendsto_nhds_unique (hlim.congr fun N ↦ (hpart N).symm) hm.tendsto_prod_tprod_nat

end AnalyticRogersRamanujan

end QSeries

/-! ### Part 2: Generalized Continued Fraction and Rogers' (1894) Convergence Theorem -/

namespace GenContFract

section Semiring

variable {R : Type*} [Semiring R]

/-- The core Rogers--Ramanujan generalized continued fraction
$0 + 1 / (1 + q / (1 + q^2 / (1 + \cdots)))$, with head `0` and $n$-th partial pair
`if n = 0 then ⟨1, 1⟩ else ⟨q ^ n, 1⟩`. -/
def rogersRamanujanCore (q : R) : GenContFract R :=
  { h := 0, s := Stream'.Seq.ofStream fun n ↦ if n = 0 then ⟨1, 1⟩ else ⟨q ^ n, 1⟩ }

/-- Defining representation of `GenContFract.rogersRamanujanCore`. -/
theorem rogersRamanujanCore_def (q : R) : rogersRamanujanCore q =
    { h := 0, s := Stream'.Seq.ofStream fun n ↦ if n = 0 then ⟨1, 1⟩ else ⟨q ^ n, 1⟩ } := rfl

@[simp, grind =] theorem rogersRamanujanCore_h (q : R) : (rogersRamanujanCore q).h = 0 := rfl

@[simp, grind =] theorem rogersRamanujanCore_s_get? (q : R) (n : ℕ) :
    (rogersRamanujanCore q).s.get? n = some ⟨q ^ n, 1⟩ := by
  cases n with | zero => rw [pow_zero]; rfl | succ _ => rfl

/-- The scaled Rogers--Ramanujan generalized continued fraction
$0 + x / (1 + q / (1 + q^2 / (1 + \cdots)))$, with head `0` and $n$-th partial pair
`if n = 0 then ⟨x, 1⟩ else ⟨q ^ n, 1⟩`. -/
def rogersRamanujan (x q : R) : GenContFract R :=
  { h := 0, s := Stream'.Seq.ofStream fun n ↦ if n = 0 then ⟨x, 1⟩ else ⟨q ^ n, 1⟩ }

/-- Defining representation of `GenContFract.rogersRamanujan`. -/
theorem rogersRamanujan_def (x q : R) : rogersRamanujan x q =
    { h := 0, s := Stream'.Seq.ofStream fun n ↦ if n = 0 then ⟨x, 1⟩ else ⟨q ^ n, 1⟩ } := rfl

@[simp, grind =] theorem rogersRamanujan_h (x q : R) : (rogersRamanujan x q).h = 0 := rfl

@[simp, grind =] theorem rogersRamanujan_s_get?_zero (x q : R) :
    (rogersRamanujan x q).s.get? 0 = some ⟨x, 1⟩ := rfl

@[simp, grind =] theorem rogersRamanujan_s_get?_succ (x q : R) (n : ℕ) :
    (rogersRamanujan x q).s.get? (n + 1) = some ⟨q ^ (n + 1), 1⟩ := rfl

/-- Schur's finite Rogers--Ramanujan numerator polynomial
$N_m(q) = \sum_{k = 0}^m q^{k^2 + k} \binom{m - k}{k}_q$. -/
def rogersRamanujanNum (q : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m + 1), q ^ (k ^ 2 + k) * QAnalogue.qBinom q (m - k) k

/-- Defining finite sum of `GenContFract.rogersRamanujanNum`. -/
theorem rogersRamanujanNum_def (q : R) (m : ℕ) : rogersRamanujanNum q m =
    ∑ k ∈ Finset.range (m + 1), q ^ (k ^ 2 + k) * QAnalogue.qBinom q (m - k) k := rfl

/-- Schur's finite Rogers--Ramanujan denominator polynomial
$D_m(q) = \sum_{k = 0}^m q^{k^2} \binom{m + 1 - k}{k}_q$. -/
def rogersRamanujanDen (q : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m + 1), q ^ (k ^ 2) * QAnalogue.qBinom q (m + 1 - k) k

/-- Defining finite sum of `GenContFract.rogersRamanujanDen`. -/
theorem rogersRamanujanDen_def (q : R) (m : ℕ) : rogersRamanujanDen q m =
    ∑ k ∈ Finset.range (m + 1), q ^ (k ^ 2) * QAnalogue.qBinom q (m + 1 - k) k := rfl

@[simp, grind =] theorem rogersRamanujanNum_zero (q : R) : rogersRamanujanNum q 0 = 1 := by
  simp [rogersRamanujanNum_def]

@[simp, grind =] theorem rogersRamanujanNum_one (q : R) : rogersRamanujanNum q 1 = 1 := by
  simp [rogersRamanujanNum_def, Finset.sum_range_succ]

@[simp, grind =] theorem rogersRamanujanDen_zero (q : R) : rogersRamanujanDen q 0 = 1 := by
  simp [rogersRamanujanDen_def]

@[simp, grind =] theorem rogersRamanujanDen_one (q : R) : rogersRamanujanDen q 1 = 1 + q := by
  simp [rogersRamanujanDen_def, Finset.sum_range_succ]

private def schurSum (c : ℕ) (q : R) (a : ℕ) : R :=
  ∑ k ∈ Finset.range (a + 1), q ^ (k ^ 2 + c * k) * QAnalogue.qBinom q (a - k) k

private lemma schurSum_zero (c : ℕ) (q : R) : schurSum c q 0 = 1 := by simp [schurSum]

private lemma schurSum_add_two (c : ℕ) (q : R) (a : ℕ) :
    schurSum c q (a + 2) = schurSum c q (a + 1) + q ^ (a + 1 + c) * schurSum c q a := by
  rw [schurSum, Finset.sum_range_succ' _ (a + 2)]
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, pow_zero, Nat.sub_zero,
    QAnalogue.qBinom_zero_right, one_mul]
  rw [Finset.sum_range_succ _ (a + 1), show a + 2 - (a + 1 + 1) = 0 by omega,
    QAnalogue.qBinom_eq_zero_of_lt q (Nat.succ_pos (a + 1)), mul_zero, add_zero]
  have hsplit : (∑ j ∈ Finset.range (a + 1),
        q ^ ((j + 1) ^ 2 + c * (j + 1)) * QAnalogue.qBinom q (a + 2 - (j + 1)) (j + 1)) =
      (∑ j ∈ Finset.range (a + 1),
        q ^ ((j + 1) ^ 2 + c * (j + 1)) * QAnalogue.qBinom q (a - j) (j + 1)) +
      q ^ (a + 1 + c) * schurSum c q a := by
    rw [schurSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show a + 2 - (j + 1) = (a - j) + 1 by omega, QAnalogue.qBinom_succ_succ', mul_add]; congr 1
    by_cases h2j : 2 * j ≤ a
    · have hexp : (j + 1) ^ 2 + c * (j + 1) + (a - j - j) = (a + 1 + c) + (j ^ 2 + c * j) := by
        rw [show a - j - j = a - 2 * j by omega]; zify [h2j]; ring
      rw [← mul_assoc, ← pow_add, hexp, pow_add, mul_assoc]
    · simp [QAnalogue.qBinom_eq_zero_of_lt q (show a - j < j by omega)]
  rw [hsplit, add_right_comm]; congr 1; rw [schurSum, Finset.sum_range_succ' _ (a + 1)]
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, pow_zero, Nat.sub_zero,
    QAnalogue.qBinom_zero_right, one_mul]
  exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ by
    rw [show a + 1 - (j + 1) = a - j by omega])

private lemma rogersRamanujanNum_eq_schurSum (q : R) (m : ℕ) :
    rogersRamanujanNum q m = schurSum 1 q m := by simp [rogersRamanujanNum_def, schurSum]

private lemma rogersRamanujanDen_eq_schurSum (q : R) (m : ℕ) :
    rogersRamanujanDen q m = schurSum 0 q (m + 1) := by
  rw [rogersRamanujanDen_def, schurSum, Finset.sum_range_succ _ (m + 1), Nat.sub_self,
    QAnalogue.qBinom_eq_zero_of_lt q (Nat.succ_pos m), mul_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Three-term recurrence $N_{m + 2}(q) = N_{m + 1}(q) + q^{m + 2} N_m(q)$ in any semiring `R`. -/
theorem rogersRamanujanNum_add_two (q : R) (m : ℕ) : rogersRamanujanNum q (m + 2) =
    rogersRamanujanNum q (m + 1) + q ^ (m + 2) * rogersRamanujanNum q m := by
  simp only [rogersRamanujanNum_eq_schurSum, schurSum_add_two]

/-- Three-term recurrence $D_{m + 2}(q) = D_{m + 1}(q) + q^{m + 2} D_m(q)$ in any semiring `R`. -/
theorem rogersRamanujanDen_add_two (q : R) (m : ℕ) : rogersRamanujanDen q (m + 2) =
    rogersRamanujanDen q (m + 1) + q ^ (m + 2) * rogersRamanujanDen q m := by
  simp only [rogersRamanujanDen_eq_schurSum, show m + 2 + 1 = (m + 1) + 2 by omega,
    schurSum_add_two, add_zero]

end Semiring

section ContinuantsField

variable {K : Type*} [Field K]

/-- Numerators of `rogersRamanujan x q` equal `x` times those of `rogersRamanujanCore q`. -/
theorem nums_rogersRamanujan (x q : K) (n : ℕ) :
    (rogersRamanujan x q).nums n = x * (rogersRamanujanCore q).nums n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [first_num_eq (rogersRamanujan_s_get?_zero x q),
        first_num_eq (rogersRamanujanCore_s_get? q 0)]; simp
    · rw [nums_recurrence (rogersRamanujan_s_get?_succ x q m) (ih m (by omega))
          (ih (m + 1) (by omega)),
        nums_recurrence (rogersRamanujanCore_s_get? q (m + 1)) rfl rfl]; ring

/-- Denominators of `rogersRamanujan x q` agree with those of `rogersRamanujanCore q`. -/
theorem dens_rogersRamanujan (x q : K) (n : ℕ) :
    (rogersRamanujan x q).dens n = (rogersRamanujanCore q).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [first_den_eq (rogersRamanujan_s_get?_zero x q),
        first_den_eq (rogersRamanujanCore_s_get? q 0)]
    · rw [dens_recurrence (rogersRamanujan_s_get?_succ x q m) (ih m (by omega))
          (ih (m + 1) (by omega)),
        dens_recurrence (rogersRamanujanCore_s_get? q (m + 1)) rfl rfl]

/-- Convergents of `rogersRamanujan x q` equal `x` times those of `rogersRamanujanCore q`. -/
theorem convs_rogersRamanujan (x q : K) (n : ℕ) :
    (rogersRamanujan x q).convs n = x * (rogersRamanujanCore q).convs n := by
  rw [conv_eq_num_div_den, conv_eq_num_div_den, nums_rogersRamanujan, dens_rogersRamanujan,
    mul_div_assoc]

@[simp, grind =] theorem convs_rogersRamanujan_succ (x q : K) (n : ℕ) :
    (rogersRamanujan x q).convs (n + 1) = x * (rogersRamanujanCore q).convs (n + 1) :=
  convs_rogersRamanujan x q (n + 1)

/-- The $(m + 1)$-st continuant numerator of `rogersRamanujanCore q` equals `N_m(q)`. -/
theorem nums_rogersRamanujanCore_succ (q : K) (m : ℕ) :
    (rogersRamanujanCore q).nums (m + 1) = rogersRamanujanNum q m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [first_num_eq (rogersRamanujanCore_s_get? q 0)]; simp
    · rw [nums_recurrence (rogersRamanujanCore_s_get? q 1) (zeroth_num_eq_h (g := _))
        (first_num_eq (rogersRamanujanCore_s_get? q 0))]; simp
    · rw [nums_recurrence (rogersRamanujanCore_s_get? q (k + 1 + 1)) (ih k (by omega))
          (ih (k + 1) (by omega)), rogersRamanujanNum_add_two, one_mul]

private lemma dens_rogersRamanujanCore_eq_schurSum (q : K) (n : ℕ) :
    (rogersRamanujanCore q).dens n = schurSum 0 q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [schurSum_zero]
    · rw [first_den_eq (rogersRamanujanCore_s_get? q 0), ← rogersRamanujanDen_eq_schurSum q 0,
        rogersRamanujanDen_zero]
    · rw [dens_recurrence (rogersRamanujanCore_s_get? q (m + 1)) (ih m (by omega))
          (ih (m + 1) (by omega)), schurSum_add_two, add_zero, one_mul]

/-- The $(m + 1)$-st continuant denominator of `rogersRamanujanCore q` equals `D_m(q)`. -/
theorem dens_rogersRamanujanCore_succ (q : K) (m : ℕ) :
    (rogersRamanujanCore q).dens (m + 1) = rogersRamanujanDen q m := by
  rw [dens_rogersRamanujanCore_eq_schurSum, rogersRamanujanDen_eq_schurSum]

/-- Quotient representation `(rogersRamanujanCore q).convs (m + 1) = N_m(q) / D_m(q)`. -/
theorem convs_rogersRamanujanCore_succ (q : K) (m : ℕ) :
    (rogersRamanujanCore q).convs (m + 1) = rogersRamanujanNum q m / rogersRamanujanDen q m := by
  rw [conv_eq_num_div_den, nums_rogersRamanujanCore_succ, dens_rogersRamanujanCore_succ]

/-- Explicit check of the first three nonzero convergents `1`, `1 / (1 + q)`, and
`(1 + q^2) / (1 + q + q^2)` of `rogersRamanujanCore q`. -/
theorem convs_rogersRamanujanCore_low (q : K) :
    (rogersRamanujanCore q).convs 1 = 1 ∧ (rogersRamanujanCore q).convs 2 = 1 / (1 + q) ∧
      (rogersRamanujanCore q).convs 3 = (1 + q ^ 2) / (1 + q + q ^ 2) := by
  refine ⟨by rw [convs_rogersRamanujanCore_succ]; simp,
    by rw [convs_rogersRamanujanCore_succ]; simp, ?_⟩
  rw [convs_rogersRamanujanCore_succ, rogersRamanujanNum_add_two q 0,
    rogersRamanujanDen_add_two q 0]
  simp only [Nat.zero_add, rogersRamanujanNum_one, rogersRamanujanNum_zero, mul_one,
    rogersRamanujanDen_one, rogersRamanujanDen_zero]

end ContinuantsField

section RogersConvergence

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma tendsto_sub_atTop (d : ℕ) :
    Filter.Tendsto (fun a : ℕ ↦ a - d) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h d)
    fun b ↦ ⟨b + d, le_of_eq (Nat.add_sub_cancel b d).symm⟩

private lemma tendsto_schurSum (c : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (schurSum c q) Filter.atTop
      (nhds (∑' k : ℕ, q ^ (k ^ 2 + c * k) / TauCeti.qPochhammer q q k)) := by
  let F : ℕ → ℕ → 𝕜 := fun a k ↦
    if 2 * k ≤ a then q ^ (k ^ 2 + c * k) * QAnalogue.qBinom q (a - k) k else 0
  have hsum_eq : ∀ a : ℕ, schurSum c q a = ∑' k : ℕ, F a k := fun a ↦ by
    rw [tsum_eq_sum (s := Finset.range (a + 1))]
    · rw [schurSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h2k : 2 * k ≤ a
      · simp [F, h2k]
      · simp [F, h2k, QAnalogue.qBinom_eq_zero_of_lt q (show a - k < k by omega)]
    · intro k hk; rw [Finset.mem_range, not_lt] at hk
      exact ite_eq_right_iff.mpr fun h2k ↦ absurd h2k (by omega)
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  let B : ℝ := (1 + ‖q‖) * E / ‖TauCeti.qPochhammerInf q q‖
  let M : ℝ := E * (B * B)
  have hdom : Filter.Tendsto (fun a : ℕ ↦ ∑' k : ℕ, F a k) Filter.atTop
      (nhds (∑' k : ℕ, q ^ (k ^ 2 + c * k) / TauCeti.qPochhammer q q k)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M)
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun a k ↦ ?_)
    · have hk_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
      have hlim_num := (TauCeti.tendsto_qPochhammer hq q).comp (tendsto_sub_atTop k)
      have hlim_den := (TauCeti.tendsto_qPochhammer hq q).comp (tendsto_sub_atTop (2 * k))
      have hquot : Filter.Tendsto
          (fun a : ℕ ↦ q ^ (k ^ 2 + c * k) * (TauCeti.qPochhammer q q (a - k) /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (a - 2 * k))))
          Filter.atTop (nhds (q ^ (k ^ 2 + c * k) / TauCeti.qPochhammer q q k)) := by
        have hval : q ^ (k ^ 2 + c * k) * (TauCeti.qPochhammerInf q q /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf q q)) =
            q ^ (k ^ 2 + c * k) / TauCeti.qPochhammer q q k := by field_simp [hk_ne, hqq_ne]
        rw [← hval]
        exact (hlim_num.div (tendsto_const_nhds.mul hlim_den)
          (mul_ne_zero hk_ne hqq_ne)).const_mul (q ^ (k ^ 2 + c * k))
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 * k)] with a ha
      simp only [F, ha, ↓reduceIte,
        QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (show k ≤ a - k by omega),
        show a - k - k = a - 2 * k by omega]
    · dsimp only [F]; split_ifs with h2k
      · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega),
          div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
        have h1 := QCalculus.norm_qPochhammer_le_exp q hq (a - k)
        have h2 := QCalculus.norm_inv_qPochhammer_le hq hqq_ne k
        have h3 := QCalculus.norm_inv_qPochhammer_le hq hqq_ne (a - k - k)
        have hpow : ‖q‖ ^ (k ^ 2 + c * k) ≤ ‖q‖ ^ k :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
        have hB : 0 ≤ B := by dsimp only [B, E]; positivity
        have hM : ‖TauCeti.qPochhammer q q (a - k)‖ *
            (‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer q q (a - k - k))⁻¹‖) ≤ M :=
          mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) hB) (by positivity) (by positivity)
        rw [mul_comm _ (‖TauCeti.qPochhammer q q (a - k)‖ * _)]
        exact mul_le_mul hM hpow (by positivity) (by dsimp only [M, E]; positivity)
      · rw [norm_zero]; dsimp only [M, B, E]; positivity
  exact hdom.congr fun a ↦ (hsum_eq a).symm

/-- Convergence of $N_m(q)$ to $\sum_{k=0}^\infty q^{k^2+k}/(q;q)_k$ for $\lVert q \rVert < 1$. -/
theorem tendsto_rogersRamanujanNum_tsum {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanNum q) Filter.atTop
      (nhds (∑' k : ℕ, q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k)) := by
  simpa only [one_mul] using
    (tendsto_schurSum 1 hq).congr fun m ↦ (rogersRamanujanNum_eq_schurSum q m).symm

/-- Convergence of $D_m(q)$ to $\sum_{k=0}^\infty q^{k^2}/(q;q)_k$ for $\lVert q \rVert < 1$. -/
theorem tendsto_rogersRamanujanDen_tsum {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanDen q) Filter.atTop
      (nhds (∑' k : ℕ, q ^ (k ^ 2) / TauCeti.qPochhammer q q k)) := by
  simpa only [zero_mul, add_zero] using ((tendsto_schurSum 0 hq).comp
    (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ (rogersRamanujanDen_eq_schurSum q m).symm

/-- Convergence of $N_m(q)$ to $((q^2; q^5)_\infty (q^3; q^5)_\infty)^{-1}$ for
$\lVert q \rVert < 1$. -/
theorem tendsto_rogersRamanujanNum {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanNum q) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹)) := by
  simpa only [QSeries.tsum_rogersRamanujan_second hq] using tendsto_rogersRamanujanNum_tsum hq

/-- Convergence of $D_m(q)$ to $((q; q^5)_\infty (q^4; q^5)_\infty)^{-1}$ for
$\lVert q \rVert < 1$. -/
theorem tendsto_rogersRamanujanDen {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanDen q) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf q (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹)) := by
  simpa only [QSeries.tsum_rogersRamanujan_first hq] using tendsto_rogersRamanujanDen_tsum hq

/-- **Rogers' Convergence Theorem (core continued fraction)**: for $\lVert q \rVert < 1$ in any
complete normed field `𝕜`, `(rogersRamanujanCore q).convs` converges to
$(q; q^5)_\infty (q^4; q^5)_\infty / ((q^2; q^5)_\infty (q^3; q^5)_\infty)$. -/
theorem tendsto_convs_rogersRamanujanCore {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanCore q).convs Filter.atTop
      (nhds (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)))) := by
  have h1 := qPochhammerInf_pow_five_ne_zero hq one_pos; rw [pow_one] at h1
  have hden_ne : (TauCeti.qPochhammerInf q (q ^ 5) *
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero h1 (qPochhammerInf_pow_five_ne_zero hq (by decide)))
  have hdiv := (tendsto_rogersRamanujanNum hq).div (tendsto_rogersRamanujanDen hq) hden_ne
  rw [inv_div_inv] at hdiv
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp
    (hdiv.congr fun m ↦ (convs_rogersRamanujanCore_succ q m).symm)

/-- **Rogers' (1894) Convergence Theorem**: for $\lVert q \rVert < 1$ and $x \in \mathbb{k}$ in any
complete normed field `𝕜`, `(rogersRamanujan x q).convs` converges to
$x (q; q^5)_\infty (q^4; q^5)_\infty / ((q^2; q^5)_\infty (q^3; q^5)_\infty)$. -/
theorem tendsto_convs_rogersRamanujan (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujan x q).convs Filter.atTop
      (nhds (x * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))))) :=
  ((tendsto_convs_rogersRamanujanCore hq).const_mul x).congr
    fun n ↦ (convs_rogersRamanujan x q n).symm

end RogersConvergence

end GenContFract

/-! ### Part 3: Canonical Real and Upper-Half-Plane Rogers--Ramanujan Functions -/

namespace Real

open Filter

/-- The odd real fifth root $q \mapsto \mathrm{sgn}(q) |q|^{1/5}$, equal to $q^{1/5}$ for
$q \ge 0$ and $-(-q)^{1/5}$ for $q < 0$. -/
noncomputable def fifthRoot (q : ℝ) : ℝ :=
  if 0 ≤ q then q ^ ((1 : ℝ) / 5) else -((-q) ^ ((1 : ℝ) / 5))

/-- Defining branch formula for `Real.fifthRoot`. -/
theorem fifthRoot_def (q : ℝ) :
    fifthRoot q = if 0 ≤ q then q ^ ((1 : ℝ) / 5) else -((-q) ^ ((1 : ℝ) / 5)) := rfl

@[simp, grind =] theorem fifthRoot_zero : fifthRoot 0 = 0 := by simp [fifthRoot_def]

@[simp, grind =] theorem fifthRoot_one : fifthRoot 1 = 1 := by simp [fifthRoot_def]

/-- For $q \ge 0$, `Real.fifthRoot q` coincides with `q ^ ((1 : ℝ) / 5)`. -/
theorem fifthRoot_of_nonneg {q : ℝ} (hq : 0 ≤ q) : fifthRoot q = q ^ ((1 : ℝ) / 5) := by
  simp [fifthRoot_def, hq]

/-- For $q < 0$, `Real.fifthRoot q` equals `-((-q) ^ ((1 : ℝ) / 5))`. -/
theorem fifthRoot_of_neg {q : ℝ} (hq : q < 0) : fifthRoot q = -((-q) ^ ((1 : ℝ) / 5)) := by
  simp [fifthRoot_def, not_le.mpr hq]

@[simp, grind =] theorem fifthRoot_neg (q : ℝ) : fifthRoot (-q) = -fifthRoot q := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [fifthRoot_of_nonneg (by linarith : 0 ≤ -q), fifthRoot_of_neg hq, neg_neg]
  · simp
  · rw [fifthRoot_of_neg (by linarith : -q < 0), fifthRoot_of_nonneg hq.le, neg_neg]

@[simp, grind =] theorem fifthRoot_pow_five (q : ℝ) : fifthRoot q ^ 5 = q := by
  rcases le_or_gt 0 q with hq | hq
  · rw [fifthRoot_of_nonneg hq, ← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  · rw [fifthRoot_of_neg hq,
      show (-((-q) ^ ((1 : ℝ) / 5))) ^ 5 = -(((-q) ^ ((1 : ℝ) / 5)) ^ 5) by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -q)]; norm_num

@[simp, grind =] theorem fifthRoot_pow_five_self (q : ℝ) : fifthRoot (q ^ 5) = q := by
  rcases le_or_gt 0 q with hq | hq
  · rw [fifthRoot_of_nonneg (pow_nonneg hq 5), ← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  · rw [show q ^ 5 = -((-q) ^ 5) by ring, fifthRoot_neg,
      fifthRoot_of_nonneg (pow_nonneg (by linarith : 0 ≤ -q) 5),
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -q)]; norm_num

/-- Strict positivity of `Real.fifthRoot q` for $q > 0$. -/
theorem fifthRoot_pos {q : ℝ} (hq : 0 < q) : 0 < fifthRoot q := by
  rw [fifthRoot_of_nonneg hq.le]; positivity

/-- Nonvanishing of `Real.fifthRoot q` whenever $q \ne 0$. -/
theorem fifthRoot_ne_zero {q : ℝ} (hq : q ≠ 0) : fifthRoot q ≠ 0 := fun h ↦
  hq (by rw [← fifthRoot_pow_five q, h, zero_pow (by decide)])

/-- Absolute value identity $|q^{1/5}| = |q|^{1/5}$ for `Real.fifthRoot`. -/
theorem abs_fifthRoot (q : ℝ) : |fifthRoot q| = |q| ^ ((1 : ℝ) / 5) := by
  rcases le_or_gt 0 q with hq | hq
  · rw [fifthRoot_of_nonneg hq, abs_of_nonneg hq, abs_of_nonneg (by positivity)]
  · rw [fifthRoot_of_neg hq, abs_neg, abs_of_neg hq,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-- Contraction bound $|q^{1/5}| < 1$ on $|q| < 1$ for `Real.fifthRoot`. -/
theorem abs_fifthRoot_lt_one {q : ℝ} (hq : |q| < 1) : |fifthRoot q| < 1 := by
  rw [abs_fifthRoot]; exact Real.rpow_lt_one (abs_nonneg q) hq (by norm_num)

/-- The real Rogers--Ramanujan continued fraction $R(q)$ on $\mathbb{R}$, defined as the limit of
the convergents of `GenContFract.rogersRamanujan (Real.fifthRoot q) q`. -/
noncomputable def rogersRamanujanCF (q : ℝ) : ℝ :=
  limUnder Filter.atTop (GenContFract.rogersRamanujan (fifthRoot q) q).convs

/-- Defining continued-fraction limit of `Real.rogersRamanujanCF`. -/
theorem rogersRamanujanCF_def (q : ℝ) : rogersRamanujanCF q =
    limUnder Filter.atTop (GenContFract.rogersRamanujan (fifthRoot q) q).convs := rfl

/-- Evaluation of `Real.rogersRamanujanCF q` in terms of `TauCeti.qPochhammerInf` for $|q| < 1$. -/
theorem rogersRamanujanCF_eq_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    rogersRamanujanCF q =
      fifthRoot q * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  exact (GenContFract.tendsto_convs_rogersRamanujan (fifthRoot q) hqn).limUnder_eq

/-- Convergence of `(rogersRamanujan (fifthRoot q) q).convs` to `rogersRamanujanCF q` for
$|q| < 1$. -/
theorem tendsto_convs_rogersRamanujan {q : ℝ} (hq : |q| < 1) :
    Filter.Tendsto (GenContFract.rogersRamanujan (fifthRoot q) q).convs Filter.atTop
      (nhds (rogersRamanujanCF q)) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [rogersRamanujanCF_eq_qPochhammerInf hq]
  exact GenContFract.tendsto_convs_rogersRamanujan (fifthRoot q) hqn

/-- Convergence of `(rogersRamanujan (q ^ ((1 : ℝ) / 5)) q).convs` to `rogersRamanujanCF q` for
$0 \le q < 1$. -/
theorem tendsto_convs_rogersRamanujan_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (GenContFract.rogersRamanujan (q ^ ((1 : ℝ) / 5)) q).convs Filter.atTop
      (nhds (rogersRamanujanCF q)) := by
  rw [← fifthRoot_of_nonneg hq0]; exact tendsto_convs_rogersRamanujan (by rwa [abs_of_nonneg hq0])

/-- Infinite-product representation of `Real.rogersRamanujanCF q` for $|q| < 1$. -/
theorem rogersRamanujanCF_eq_tprod {q : ℝ} (hq : |q| < 1) :
    rogersRamanujanCF q =
      fifthRoot q * ∏' n : ℕ, ((1 - q ^ (5 * n + 4)) * (1 - q ^ (5 * n + 1)) /
        ((1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 2)))) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [rogersRamanujanCF_eq_qPochhammerInf hq,
    QSeries.qPochhammerInf_rogersRamanujan_div_eq_tprod hqn]

@[simp, grind =] theorem rogersRamanujanCF_zero : rogersRamanujanCF 0 = 0 := by
  rw [rogersRamanujanCF_eq_qPochhammerInf (by norm_num), fifthRoot_zero, zero_mul]

/-- Nonvanishing of `Real.rogersRamanujanCF q` for $q \ne 0$ with $|q| < 1$. -/
theorem rogersRamanujanCF_ne_zero {q : ℝ} (hq0 : q ≠ 0) (hq : |q| < 1) :
    rogersRamanujanCF q ≠ 0 := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [rogersRamanujanCF_eq_qPochhammerInf hq]
  exact mul_ne_zero (fifthRoot_ne_zero hq0) (rogersRamanujan_quotient_ne_zero hqn)

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha1 : |a| < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hle : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hqn a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1.le m).le)
  exact lt_of_le_of_ne hle
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn (by rwa [Real.norm_eq_abs])).symm

/-- Strict positivity $0 < R(q)$ of `Real.rogersRamanujanCF q` for $0 < q < 1$. -/
theorem rogersRamanujanCF_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < rogersRamanujanCF q := by
  have habs : |q| < 1 := by rwa [abs_of_pos hq0]
  have hp : ∀ {r : ℕ}, 0 < r → 0 < TauCeti.qPochhammerInf (q ^ r) (q ^ 5) := fun {r} hr ↦
    qPochhammerInf_real_pos (pow_lt_one₀ hq0.le hq1 hr.ne') (pow_nonneg hq0.le 5)
      (pow_lt_one₀ hq0.le hq1 (by decide))
      (by rw [abs_of_nonneg (pow_nonneg hq0.le r)]; exact pow_lt_one₀ hq0.le hq1 hr.ne')
  have h1 := hp one_pos; rw [pow_one] at h1; rw [rogersRamanujanCF_eq_qPochhammerInf habs]
  exact mul_pos (fifthRoot_pos hq0)
    (div_pos (mul_pos h1 (hp (by decide))) (mul_pos (hp two_pos) (hp (by decide))))

/-- Positive benchmark witness: $0 < R(1 / 2)$ on $\mathbb{R}$. -/
theorem rogersRamanujanCF_one_half_pos : 0 < rogersRamanujanCF (1 / 2) :=
  rogersRamanujanCF_pos (by norm_num) (by norm_num)

/-- Negative benchmark witness: $R(-1 / 2) < 0$ on $\mathbb{R}$. -/
theorem rogersRamanujanCF_neg_one_half_neg : rogersRamanujanCF (-1 / 2) < 0 := by
  rw [rogersRamanujanCF_eq_qPochhammerInf (by norm_num)]
  have hf : fifthRoot (-1 / 2) < 0 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, fifthRoot_neg]
    exact neg_neg_of_pos (fifthRoot_pos (by norm_num))
  have hpos_factor : ∀ a : ℝ, |a| < 1 → 0 < TauCeti.qPochhammerInf a ((-1 / 2 : ℝ) ^ 5) := by
    intro a ha
    have hqn : ‖(-1 / 2 : ℝ) ^ 5‖ < 1 := by norm_num
    have h1f : ∀ m : ℕ, 0 < 1 - a * ((-1 / 2 : ℝ) ^ 5) ^ m := fun m ↦ sub_pos.mpr
      ((le_abs_self _).trans_lt (by
        rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_right (abs_nonneg a)
          (pow_le_one₀ (abs_nonneg _) (by norm_num))).trans_lt ha))
    have hle : 0 ≤ TauCeti.qPochhammerInf a ((-1 / 2 : ℝ) ^ 5) :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hqn a) (Filter.Eventually.of_forall fun m ↦ by
        rw [TauCeti.qPochhammer_def]; exact Finset.prod_nonneg fun k _ ↦ (h1f k).le)
    exact lt_of_le_of_ne hle
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn (by rwa [Real.norm_eq_abs])).symm
  exact mul_neg_of_neg_of_pos hf
    (div_pos (mul_pos (hpos_factor _ (by norm_num)) (hpos_factor _ (by norm_num)))
      (mul_pos (hpos_factor _ (by norm_num)) (hpos_factor _ (by norm_num))))

end Real

namespace ModularForm

open Filter
open UpperHalfPlane hiding I
open scoped Manifold

/-- The modular Rogers--Ramanujan continued fraction $r(\tau)$ on `UpperHalfPlane`, defined as the
limit of the convergents of `GenContFract.rogersRamanujan (e^{2\pi i \tau / 5}) (e^{2\pi i \tau})`.
-/
noncomputable def rogersRamanujan (τ : UpperHalfPlane) : ℂ :=
  limUnder Filter.atTop
    (GenContFract.rogersRamanujan (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5))
      (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))).convs

/-- Defining continued-fraction limit of `ModularForm.rogersRamanujan`. -/
theorem rogersRamanujan_def (τ : UpperHalfPlane) :
    rogersRamanujan τ = limUnder Filter.atTop
      (GenContFract.rogersRamanujan (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5))
        (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))).convs := rfl

/-- Evaluation of `ModularForm.rogersRamanujan τ` via `TauCeti.qPochhammerInf` at
$q = e^{2\pi i \tau}$. -/
theorem rogersRamanujan_eq_qPochhammerInf (τ : UpperHalfPlane) :
    rogersRamanujan τ =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5) *
        (TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 5) *
          TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 4)
            (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 5) /
          (TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 2)
              (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 5) *
            TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 3)
              (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ 5))) :=
  (GenContFract.tendsto_convs_rogersRamanujan (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5))
    (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)).limUnder_eq

/-- Convergence of the convergents defining `ModularForm.rogersRamanujan τ` on `UpperHalfPlane`. -/
theorem tendsto_convs_rogersRamanujan (τ : UpperHalfPlane) :
    Filter.Tendsto
      (GenContFract.rogersRamanujan (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5))
        (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))).convs
      Filter.atTop (nhds (rogersRamanujan τ)) := by
  rw [rogersRamanujan_eq_qPochhammerInf τ]
  exact GenContFract.tendsto_convs_rogersRamanujan _ (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)

/-- `ModularForm.rogersRamanujan` vanishes nowhere on `UpperHalfPlane`. -/
theorem rogersRamanujan_ne_zero (τ : UpperHalfPlane) : rogersRamanujan τ ≠ 0 := by
  rw [rogersRamanujan_eq_qPochhammerInf τ]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (rogersRamanujan_quotient_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ))

private lemma two_div_five_vec_not_int (s : Fin 2 → ℤ) :
    ![(2 / 5 : ℝ), 0] ≠ fun i ↦ (s i : ℝ) := fun h ↦ by
  have h0 : (2 / 5 : ℝ) = (s 0 : ℝ) := by simpa using congr_fun h 0
  have h5 : (2 : ℤ) = 5 * s 0 := by exact_mod_cast (by linarith : (2 : ℝ) = 5 * (s 0 : ℝ))
  omega

/-- Quotient representation of `ModularForm.rogersRamanujan τ` in terms of level-$5$ Siegel
functions: $r(\tau) = g_{(1/5, 0)}(5\tau) / g_{(2/5, 0)}(5\tau)$. -/
theorem rogersRamanujan_eq_siegelFunction_div (τ : UpperHalfPlane) :
    rogersRamanujan τ =
      TauCeti.ModularForm.siegelFunction ![1 / 5, 0] (5 * (τ : ℂ)) /
        TauCeti.ModularForm.siegelFunction ![2 / 5, 0] (5 * (τ : ℂ)) := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hexp5 : Complex.exp (2 * Real.pi * Complex.I * (5 * (τ : ℂ))) = q ^ 5 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw1 : Complex.exp (2 * Real.pi * Complex.I * (((1 / 5 : ℝ) : ℂ) * (5 * (τ : ℂ)) + 0)) =
      q := by dsimp only [q]; congr 1; push_cast; ring
  have hw2 : Complex.exp (2 * Real.pi * Complex.I * (((2 / 5 : ℝ) : ℂ) * (5 * (τ : ℂ)) + 0)) =
      q ^ 2 := by dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have htheta1 : TauCeti.qTheta (q ^ 5) q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq5 q, show q ^ 5 * q⁻¹ = q ^ 4 by
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, mul_inv_cancel_right₀ hq0]]
  have htheta2 : TauCeti.qTheta (q ^ 5) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq5 (q ^ 2), show q ^ 5 * (q ^ 2)⁻¹ = q ^ 3 by
      rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, mul_inv_cancel_right₀ (pow_ne_zero 2 hq0)]]
  have hphase : Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (1 / 5) * (5 * (τ : ℂ))) /
      Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (2 / 5) * (5 * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 5) := by
    rw [← Complex.exp_sub]; congr 1; simp only [bernoulliFun_two]; push_cast; ring
  have hth2_ne : TauCeti.qTheta (q ^ 5) (q ^ 2) ≠ 0 := by
    rw [htheta2]; exact mul_ne_zero (qPochhammerInf_pow_five_ne_zero hq two_pos)
      (qPochhammerInf_pow_five_ne_zero hq (by decide))
  have he2_ne : Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (2 / 5) * (5 * (τ : ℂ))) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [rogersRamanujan_eq_qPochhammerInf τ, TauCeti.ModularForm.siegelFunction_eq_qTheta,
    TauCeti.ModularForm.siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [hexp5, hw1, hw2, ← htheta1, ← htheta2, ← hphase]; field_simp [hth2_ne, he2_ne]

/-- `ModularForm.rogersRamanujan` is holomorphic on `UpperHalfPlane` as a complex manifold map. -/
theorem mdifferentiable_rogersRamanujan : MDiff rogersRamanujan := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hmaps : Set.MapsTo (fun z : ℂ ↦ 5 * z) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz; simp only [upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
    have him : (5 * z).im = 5 * z.im := by simp
    linarith
  have hd1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ TauCeti.ModularForm.siegelFunction ![1 / 5, 0] (5 * z)) upperHalfPlaneSet :=
    (TauCeti.ModularForm.differentiableOn_siegelFunction ![1 / 5, 0]).comp (by fun_prop) hmaps
  have hd2 : DifferentiableOn ℂ
      (fun z : ℂ ↦ TauCeti.ModularForm.siegelFunction ![2 / 5, 0] (5 * z)) upperHalfPlaneSet :=
    (TauCeti.ModularForm.differentiableOn_siegelFunction ![2 / 5, 0]).comp (by fun_prop) hmaps
  refine (hd1.div hd2 fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · exact TauCeti.ModularForm.siegelFunction_ne_zero two_div_five_vec_not_int (hmaps hz)
  · simp only [Function.comp_apply, Pi.div_apply, rogersRamanujan_eq_siegelFunction_div,
      ofComplex_apply_of_im_pos hz]

private lemma ofReal_qPochhammerInf {q : ℝ} (hq : |q| < 1) (a : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  exact tendsto_nhds_unique
    ((Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqr a))
    ((TauCeti.tendsto_qPochhammer hqc (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm)

/-- Compatibility of `ModularForm.rogersRamanujan` along the positive imaginary axis $\tau = i y$
($y > 0$) with `Real.rogersRamanujanCF (Real.exp (-2 * Real.pi * y))`. -/
theorem rogersRamanujan_imagAxis {y : ℝ} (hy : 0 < y) :
    rogersRamanujan ⟨Complex.I * y, by simp [hy]⟩ =
      (Real.rogersRamanujanCF (Real.exp (-2 * Real.pi * y)) : ℂ) := by
  set q : ℝ := Real.exp (-2 * Real.pi * y)
  have hq0 : 0 < q := Real.exp_pos _
  have habs : |q| < 1 := by
    rw [abs_of_pos hq0]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have habs5 : |q ^ 5| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) habs (by decide)
  have hexp_q : Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ))) = (q : ℂ) := by
    dsimp only [q]; rw [Complex.ofReal_exp]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) =
      2 * Real.pi * (Complex.I * Complex.I) * y by ring, Complex.I_mul_I]; push_cast; ring
  have hexp_5 : Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)) / 5) =
      (Real.fifthRoot q : ℂ) := by
    rw [Real.fifthRoot_of_nonneg hq0.le]; dsimp only [q]; rw [← Real.exp_mul, Complex.ofReal_exp]
    congr 1; rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) / 5 =
      2 * Real.pi * (Complex.I * Complex.I) * y / 5 by ring, Complex.I_mul_I]; push_cast; ring
  rw [rogersRamanujan_eq_qPochhammerInf, Real.rogersRamanujanCF_eq_qPochhammerInf habs,
    hexp_q, hexp_5]; push_cast; simp only [ofReal_qPochhammerInf habs5, Complex.ofReal_pow]

end ModularForm
