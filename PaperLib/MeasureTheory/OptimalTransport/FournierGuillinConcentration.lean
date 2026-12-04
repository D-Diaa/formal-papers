module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Concentration Tools for Fournier–Guillin Dyadic Multiscale Transport

This module supplies the finite-sample concentration estimates and dyadic annulus truncation bounds
needed for the non-asymptotic Fournier–Guillin empirical $1$-Wasserstein tail theorem under
stretched-exponential moment control:

1. **Elementary Bennett and log-polynomial bounds**: `PaperLib.MeasureTheory.fgOneRate`,
   `PaperLib.MeasureTheory.fgNatAddOneLePow`, `PaperLib.MeasureTheory.fgNatAddOneLeDivTwoMulRpow`,
   `PaperLib.MeasureTheory.fgOneLeLogTwoAddInv`, `PaperLib.MeasureTheory.fgMulLogPowLeConst`.
2. **Product-measure Chernoff and Bennett concentration**:
   `PaperLib.MeasureTheory.fgPiMeanTailLeExp`, `PaperLib.MeasureTheory.fgSingleSetUpperTailLe`,
   `PaperLib.MeasureTheory.fgDisjointL1TailLe`.
3. **Annulus tail decay, outer Haar truncation, and cutoff scale selection**:
   `PaperLib.MeasureTheory.fgAnnulusBound`, `PaperLib.MeasureTheory.fgMeasureRealAnnulusLe`,
   `PaperLib.MeasureTheory.fgAnnulusBoundPolyLe`, `PaperLib.MeasureTheory.fgCellRealL1Le`,
   `PaperLib.MeasureTheory.fgOuterHaarTailLe`, `PaperLib.MeasureTheory.fgOuterTailProbLe`,
   `PaperLib.MeasureTheory.fgExistsCutoffScale`,
   `PaperLib.MeasureTheory.fgInnerBudgetAlphaSumLtOne`.
-/

public section

noncomputable section

open MeasureTheory Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.MeasureTheory

/-- Raw small-deviation rate function matching `MeasureTheory.fournierGuillinOneRate`. -/
@[expose] def fgOneRate (d : ℕ) (x : ℝ) : ℝ :=
  if d ≤ 1 then x ^ 2 else if d = 2 then (x / Real.log (2 + 1 / x)) ^ 2 else x ^ d

/-- Definitional equation for `PaperLib.MeasureTheory.fgOneRate`. -/
theorem fgOneRate_def (d : ℕ) (x : ℝ) :
    fgOneRate d x =
      if d ≤ 1 then x ^ 2 else if d = 2 then (x / Real.log (2 + 1 / x)) ^ 2 else x ^ d :=
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.fgOneRate` for `d ≤ 1`. -/
theorem fgOneRate_of_le_one {d : ℕ} (hd : d ≤ 1) (x : ℝ) :
    fgOneRate d x = x ^ 2 := by
  rw [fgOneRate_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd hd h

/-- Evaluation of `PaperLib.MeasureTheory.fgOneRate` at `d = 2`. -/
theorem fgOneRate_two (x : ℝ) :
    fgOneRate 2 x = (x / Real.log (2 + 1 / x)) ^ 2 := by
  rw [fgOneRate_def, ite_eq_right_iff.2 fun h ↦ absurd h (by decide)]
  exact ite_eq_left_iff.2 fun h ↦ absurd rfl h

/-- Evaluation of `PaperLib.MeasureTheory.fgOneRate` for `3 ≤ d`. -/
theorem fgOneRate_of_three_le {d : ℕ} (hd : 3 ≤ d) (x : ℝ) :
    fgOneRate d x = x ^ d := by
  have h1 : ¬ d ≤ 1 := by omega
  have h2 : d ≠ 2 := by omega
  rw [fgOneRate_def, ite_eq_right_iff.2 fun h ↦ absurd h h1]
  exact ite_eq_right_iff.2 fun h ↦ absurd h h2

/-! ### 1. Elementary Bennett, exponential, and log-polynomial bounds -/

section ElementaryBounds

private lemma exp_le_bennett_of_mem {lam z : ℝ} (hlam : 0 ≤ lam)
    (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    Real.exp (lam * z) ≤ 1 + lam * z + (Real.exp lam - 1 - lam) * z ^ 2 := by
  rcases hz with rfl | rfl | rfl
  · simp
  · ring_nf; linarith
  · have hmono : MonotoneOn (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun x _ ↦ (by fun_prop : DifferentiableAt ℝ
          (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t) x).differentiableWithinAt)
        fun x _ ↦ ?_
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t)
          (Real.exp x + Real.exp (-x) - 2) x := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
          ((hasDerivAt_id' x).fun_neg).exp.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 x :=
          ((hasDerivAt_const x (2 : ℝ)).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)
        exact (((hasDerivAt_id' x).exp.fun_sub hd1).fun_sub hd2).congr_deriv (by ring)
      rw [hderiv.deriv]
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      have he3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [hsq, he1, he2, he3]
    have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hlam hlam
    simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
    simp only [mul_neg, mul_one, neg_sq]
    linarith [h0]

private lemma exp_sub_one_sub_le_sq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Real.exp lam - 1 - lam ≤ lam ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t + t ^ 2) * Real.exp (-t)
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun x _ ↦ (by fun_prop : DifferentiableAt ℝ g x).differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      rw [interior_Icc] at hx; exact Ioo_subset_Icc_self hx
    have hderiv : HasDerivAt g (x * (1 - x) * Real.exp (-x)) x := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2) (1 + 2 * x) x := by
        simpa using (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add
          (hasDerivAt_pow 2 x))
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
        ((hasDerivAt_id' x).fun_neg).exp.congr_deriv (by ring)
      exact (hd1.fun_mul hd2).congr_deriv (by ring)
    rw [hderiv.deriv]
    exact mul_nonneg (mul_nonneg hx'.1 (sub_nonneg.2 hx'.2)) (Real.exp_pos _).le
  have h0 : 1 ≤ g lam := by
    have := hmono (by simp) ⟨hlam0, hlam1⟩ hlam0
    simpa [g] using this
  have hmul : Real.exp lam ≤ (1 + lam + lam ^ 2) * (Real.exp (-lam) * Real.exp lam) := by
    calc Real.exp lam = 1 * Real.exp lam := (one_mul _).symm
      _ ≤ g lam * Real.exp lam := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = (1 + lam + lam ^ 2) * (Real.exp (-lam) * Real.exp lam) := by dsimp [g]; ring
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  linarith

private lemma exp_one_sub_two_le_one : Real.exp 1 - 2 ≤ 1 := by
  linarith [Real.exp_one_lt_d9]

/-- Uniform domination of `x ^ M * exp (-c * x ^ a)` for `x ≥ 1`. -/
theorem fgRpowMulExpNegLe {M c a : ℝ} (_hM : 0 ≤ M) (hc : 0 < c) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → x ^ M * Real.exp (-c * x ^ a) ≤ C := by
  let K : ℕ := Nat.ceil (M / a)
  have hKa : M ≤ (K : ℝ) * a := (div_le_iff₀ ha).1 (Nat.le_ceil (M / a))
  refine ⟨max 1 ((K.factorial : ℝ) / c ^ K), by positivity, fun x hx ↦ ?_⟩
  have hxa_nn : 0 ≤ x ^ a := Real.rpow_nonneg (zero_le_one.trans hx) a
  have hcxa_nn : 0 ≤ c * x ^ a := mul_nonneg hc.le hxa_nn
  have hxm : x ^ M ≤ (x ^ a) ^ K := by
    calc x ^ M ≤ x ^ ((K : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hx hKa
      _ = (x ^ a) ^ (K : ℝ) := by rw [← Real.rpow_mul (zero_le_one.trans hx), mul_comm]
      _ = (x ^ a) ^ K := Real.rpow_natCast (x ^ a) K
  have hexp : (c * x ^ a) ^ K / (K.factorial : ℝ) ≤ Real.exp (c * x ^ a) :=
    (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self K))).trans (Real.sum_le_exp_of_nonneg hcxa_nn (K + 1))
  have hxK : (x ^ a) ^ K ≤ ((K.factorial : ℝ) / c ^ K) * Real.exp (c * x ^ a) := by
    have hKf : (0 : ℝ) < (K.factorial : ℝ) := by positivity
    have hcK : (0 : ℝ) < c ^ K := by positivity
    calc (x ^ a) ^ K = (c * x ^ a) ^ K / c ^ K := by rw [mul_pow, mul_div_cancel_left₀ _ hcK.ne']
      _ = ((c * x ^ a) ^ K / (K.factorial : ℝ)) * ((K.factorial : ℝ) / c ^ K) := by
          field_simp [hKf.ne', hcK.ne']
      _ ≤ Real.exp (c * x ^ a) * ((K.factorial : ℝ) / c ^ K) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = ((K.factorial : ℝ) / c ^ K) * Real.exp (c * x ^ a) := mul_comm _ _
  have hmul : x ^ M * Real.exp (-c * x ^ a) ≤ (K.factorial : ℝ) / c ^ K := by
    calc x ^ M * Real.exp (-c * x ^ a)
        ≤ (x ^ a) ^ K * Real.exp (-c * x ^ a) := mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
      _ ≤ (((K.factorial : ℝ) / c ^ K) * Real.exp (c * x ^ a)) * Real.exp (-c * x ^ a) :=
          mul_le_mul_of_nonneg_right hxK (Real.exp_pos _).le
      _ = ((K.factorial : ℝ) / c ^ K) * (Real.exp (c * x ^ a) * Real.exp (-c * x ^ a)) := by
          ring
      _ = (K.factorial : ℝ) / c ^ K := by rw [← Real.exp_add]; simp
  exact hmul.trans (le_max_right _ _)

/-- For any base `b ≥ 2` and `k : ℕ`, `(k : ℝ) + 1 ≤ b ^ k`. -/
theorem fgNatAddOneLePow {b : ℝ} (hb : 2 ≤ b) (k : ℕ) : (k : ℝ) + 1 ≤ b ^ k := by
  have h2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [pow_succ']; push_cast; linarith
  exact h2.trans (pow_le_pow_left₀ zero_le_two hb k)

/-- For all `ℓ : ℕ`, `((ℓ : ℝ) + 1) / 2 ≤ (3 / 2 : ℝ) ^ ℓ`. -/
theorem fgNatAddOneLeDivTwoMulRpow (ℓ : ℕ) :
    ((ℓ : ℝ) + 1) / 2 ≤ ((3 / 2 : ℝ)) ^ ℓ := by
  induction ℓ with
  | zero => norm_num
  | succ ℓ ih =>
      rcases ℓ with _ | ℓ
      · norm_num
      · have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        rw [pow_succ']
        have hstep : (((ℓ + 1 + 1 : ℕ) : ℝ) + 1) / 2 ≤
            (3 / 2 : ℝ) * ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) := by
          push_cast; linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Lower bound `1 ≤ Real.log (2 + 1 / x)` for `0 < x ≤ 1`. -/
theorem fgOneLeLogTwoAddInv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ Real.log (2 + 1 / x) := by
  have h3 : (3 : ℝ) ≤ 2 + 1 / x := by
    have : 1 ≤ 1 / x := (one_le_div hx0).2 hx1
    linarith
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he.le
    _ ≤ Real.log (2 + 1 / x) := Real.log_le_log (by norm_num) h3

/-- Uniform bound `x * (Real.log (2 + 1 / x)) ^ m ≤ 3 * m!` for `0 < x ≤ 1`. -/
theorem fgMulLogPowLeConst (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (Real.log (2 + 1 / x)) ^ m ≤ 3 * (m.factorial : ℝ) := by
  set y : ℝ := Real.log (2 + 1 / x)
  have hy1 : 1 ≤ y := fgOneLeLogTwoAddInv hx0 hx1
  have hy_nn : 0 ≤ y := zero_le_one.trans hy1
  have hexp : 2 + 1 / x = Real.exp y := (Real.exp_log (by positivity)).symm
  have hx_le : x ≤ 3 * Real.exp (-y) := by
    have h3 : (3 : ℝ) ≤ Real.exp y := by
      have : (3 : ℝ) ≤ 2 + 1 / x := by
        have := (one_le_div hx0).2 hx1
        linarith
      rwa [← hexp]
    have hinv : 1 / x = Real.exp y - 2 := by linarith [hexp]
    have hlow : Real.exp y / 3 ≤ 1 / x := by rw [hinv]; linarith [h3]
    have hx_inv := one_div_le_one_div_of_le (div_pos (Real.exp_pos y) (by norm_num)) hlow
    have heq : 1 / (Real.exp y / 3) = 3 * Real.exp (-y) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos y).ne']
    rw [one_div_one_div] at hx_inv
    linarith [hx_inv, heq]
  have hym : y ^ m * Real.exp (-y) ≤ (m.factorial : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hy_nn (m + 1)
    have hpow := (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self m))).trans hsum
    have hpow' : y ^ m ≤ (m.factorial : ℝ) * Real.exp y := by
      rw [div_le_iff₀ (by positivity), mul_comm] at hpow
      exact hpow
    calc y ^ m * Real.exp (-y)
        ≤ ((m.factorial : ℝ) * Real.exp y) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
      _ = (m.factorial : ℝ) * (Real.exp y * Real.exp (-y)) := by ring
      _ = (m.factorial : ℝ) := by rw [← Real.exp_add]; simp
  calc x * y ^ m ≤ (3 * Real.exp (-y)) * y ^ m :=
        mul_le_mul_of_nonneg_right hx_le (by positivity)
    _ = 3 * (y ^ m * Real.exp (-y)) := by ring
    _ ≤ 3 * (m.factorial : ℝ) := by linarith

/-- Strict positivity of `MeasureTheory.fgOneRate d x` for `x > 0`. -/
theorem fgOneRate_pos {d : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < fgOneRate d x := by
  dsimp [fgOneRate]
  split_ifs with h1 h2
  · positivity
  · have hlog : 0 < Real.log (2 + 1 / x) :=
      Real.log_pos (by linarith [show 0 < 1 / x by positivity])
    positivity
  · positivity

/-- Upper bound `fgOneRate d x ≤ x` when `1 ≤ d` and `0 < x ≤ 1`. -/
theorem fgOneRate_le_self {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    fgOneRate d x ≤ x := by
  dsimp [fgOneRate]
  split_ifs with h1 h2
  · nlinarith
  · have hlog : 1 ≤ Real.log (2 + 1 / x) := fgOneLeLogTwoAddInv hx0 hx1
    have hdiv : x / Real.log (2 + 1 / x) ≤ x := div_le_self hx0.le hlog
    have hsq : (x / Real.log (2 + 1 / x)) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hx0.le (zero_le_one.trans hlog)) hdiv 2
    nlinarith
  · exact (pow_le_pow_of_le_one hx0.le hx1 hd).trans_eq (pow_one x)

/-- Upper bound `fgOneRate d x ≤ x ^ 2` when `1 ≤ d` and `0 < x ≤ 1`. -/
theorem fgOneRate_le_sq {d : ℕ} (_hd : 1 ≤ d) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    fgOneRate d x ≤ x ^ 2 := by
  dsimp [fgOneRate]
  split_ifs with h1 h2
  · exact le_rfl
  · have hlog : 1 ≤ Real.log (2 + 1 / x) := fgOneLeLogTwoAddInv hx0 hx1
    have hdiv : x / Real.log (2 + 1 / x) ≤ x := div_le_self hx0.le hlog
    exact pow_le_pow_left₀ (div_nonneg hx0.le (zero_le_one.trans hlog)) hdiv 2
  · have h2d : 2 ≤ d := by omega
    exact pow_le_pow_of_le_one hx0.le hx1 h2d

end ElementaryBounds

/-! ### 2. Product-measure exponential Chernoff and Bennett concentration -/

section ProductConcentration

private lemma lintegral_pi_fin_prod {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] :
    ∀ (N : ℕ) (g : E → ℝ≥0∞), Measurable g →
      (∫⁻ ξ : Fin N → E, ∏ i : Fin N, g (ξ i) ∂(Measure.pi fun _ ↦ P)) = (∫⁻ u, g u ∂P) ^ N
  | 0, g, _ => by simp
  | N + 1, g, hg => by
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ P) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ E) 0
      have hprod_meas : Measurable fun p : E × (Fin N → E) ↦
          g p.1 * ∏ j : Fin N, g (p.2 j) :=
        (hg.comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            hg.comp ((measurable_pi_apply j).comp measurable_snd))
      have hcomp := hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
        (f := fun ξ : Fin (N + 1) → E ↦ ∏ i : Fin (N + 1), g (ξ i))
      rw [← hcomp]
      have heq : (fun p : E × (Fin N → E) ↦ ∏ i : Fin (N + 1), g (e.symm p i)) =
          fun p : E × (Fin N → E) ↦ g p.1 * ∏ j : Fin N, g (p.2 j) := by
        ext p
        rw [Fin.prod_univ_succ]
        simp [e]
      have hprod_meas2 : Measurable fun q : Fin N → E ↦ ∏ j : Fin N, g (q j) :=
        Finset.measurable_prod Finset.univ fun j _ ↦ hg.comp (measurable_pi_apply j)
      have hinner : (fun u : E ↦ ∫⁻ q : Fin N → E, g u * ∏ j : Fin N, g (q j)
          ∂(Measure.pi fun _ ↦ P)) = fun u : E ↦ g u * (∫⁻ v, g v ∂P) ^ N := by
        ext u
        rw [lintegral_const_mul _ hprod_meas2, lintegral_pi_fin_prod P N g hg]
      rw [heq, lintegral_prod _ hprod_meas.aemeasurable]
      dsimp only
      rw [hinner, lintegral_mul_const _ hg, pow_succ']

/-- Exponential Markov tail bound for i.i.d. empirical averages under `Measure.pi`. -/
theorem fgPiMeanTailLeExp {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {φ : E → ℝ} (hφ : Measurable φ) {lam M : ℝ} (hlam : 0 ≤ lam)
    (hmgf : ∫⁻ u, ENNReal.ofReal (Real.exp (lam * φ u)) ∂P ≤ ENNReal.ofReal (Real.exp M))
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} ≤
      ENNReal.ofReal (Real.exp (-lam * (N : ℝ) * t + (N : ℝ) * M)) := by
  let μN : Measure (Fin N → E) := Measure.pi fun _ ↦ P
  let F : (Fin N → E) → ℝ≥0∞ := fun ξ ↦ ∏ i : Fin N, ENNReal.ofReal (Real.exp (lam * φ (ξ i)))
  have hg : Measurable fun u : E ↦ ENNReal.ofReal (Real.exp (lam * φ u)) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (measurable_const.mul hφ)))
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsub : {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} ⊆
      {ξ : Fin N → E | ENNReal.ofReal (Real.exp (lam * (N : ℝ) * t)) ≤ F ξ} := fun ξ hξ ↦ by
    have hsum : (N : ℝ) * t ≤ ∑ i : Fin N, φ (ξ i) := (le_inv_mul_iff₀ hN_pos).1 hξ
    have hexp_le : Real.exp (lam * (N : ℝ) * t) ≤
        ∏ i : Fin N, Real.exp (lam * φ (ξ i)) := by
      calc Real.exp (lam * (N : ℝ) * t)
          ≤ Real.exp (lam * ∑ i : Fin N, φ (ξ i)) :=
            Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hlam)
        _ = Real.exp (∑ i : Fin N, lam * φ (ξ i)) := by rw [Finset.mul_sum]
        _ = ∏ i : Fin N, Real.exp (lam * φ (ξ i)) := Real.exp_sum _ _
    have hprod_eq : F ξ = ENNReal.ofReal (∏ i : Fin N, Real.exp (lam * φ (ξ i))) := by
      dsimp [F]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
    simp only [Set.mem_ofPred_eq]
    rw [hprod_eq]
    exact ENNReal.ofReal_le_ofReal hexp_le
  have hlint_F : ∫⁻ ξ, F ξ ∂μN ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * M)) := by
    calc ∫⁻ ξ, F ξ ∂μN = (∫⁻ u, ENNReal.ofReal (Real.exp (lam * φ u)) ∂P) ^ N :=
          lintegral_pi_fin_prod P N _ hg
      _ ≤ (ENNReal.ofReal (Real.exp M)) ^ N := pow_le_pow_left' hmgf N
      _ = ENNReal.ofReal ((Real.exp M) ^ N) := by rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
      _ = ENNReal.ofReal (Real.exp ((N : ℝ) * M)) := by rw [← Real.exp_nat_mul]
  have hmark : ENNReal.ofReal (Real.exp (lam * (N : ℝ) * t)) *
      μN {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * M)) := by
    refine (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans ?_
    exact (mul_meas_ge_le_lintegral₀ hF_meas.aemeasurable _).trans hlint_F
  have hpos : ENNReal.ofReal (Real.exp (lam * (N : ℝ) * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hdiv : μN {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * M)) / ENNReal.ofReal (Real.exp (lam * (N : ℝ) * t)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).2
      (by rwa [mul_comm])
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (congrArg Real.exp (by ring)))

private lemma uniformProbMeasure_real_eq {E : Type*} [MeasurableSpace E]
    (N : ℕ) (_hN : 1 ≤ N) (ξ : Fin N → E) (S : Set E) (hS : MeasurableSet S) :
    (uniformProbMeasure ξ).real S =
      (N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (fun _ ↦ (1 : ℝ)) (ξ i) := by
  have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
  rw [uniformProbMeasure_def, Measure.real, finiteProbMeasure_apply (hs := hS), hcard]
  have hterm : ∀ i : Fin N,
      ENNReal.ofReal ((N : ℝ)⁻¹) * S.indicator 1 (ξ i) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * S.indicator (fun _ ↦ (1 : ℝ)) (ξ i)) := fun i ↦ by
    by_cases hi : ξ i ∈ S
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)), Finset.mul_sum]

/-- Single-set empirical upper tail inequality via unit-tilted Bennett bound (`t ≥ 2 * q`). -/
theorem fgSingleSetUpperTailLe {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {S : Set E} (hS : MeasurableSet S) {q : ℝ} (hq : P.real S ≤ q)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 2 * q ≤ t) :
    (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → E | t ≤ (uniformProbMeasure ξ).real S - P.real S} ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * t / 2)) := by
  let φ : E → ℝ := fun u ↦ S.indicator (fun _ ↦ (1 : ℝ)) u - P.real S
  have hφ : Measurable φ := (measurable_const.indicator hS).sub measurable_const
  have hmgf_r : ∫ u, Real.exp (1 * φ u) ∂P ≤ Real.exp q := by
    let g : E → ℝ := fun u ↦ 1 + (Real.exp 1 - 1) * S.indicator (fun _ ↦ (1 : ℝ)) u
    have hpt : ∀ u, Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u) ≤ g u := fun u ↦ by
      by_cases hu : u ∈ S
      · simp [g, Set.indicator_of_mem hu]
      · simp [g, Set.indicator_of_notMem hu]
    have hg_int : Integrable g P :=
      (integrable_const 1).add (((integrable_indicator_iff hS).2 integrableOn_const).const_mul _)
    have hexp_int : Integrable (fun u ↦ Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u)) P := by
      refine Integrable.mono' hg_int
        ((Real.measurable_exp.comp (measurable_const.indicator hS)).aestronglyMeasurable) ?_
      filter_upwards with u
      exact (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸ (hpt u)
    have huniv : P.real univ = 1 := by simp [Measure.real]
    have hint_g : ∫ u, g u ∂P = 1 + (Real.exp 1 - 1) * P.real S := by
      rw [integral_add (integrable_const 1)
        (((integrable_indicator_iff hS).2 integrableOn_const).const_mul _),
        integral_const, smul_eq_mul, huniv, mul_one, integral_const_mul,
        integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    have hE_s : ∫ u, Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u) ∂P ≤
        Real.exp (P.real S + (Real.exp 1 - 2) * P.real S) := by
      calc ∫ u, Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u) ∂P
          ≤ ∫ u, g u ∂P := integral_mono hexp_int hg_int hpt
        _ = 1 + (P.real S + (Real.exp 1 - 2) * P.real S) := by rw [hint_g]; ring
        _ ≤ Real.exp (P.real S + (Real.exp 1 - 2) * P.real S) :=
            (add_comm 1 _).trans_le (Real.add_one_le_exp _)
    have h1 : ∀ u, Real.exp (1 * φ u) =
        Real.exp (-P.real S) * Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u) := fun u ↦ by
      rw [one_mul, ← Real.exp_add]; congr 1; dsimp [φ]; ring
    simp_rw [h1, integral_const_mul]
    calc Real.exp (-P.real S) * ∫ u, Real.exp (S.indicator (fun _ ↦ (1 : ℝ)) u) ∂P
        ≤ Real.exp (-P.real S) * Real.exp (P.real S + (Real.exp 1 - 2) * P.real S) :=
          mul_le_mul_of_nonneg_left hE_s (Real.exp_pos _).le
      _ = Real.exp ((Real.exp 1 - 2) * P.real S) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp q := Real.exp_le_exp.2 <| by
          have h0 : 0 ≤ P.real S := measureReal_nonneg
          nlinarith [exp_one_sub_two_le_one, hq, h0]
  have hmgf : ∫⁻ u, ENNReal.ofReal (Real.exp (1 * φ u)) ∂P ≤ ENNReal.ofReal (Real.exp q) := by
    have hmeas : Measurable fun u ↦ Real.exp (1 * φ u) :=
      Real.measurable_exp.comp (measurable_const.mul hφ)
    have hle_c : ∀ u, ‖Real.exp (1 * φ u)‖ ≤ Real.exp 1 := fun u ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      have h1 : S.indicator (fun _ ↦ (1 : ℝ)) u ≤ 1 := by
        by_cases hu : u ∈ S <;> simp [hu]
      linarith [measureReal_nonneg (μ := P) (s := S)]
    have hint : Integrable (fun u ↦ Real.exp (1 * φ u)) P :=
      Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp 1) (ae_of_all P hle_c)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun u ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hmgf_r
  have hpi := fgPiMeanTailLeExp P hφ zero_le_one hmgf N hN t
  have heq_set : {ξ : Fin N → E | t ≤ (uniformProbMeasure ξ).real S - P.real S} =
      {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} := by
    ext ξ
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
    have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (fun _ ↦ (1 : ℝ)) (ξ i) - P.real S := by
      dsimp [φ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    simp only [Set.mem_ofPred_eq]
    rw [uniformProbMeasure_real_eq N hN ξ S hS, hsum]
  rw [heq_set]
  refine hpi.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [ht, hN0]

/-- Bennett-type `ℓ₁` tail concentration for empirical frequencies over disjoint cells `Q`. -/
theorem fgDisjointL1TailLe {E κ : Type*} [MeasurableSpace E] [Fintype κ]
    (P : Measure E) [IsProbabilityMeasure P] {Q : κ → Set E} (hQm : ∀ j, MeasurableSet (Q j))
    (hQd : Pairwise (Disjoint on Q)) {B : Set E} (hBQ : ∀ j, Q j ⊆ B) {q : ℝ} (hq_pos : 0 < q)
    (hq : P.real B ≤ q) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) :
    (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → E |
          t ≤ ∑ j : κ, |(uniformProbMeasure ξ).real (Q j) - P.real (Q j)|} ≤
      ENNReal.ofReal (Real.exp ((Fintype.card κ : ℝ) * Real.log 2 -
        (N : ℝ) * min (t ^ 2 / (4 * q)) (t / 2))) := by
  classical
  let μN : Measure (Fin N → E) := Measure.pi fun _ ↦ P
  let lam : ℝ := min 1 (t / (2 * q))
  have hlam0 : 0 ≤ lam := le_min zero_le_one (div_nonneg ht0 (by positivity))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let tailσ : (κ → Bool) → ℝ≥0∞ := fun σ ↦
    μN {ξ : Fin N → E |
      t ≤ ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j))}
  have hboundσ : ∀ σ : κ → Bool,
      tailσ σ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * min (t ^ 2 / (4 * q)) (t / 2))) := by
    intro σ
    let s : E → ℝ := fun u ↦ ∑ j : κ, sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) u
    let m : ℝ := ∑ j : κ, sgn (σ j) * P.real (Q j)
    let φ : E → ℝ := fun u ↦ s u - m
    have hs_meas : Measurable s := Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_const.indicator (hQm j))
    have hφ_meas : Measurable φ := hs_meas.sub measurable_const
    have hs_mem : ∀ u, s u = 0 ∨ s u = 1 ∨ s u = -1 := fun u ↦ by
      by_cases hex : ∃ j, u ∈ Q j
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsum : s u = sgn (σ j₀) := by
          dsimp [s]
          rw [Finset.sum_eq_single j₀]
          · simp [Set.indicator_of_mem hj₀]
          · intro j _ hne
            have hnot : u ∉ Q j := fun hj ↦ (hQd hne).le_bot ⟨hj, hj₀⟩
            simp [Set.indicator_of_notMem hnot]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
        rw [hsum]; cases σ j₀ <;> simp [sgn]
      · push Not at hex
        left; dsimp [s]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Set.indicator_of_notMem (hex j)]
    have hs_sq : ∀ u, (s u) ^ 2 ≤ (⋃ j : κ, Q j).indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
      by_cases hex : ∃ j, u ∈ Q j
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Set.indicator_of_mem (Set.mem_iUnion.2 ⟨j₀, hj₀⟩)]
        rcases hs_mem u with h | h | h <;> rw [h] <;> norm_num
      · push Not at hex
        have hs0 : s u = 0 := Finset.sum_eq_zero fun j _ ↦ by
          simp [Set.indicator_of_notMem (hex j)]
        rw [hs0]; norm_num; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have hUnion_meas : MeasurableSet (⋃ j : κ, Q j) := MeasurableSet.iUnion hQm
    have hUnion_real : P.real (⋃ j : κ, Q j) ≤ q :=
      (measureReal_mono (Set.iUnion_subset hBQ)).trans hq
    let g : E → ℝ := fun u ↦
      1 + lam * s u + (Real.exp lam - 1 - lam) * (⋃ j : κ, Q j).indicator (fun _ ↦ (1 : ℝ)) u
    have hcoeff_nn : 0 ≤ Real.exp lam - 1 - lam := by linarith [Real.add_one_le_exp lam]
    have hpt : ∀ u, Real.exp (lam * s u) ≤ g u := fun u ↦
      (exp_le_bennett_of_mem hlam0 (hs_mem u)).trans
        (by linarith [mul_le_mul_of_nonneg_left (hs_sq u) hcoeff_nn])
    have hsum_int_aux : ∀ T : Finset κ,
        Integrable (fun u ↦ ∑ j ∈ T, sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) u) P ∧
        ∫ u, ∑ j ∈ T, sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) u ∂P =
          ∑ j ∈ T, sgn (σ j) * P.real (Q j) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
          have hjt : Integrable (fun u ↦ sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) u) P :=
            ((integrable_indicator_iff (hQm j)).2 integrableOn_const).const_mul _
          have heq_fn : (fun u ↦ ∑ k ∈ insert j T,
                sgn (σ k) * (Q k).indicator (fun _ ↦ (1 : ℝ)) u) =
              fun u ↦ sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) u +
                ∑ k ∈ T, sgn (σ k) * (Q k).indicator (fun _ ↦ (1 : ℝ)) u := by
            ext u; exact Finset.sum_insert hj
          refine ⟨by rw [heq_fn]; exact hjt.fun_add ih.1, ?_⟩
          rw [heq_fn, integral_add hjt ih.1, integral_const_mul, integral_indicator (hQm j),
            setIntegral_const, smul_eq_mul, mul_one, ih.2, Finset.sum_insert hj]
    have hs_int : Integrable s P := (hsum_int_aux Finset.univ).1
    have hU_int : Integrable ((⋃ j : κ, Q j).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_indicator_iff hUnion_meas).2 integrableOn_const
    let g₁ : E → ℝ := fun u ↦ 1 + lam * s u
    have hg₁_int : Integrable g₁ P := (integrable_const 1).fun_add (hs_int.const_mul lam)
    have hg_eq : g = fun u ↦ g₁ u +
        (Real.exp lam - 1 - lam) * (⋃ j : κ, Q j).indicator (fun _ ↦ (1 : ℝ)) u := rfl
    have hg_int : Integrable g P := by
      rw [hg_eq]; exact hg₁_int.fun_add (hU_int.const_mul _)
    have hexp_s_int : Integrable (fun u ↦ Real.exp (lam * s u)) P := by
      refine Integrable.mono' hg_int
        (Real.measurable_exp.comp (measurable_const.mul hs_meas)).aestronglyMeasurable ?_
      filter_upwards with u; rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt u
    have hint_s : ∫ u, s u ∂P = m := (hsum_int_aux Finset.univ).2
    have hint_U : ∫ u, (⋃ j : κ, Q j).indicator (fun _ ↦ (1 : ℝ)) u ∂P =
        P.real (⋃ j : κ, Q j) := by
      rw [integral_indicator hUnion_meas, setIntegral_const, smul_eq_mul, mul_one]
    have huniv : P.real univ = 1 := by simp [Measure.real]
    have hint_g : ∫ u, g u ∂P ≤ 1 + lam * m + (Real.exp lam - 1 - lam) * q := by
      rw [hg_eq, integral_add hg₁_int (hU_int.const_mul _)]
      dsimp only [g₁]
      rw [integral_add (integrable_const 1) (hs_int.const_mul lam), integral_const, smul_eq_mul,
        huniv, mul_one, integral_const_mul, hint_s, integral_const_mul, hint_U]
      nlinarith [hcoeff_nn, hUnion_real]
    have hmgf_r : ∫ u, Real.exp (lam * φ u) ∂P ≤
        Real.exp ((Real.exp lam - 1 - lam) * q) := by
      have h1 : ∀ u, Real.exp (lam * φ u) = Real.exp (-lam * m) * Real.exp (lam * s u) :=
        fun u ↦ by rw [← Real.exp_add]; congr 1; dsimp [φ]; ring
      simp_rw [h1, integral_const_mul]
      have hE_s : ∫ u, Real.exp (lam * s u) ∂P ≤
          Real.exp (lam * m + (Real.exp lam - 1 - lam) * q) :=
        (integral_mono hexp_s_int hg_int hpt).trans
          (hint_g.trans
            (by linarith [Real.add_one_le_exp (lam * m + (Real.exp lam - 1 - lam) * q)]))
      calc Real.exp (-lam * m) * ∫ u, Real.exp (lam * s u) ∂P
          ≤ Real.exp (-lam * m) * Real.exp (lam * m + (Real.exp lam - 1 - lam) * q) :=
            mul_le_mul_of_nonneg_left hE_s (Real.exp_pos _).le
        _ = Real.exp ((Real.exp lam - 1 - lam) * q) := by rw [← Real.exp_add]; ring_nf
    have hmgf : ∫⁻ u, ENNReal.ofReal (Real.exp (lam * φ u)) ∂P ≤
        ENNReal.ofReal (Real.exp ((Real.exp lam - 1 - lam) * q)) := by
      have hs_bd : ∀ u, |s u| ≤ 1 := fun u ↦ by
        rcases hs_mem u with h | h | h <;> rw [h] <;> norm_num
      have hbd : ∀ u, ‖Real.exp (lam * φ u)‖ ≤ Real.exp (1 + |m|) := fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.2
        have h2 : φ u ≤ 1 + |m| := by
          have : s u ≤ 1 := (abs_le.1 (hs_bd u)).2
          linarith [le_abs_self (-m), abs_neg m]
        calc lam * φ u ≤ 1 * (1 + |m|) := by
              nlinarith [hlam0, hlam1, show 0 ≤ 1 + |m| by positivity]
          _ = 1 + |m| := one_mul _
      have hint_φ : Integrable (fun u ↦ Real.exp (lam * φ u)) P :=
        Integrable.of_bound
          (Real.measurable_exp.comp (measurable_const.mul hφ_meas)).aestronglyMeasurable
          (Real.exp (1 + |m|)) (ae_of_all P hbd)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_φ (ae_of_all P fun u ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hmgf_r
    have hpi := fgPiMeanTailLeExp P hφ_meas hlam0 hmgf N hN t
    have heq_set : {ξ : Fin N → E |
          t ≤ ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j))} =
        {ξ : Fin N → E | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} := by
      ext ξ
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
      have hsum : ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j)) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i) := by
        have h1 : ∀ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j)) =
            sgn (σ j) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (Q j).indicator (fun _ ↦ (1 : ℝ)) (ξ i)) -
              sgn (σ j) * P.real (Q j) := fun j ↦ by
          rw [uniformProbMeasure_real_eq N hN ξ (Q j) (hQm j), mul_sub]
        have hsum1 : ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j)) =
            (∑ j : κ, sgn (σ j) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, (Q j).indicator (fun _ ↦ (1 : ℝ)) (ξ i))) - m := by
          simp_rw [h1, Finset.sum_sub_distrib]; rfl
        have hswap : ∑ j : κ, sgn (σ j) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, (Q j).indicator (fun _ ↦ (1 : ℝ)) (ξ i)) =
            (N : ℝ)⁻¹ * ∑ i : Fin N, s (ξ i) := by
          calc ∑ j : κ, sgn (σ j) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, (Q j).indicator (fun _ ↦ (1 : ℝ)) (ξ i))
              = (N : ℝ)⁻¹ * ∑ j : κ, ∑ i : Fin N,
                  sgn (σ j) * (Q j).indicator (fun _ ↦ (1 : ℝ)) (ξ i) := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                  ring
            _ = (N : ℝ)⁻¹ * ∑ i : Fin N, s (ξ i) := by
                  congr 1; rw [Finset.sum_comm]
        rw [hsum1, hswap]
        dsimp [φ]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      simp only [Set.mem_ofPred_eq]
      rw [hsum]
    dsimp only [tailσ]
    rw [heq_set]
    refine hpi.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    by_cases hle : t ≤ 2 * q
    · have hlam_eq : lam = t / (2 * q) := min_eq_right ((div_le_one (by positivity)).2 hle)
      have hlam_exp : Real.exp lam - 1 - lam ≤ (t / (2 * q)) ^ 2 := by
        rw [← hlam_eq]; exact exp_sub_one_sub_le_sq hlam0 hlam1
      have hmin_eq : min (t ^ 2 / (4 * q)) (t / 2) = t ^ 2 / (4 * q) :=
        min_eq_left (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      rw [hmin_eq, hlam_eq]
      have hq_exp := mul_le_mul_of_nonneg_right hlam_exp hq_pos.le
      rw [hlam_eq] at hq_exp
      have hcalc : -(t / (2 * q)) * (N : ℝ) * t + (N : ℝ) * ((t / (2 * q)) ^ 2 * q) =
          -(N : ℝ) * (t ^ 2 / (4 * q)) := by field_simp [hq_pos.ne']; ring
      have hlin : -(t / (2 * q)) * (N : ℝ) * t + (N : ℝ) * ((Real.exp (t / (2 * q)) - 1 -
          t / (2 * q)) * q) ≤ -(N : ℝ) * (t ^ 2 / (4 * q)) := by
        calc -(t / (2 * q)) * (N : ℝ) * t + (N : ℝ) * ((Real.exp (t / (2 * q)) - 1 -
                t / (2 * q)) * q)
            ≤ -(t / (2 * q)) * (N : ℝ) * t + (N : ℝ) * ((t / (2 * q)) ^ 2 * q) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_exp hN_nn)
          _ = -(N : ℝ) * (t ^ 2 / (4 * q)) := hcalc
      simpa [← hlam_eq] using hlin
    · push Not at hle
      have hlam_eq : lam = 1 := min_eq_left ((one_le_div (by positivity)).2 hle.le)
      have hmin_eq : min (t ^ 2 / (4 * q)) (t / 2) = t / 2 :=
        min_eq_right (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
      rw [hmin_eq, hlam_eq]
      have h1 : (Real.exp 1 - 1 - 1) * q ≤ 1 * q :=
        mul_le_mul_of_nonneg_right (by linarith [exp_one_sub_two_le_one]) hq_pos.le
      have h2 : -(1 : ℝ) * (N : ℝ) * t + (N : ℝ) * ((Real.exp 1 - 1 - 1) * q) ≤
          -(1 : ℝ) * (N : ℝ) * t + (N : ℝ) * (1 * q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hN_nn)
      have h3 : -(1 : ℝ) * (N : ℝ) * t + (N : ℝ) * (1 * q) ≤ -(N : ℝ) * (t / 2) := by
        nlinarith [hN_nn, hle]
      exact h2.trans h3
  have hcover : {ξ : Fin N → E |
        t ≤ ∑ j : κ, |(uniformProbMeasure ξ).real (Q j) - P.real (Q j)|} ⊆
      ⋃ σ : κ → Bool, {ξ : Fin N → E |
        t ≤ ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j))} := by
    intro ξ hξ
    let σ₀ : κ → Bool := fun j ↦ if 0 ≤ (uniformProbMeasure ξ).real (Q j) - P.real (Q j)
      then true else false
    refine Set.mem_iUnion.2 ⟨σ₀, ?_⟩
    have heq : ∑ j : κ, |((uniformProbMeasure ξ).real (Q j) - P.real (Q j))| =
        ∑ j : κ, sgn (σ₀ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [σ₀]
      rcases le_or_gt 0 ((uniformProbMeasure ξ).real (Q j) - P.real (Q j)) with hj | hj
      · have hσ : (if 0 ≤ (uniformProbMeasure ξ).real (Q j) - P.real (Q j)
            then true else false) = true := ite_eq_left_iff.2 fun h ↦ absurd hj h
        rw [hσ]; simp [sgn, abs_of_nonneg hj]
      · have hσ : (if 0 ≤ (uniformProbMeasure ξ).real (Q j) - P.real (Q j)
            then true else false) = false := ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hj)
        rw [hσ]; simp [sgn, abs_of_neg hj]
    simp only [Set.mem_ofPred_eq] at hξ ⊢
    rwa [← heq]
  calc μN {ξ | t ≤ ∑ j : κ, |(uniformProbMeasure ξ).real (Q j) - P.real (Q j)|}
      ≤ μN (⋃ σ : κ → Bool, {ξ |
          t ≤ ∑ j : κ, sgn (σ j) * ((uniformProbMeasure ξ).real (Q j) - P.real (Q j))}) :=
        measure_mono hcover
    _ ≤ ∑ σ : κ → Bool, tailσ σ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _σ : κ → Bool,
          ENNReal.ofReal (Real.exp (-(N : ℝ) * min (t ^ 2 / (4 * q)) (t / 2))) :=
        Finset.sum_le_sum fun σ _ ↦ hboundσ σ
    _ = ENNReal.ofReal (Real.exp ((Fintype.card κ : ℝ) * Real.log 2 -
          (N : ℝ) * min (t ^ 2 / (4 * q)) (t / 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
          Real.rpow_def_of_pos two_pos, ← Real.exp_add]
        congr 1; ring

end ProductConcentration

/-! ### 3. Annulus tail decay, outer Haar truncation, and cutoff selection -/

section AnnulusAndOuter

/-- Dyadic Markov upper bound on `P.real (fournierGuillinAnnulus d k)`. -/
def fgAnnulusBound (γ A a : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else min 1 (A * Real.exp (-γ * (2 : ℝ) ^ (a * ((k - 1 : ℕ) : ℝ))))

/-- Strict positivity of `MeasureTheory.fgAnnulusBound`. -/
theorem fgAnnulusBound_pos {γ A a : ℝ} (hA : 0 < A) (k : ℕ) :
    0 < fgAnnulusBound γ A a k := by
  dsimp [fgAnnulusBound]; split_ifs
  · exact zero_lt_one
  · exact lt_min zero_lt_one (mul_pos hA (Real.exp_pos _))

/-- Unit upper bound `fgAnnulusBound γ A a k ≤ 1`. -/
theorem fgAnnulusBound_le_one (γ A a : ℝ) (k : ℕ) :
    fgAnnulusBound γ A a k ≤ 1 := by
  dsimp [fgAnnulusBound]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Stretched-exponential Markov bound for `P.real (fournierGuillinAnnulus d k)`. -/
theorem fgMeasureRealAnnulusLe {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    (k : ℕ) :
    P.real (fournierGuillinAnnulus d k) ≤ fgAnnulusBound γ A a k := by
  dsimp [fgAnnulusBound]
  split_ifs with hk
  · subst hk; exact measureReal_le_one
  · refine le_min measureReal_le_one ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hsub : fournierGuillinAnnulus d (m + 1) ⊆
        {u : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal (Real.exp (γ * (2 : ℝ) ^ (a * (m : ℝ)))) ≤
            ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a))} := fun u hu ↦ by
      have hnorm : (2 : ℝ) ^ m ≤ ‖u‖ := two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ hu
      have hrpow : (2 : ℝ) ^ (a * (m : ℝ)) ≤ ‖u‖ ^ a := by
        calc (2 : ℝ) ^ (a * (m : ℝ)) = ((2 : ℝ) ^ (m : ℝ)) ^ a := by
              rw [← Real.rpow_mul zero_le_two, mul_comm]
          _ = ((2 : ℝ) ^ m) ^ a := by rw [Real.rpow_natCast]
          _ ≤ ‖u‖ ^ a := Real.rpow_le_rpow (by positivity) hnorm ha
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrpow hγ))
    have hm : ENNReal.ofReal (Real.exp (γ * (2 : ℝ) ^ (a * (m : ℝ)))) *
        P (fournierGuillinAnnulus d (m + 1)) ≤ ENNReal.ofReal A := by
      refine (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans ?_
      have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) :=
        ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const a)))
      exact (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable _).trans hlight
    have hpos : ENNReal.ofReal (Real.exp (γ * (2 : ℝ) ^ (a * (m : ℝ)))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hdiv : P (fournierGuillinAnnulus d (m + 1)) ≤
        ENNReal.ofReal (A * Real.exp (-γ * (2 : ℝ) ^ (a * (m : ℝ)))) := by
      have h1 : P (fournierGuillinAnnulus d (m + 1)) ≤
          ENNReal.ofReal A / ENNReal.ofReal (Real.exp (γ * (2 : ℝ) ^ (a * (m : ℝ)))) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).2
          (by rw [mul_comm]; exact hm)
      refine h1.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv
    simpa [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hA.le (Real.exp_pos _).le)] using hreal

/-- Uniform polynomial-times-annulus-decay bound in the annulus index `k`. -/
theorem fgAnnulusBoundPolyLe {γ A a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hA : 0 < A)
    (M : ℝ) (hM : 0 ≤ M) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (2 : ℝ) ^ (M * (k : ℝ)) * (fgAnnulusBound γ A a k) ^ s ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := fgRpowMulExpNegLe hM (mul_pos hs hγ) ha
  refine ⟨max 1 ((2 : ℝ) ^ M * A ^ s * C₀), by positivity, fun k ↦ ?_⟩
  rcases k with _ | m
  · simp [fgAnnulusBound]
  · have hq_le : fgAnnulusBound γ A a (m + 1) ≤
        A * Real.exp (-γ * (2 : ℝ) ^ (a * (m : ℝ))) := by
      dsimp [fgAnnulusBound]; exact min_le_right _ _
    have hpow_le : (fgAnnulusBound γ A a (m + 1)) ^ s ≤
        A ^ s * Real.exp (-(s * γ) * ((2 : ℝ) ^ m) ^ a) := by
      calc (fgAnnulusBound γ A a (m + 1)) ^ s
          ≤ (A * Real.exp (-γ * (2 : ℝ) ^ (a * (m : ℝ)))) ^ s :=
            Real.rpow_le_rpow (fgAnnulusBound_pos hA _).le hq_le hs.le
        _ = A ^ s * (Real.exp (-γ * (2 : ℝ) ^ (a * (m : ℝ)))) ^ s :=
            Real.mul_rpow hA.le (Real.exp_pos _).le
        _ = A ^ s * Real.exp (-(s * γ) * ((2 : ℝ) ^ m) ^ a) := by
            rw [← Real.exp_mul]; congr 2
            rw [mul_comm a (m : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
            ring
    have hm2 : (2 : ℝ) ^ (M * ((m + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ M * ((2 : ℝ) ^ m) ^ M := by
      have hsum_exp : M * ((m + 1 : ℕ) : ℝ) = M + (m : ℝ) * M := by push_cast; ring
      rw [hsum_exp, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    calc (2 : ℝ) ^ (M * ((m + 1 : ℕ) : ℝ)) * (fgAnnulusBound γ A a (m + 1)) ^ s
        = ((2 : ℝ) ^ M * ((2 : ℝ) ^ m) ^ M) * (fgAnnulusBound γ A a (m + 1)) ^ s := by
          rw [hm2]
      _ ≤ ((2 : ℝ) ^ M * ((2 : ℝ) ^ m) ^ M) *
            (A ^ s * Real.exp (-(s * γ) * ((2 : ℝ) ^ m) ^ a)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 : ℝ) ^ M * A ^ s *
            (((2 : ℝ) ^ m) ^ M * Real.exp (-(s * γ) * ((2 : ℝ) ^ m) ^ a)) := by ring
      _ ≤ (2 : ℝ) ^ M * A ^ s * C₀ :=
          mul_le_mul_of_nonneg_left (hC₀ ((2 : ℝ) ^ m) (one_le_pow₀ one_le_two)) (by positivity)
      _ ≤ max 1 ((2 : ℝ) ^ M * A ^ s * C₀) := le_max_right _ _

/-- Coarse `ℓ₁` bound over all dyadic subcells inside `fournierGuillinAnnulus d k`. -/
theorem fgCellRealL1Le {d : ℕ} (P ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (k ℓ : ℕ) :
    ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        |P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
          ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| ≤
      2 * P.real (fournierGuillinAnnulus d k) +
        (ν.real (fournierGuillinAnnulus d k) - P.real (fournierGuillinAnnulus d k)) := by
  have hdisj : Pairwise (Disjoint on fun F : Fin d → Fin (2 ^ (ℓ + 1)) ↦
      fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F G hFG ↦
    (pairwise_disjoint_fournierGuillinCell d k (ℓ + 1) hFG).mono
      inter_subset_left inter_subset_left
  have hmeas : ∀ F, MeasurableSet
      (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F ↦
    (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter
      (measurableSet_fournierGuillinAnnulus d k)
  have hunion : (⋃ F, fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) =
      fournierGuillinAnnulus d k := by
    rw [← iUnion_inter, iUnion_fournierGuillinCell]
    exact inter_eq_right.2 (fournierGuillinAnnulus_subset_cube d k)
  have hsum_eq : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
      ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) =
        μ.real (fournierGuillinAnnulus d k) := fun μ _ ↦
    (measureReal_iUnion_fintype hdisj hmeas).symm.trans (congrArg μ.real hunion)
  calc ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          |P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
            ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|
      ≤ ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          (P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) +
            ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)) :=
        Finset.sum_le_sum fun F _ ↦ (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
    _ = P.real (fournierGuillinAnnulus d k) + ν.real (fournierGuillinAnnulus d k) := by
        rw [Finset.sum_add_distrib, hsum_eq P inferInstance, hsum_eq ν inferInstance]
    _ = 2 * P.real (fournierGuillinAnnulus d k) +
          (ν.real (fournierGuillinAnnulus d k) - P.real (fournierGuillinAnnulus d k)) := by ring

/-- Geometric series evaluation for `ENNReal.ofReal (c * r ^ n)`. -/
theorem fgTsumOfRealMulPow {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal (c * r ^ n)) = ENNReal.ofReal (c / (1 - r)) := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal (c * r ^ n) =
      ENNReal.ofReal c * (ENNReal.ofReal r) ^ n := fun n ↦ by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hr0]
  have hsub : 1 - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hr1), ← ENNReal.ofReal_mul hc, div_eq_mul_inv]

/-- Prefix-plus-tail splitting of a `ℕ`-indexed `ℝ≥0∞` infinite series. -/
theorem fgSumAddTsumNatAdd (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range k, f i) + (∑' i : ℕ, f (i + k)) = ∑' i : ℕ, f i :=
  Summable.sum_add_tsum_nat_add' (k := k) CompleteLattice.summable

/-- Pointwise bound on the outer Haar tail (`k ≥ K + 1`) by a deterministic light-tail term
plus an empirical truncated norm sum. -/
theorem fgOuterHaarTailLe {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    {M_poly : ℝ} (hM_poly_pos : 0 < M_poly)
    (hM_poly : ∀ r : ℝ, 1 ≤ r → r ^ 2 * Real.exp (-(γ / 4) * r ^ a) ≤ M_poly)
    (K N : ℕ) (hN : 1 ≤ N) (ξ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑' m : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m)) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m))|) ≤
      ENNReal.ofReal (4 * Real.sqrt d * A * M_poly *
          Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) +
        2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)) := by
  classical
  have hinner_sum : ∀ m : ℕ,
      (∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m)) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m))|) ≤
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
          P.real (fournierGuillinAnnulus d (K + 1 + m))) +
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
          (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m))) := fun m ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have := isProbabilityMeasure_uniformProbMeasure ξ
    have hl1 : ∀ ℓ : ℕ,
        ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            |P.real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m)) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m))| ≤
          P.real (fournierGuillinAnnulus d (K + 1 + m)) +
            (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m)) := fun ℓ ↦ by
      linarith [fgCellRealL1Le P (uniformProbMeasure ξ) (K + 1 + m) ℓ]
    calc ∑' ℓ : ℕ, _
        ≤ ∑' ℓ : ℕ,
            ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
              (P.real (fournierGuillinAnnulus d (K + 1 + m)) +
                (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m))) *
              (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ ℓ) := by
          refine tsum_le_tsum fun ℓ ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := mul_le_mul_of_nonneg_left (hl1 ℓ)
            (by positivity : 0 ≤ Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * (2⁻¹ : ℝ) ^ (ℓ + 1))
          exact h.trans_eq (by rw [pow_succ]; ring)
      _ = ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            (P.real (fournierGuillinAnnulus d (K + 1 + m)) +
              (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m))) *
            (2⁻¹ : ℝ) / (1 - 2⁻¹)) :=
          fgTsumOfRealMulPow (by positivity) (by norm_num) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            P.real (fournierGuillinAnnulus d (K + 1 + m))) +
          ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have houter_det : (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
        P.real (fournierGuillinAnnulus d (K + 1 + m)))) ≤
      ENNReal.ofReal (4 * Real.sqrt d * A * M_poly *
        Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) := by
    have hterm_le : ∀ m : ℕ,
        Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * P.real (fournierGuillinAnnulus d (K + 1 + m)) ≤
          2 * Real.sqrt d * A * M_poly * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) *
            (2⁻¹ : ℝ) ^ m := fun m ↦ by
      have hp := fgMeasureRealAnnulusLe (by positivity) hγ.le hA hlight (K + 1 + m)
      have hq : fgAnnulusBound γ A a (K + 1 + m) ≤
          A * Real.exp (-γ * ((2 : ℝ) ^ (K + m)) ^ a) := by
        have hne : K + 1 + m ≠ 0 := by omega
        rw [fgAnnulusBound]; simp only [hne, ite_false]
        refine (min_le_right _ _).trans_eq ?_
        rw [show K + 1 + m - 1 = K + m by omega, mul_comm a, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
      have hr1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + m) := one_le_pow₀ one_le_two
      have hpoly := hM_poly ((2 : ℝ) ^ (K + m)) hr1
      have hr_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (K + m) :=
        pow_le_pow_right₀ one_le_two (Nat.le_add_right m K |>.trans_eq (Nat.add_comm m K))
      have hr_mul : (2 : ℝ) ^ (K + m) * Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) ≤
          M_poly * (2⁻¹ : ℝ) ^ m := by
        calc (2 : ℝ) ^ (K + m) * Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a)
            = (((2 : ℝ) ^ (K + m)) ^ 2 * Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a)) /
                ((2 : ℝ) ^ (K + m)) := by
              rw [sq]; field_simp [pow_ne_zero _ two_ne_zero]
          _ ≤ M_poly / (2 : ℝ) ^ (K + m) := div_le_div_of_nonneg_right hpoly (by positivity)
          _ ≤ M_poly / (2 : ℝ) ^ m := div_le_div_of_nonneg_left hM_poly_pos.le (by positivity) hr_ge
          _ = M_poly * (2⁻¹ : ℝ) ^ m := by rw [div_eq_mul_inv, ← inv_pow]
      have hexp1 : Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) ≤
          Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))
        exact Real.rpow_le_rpow (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_add_right K m)) (zero_le_one.trans ha.le)
      have hexp_split : Real.exp (-γ * ((2 : ℝ) ^ (K + m)) ^ a) ≤
          Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hr_nn : 0 ≤ ((2 : ℝ) ^ (K + m)) ^ a := by positivity
        nlinarith [hγ, hr_nn]
      have hpow_eq : (2 : ℝ) ^ (K + 1 + m) = 2 * (2 : ℝ) ^ (K + m) := by
        rw [show K + 1 + m = (K + m) + 1 by ring, pow_succ']
      have hsplit_mul : A * Real.exp (-γ * ((2 : ℝ) ^ (K + m)) ^ a) ≤
          A * (Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a)) :=
        mul_le_mul_of_nonneg_left hexp_split hA.le
      calc Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * P.real (fournierGuillinAnnulus d (K + 1 + m))
          ≤ Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
              (A * Real.exp (-γ * ((2 : ℝ) ^ (K + m)) ^ a)) :=
            mul_le_mul_of_nonneg_left (hp.trans hq) (by positivity)
        _ ≤ Real.sqrt d * (2 * (2 : ℝ) ^ (K + m)) *
              (A * (Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) *
                Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a))) := by
            rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hsplit_mul (by positivity)
        _ = 2 * Real.sqrt d * A *
              ((2 : ℝ) ^ (K + m) * Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a)) *
              Real.exp (-(γ / 4) * ((2 : ℝ) ^ (K + m)) ^ a) := by ring
        _ ≤ 2 * Real.sqrt d * A * (M_poly * (2⁻¹ : ℝ) ^ m) *
              Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hr_mul (by positivity))
              hexp1 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    calc ∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            P.real (fournierGuillinAnnulus d (K + 1 + m)))
        ≤ ∑' m : ℕ, ENNReal.ofReal ((2 * Real.sqrt d * A * M_poly *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) * (2⁻¹ : ℝ) ^ m) :=
          tsum_le_tsum (fun m ↦ ENNReal.ofReal_le_ofReal (hterm_le m))
      _ = ENNReal.ofReal ((2 * Real.sqrt d * A * M_poly *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) / (1 - 2⁻¹)) :=
          fgTsumOfRealMulPow (by positivity) (by norm_num) (by norm_num)
      _ = ENNReal.ofReal (4 * Real.sqrt d * A * M_poly *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) := by congr 1; ring
  have houter_rand : (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
        (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m)))) ≤
      ENNReal.ofReal (2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)) := by
    have heq_m : ∀ m : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
          (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m))) =
        ∑ i : Fin N, ENNReal.ofReal (Real.sqrt d * (N : ℝ)⁻¹ * (2 : ℝ) ^ (K + 1 + m) *
          (fournierGuillinAnnulus d (K + 1 + m)).indicator (fun _ ↦ (1 : ℝ)) (ξ i)) := fun m ↦ by
      rw [uniformProbMeasure_real_eq N hN ξ (fournierGuillinAnnulus d (K + 1 + m))
          (measurableSet_fournierGuillinAnnulus d _),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hswap : ∀ (s : Finset (Fin N)) (f : Fin N → ℕ → ℝ≥0∞),
        (∑' m : ℕ, ∑ i ∈ s, f i m) = ∑ i ∈ s, ∑' m : ℕ, f i m := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp only [Finset.sum_insert hi, tsum_add, ih]
    simp_rw [heq_m, hswap Finset.univ]
    have hi_le : ∀ i : Fin N,
        (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (N : ℝ)⁻¹ * (2 : ℝ) ^ (K + 1 + m) *
          (fournierGuillinAnnulus d (K + 1 + m)).indicator (fun _ ↦ (1 : ℝ)) (ξ i))) ≤
        ENNReal.ofReal (2 * Real.sqrt d * (N : ℝ)⁻¹ *
          if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0) := fun i ↦ by
      by_cases hex : ∃ m₀ : ℕ, ξ i ∈ fournierGuillinAnnulus d (K + 1 + m₀)
      · obtain ⟨m₀, hm₀⟩ := hex
        have honly : ∀ m : ℕ, m ≠ m₀ →
            ENNReal.ofReal (Real.sqrt d * (N : ℝ)⁻¹ * (2 : ℝ) ^ (K + 1 + m) *
              (fournierGuillinAnnulus d (K + 1 + m)).indicator
                (fun _ ↦ (1 : ℝ)) (ξ i)) = 0 := by
          intro m hne
          have hdisj := pairwise_disjoint_fournierGuillinAnnulus d
            (by omega : K + 1 + m ≠ K + 1 + m₀)
          have hnot : ξ i ∉ fournierGuillinAnnulus d (K + 1 + m) :=
            fun hmem ↦ hdisj.le_bot ⟨hmem, hm₀⟩
          simp [Set.indicator_of_notMem hnot]
        rw [tsum_eq_single m₀ honly, Set.indicator_of_mem hm₀, mul_one]
        have hm₀_mem : ξ i ∈ fournierGuillinAnnulus d ((K + m₀) + 1) := by
          rwa [show (K + m₀) + 1 = K + 1 + m₀ by ring]
        have hnorm_km : (2 : ℝ) ^ (K + m₀) ≤ ‖ξ i‖ :=
          two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ hm₀_mem
        have hnorm_k : (2 : ℝ) ^ K ≤ ‖ξ i‖ :=
          (pow_le_pow_right₀ one_le_two (Nat.le_add_right K m₀)).trans hnorm_km
        simp only [hnorm_k, ite_true]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_eq : (2 : ℝ) ^ (K + 1 + m₀) = 2 * (2 : ℝ) ^ (K + m₀) := by
          rw [show K + 1 + m₀ = (K + m₀) + 1 by ring, pow_succ']
        rw [hpow_eq]
        nlinarith [hnorm_km, show 0 ≤ Real.sqrt d * (N : ℝ)⁻¹ by positivity]
      · push Not at hex
        have hzero : (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (N : ℝ)⁻¹ * (2 : ℝ) ^ (K + 1 + m) *
              (fournierGuillinAnnulus d (K + 1 + m)).indicator
                (fun _ ↦ (1 : ℝ)) (ξ i))) = 0 := by
          have h0 : ∀ m : ℕ, ENNReal.ofReal (Real.sqrt d * (N : ℝ)⁻¹ * (2 : ℝ) ^ (K + 1 + m) *
              (fournierGuillinAnnulus d (K + 1 + m)).indicator
                (fun _ ↦ (1 : ℝ)) (ξ i)) = 0 := fun m ↦ by
            simp [Set.indicator_of_notMem (hex m)]
          simp_rw [h0, tsum_zero]
        rw [hzero]; exact zero_le
    refine (Finset.sum_le_sum fun i _ ↦ hi_le i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ∑' m : ℕ, _
      ≤ ∑' m : ℕ, (ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            P.real (fournierGuillinAnnulus d (K + 1 + m))) +
          ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m)))) :=
        tsum_le_tsum hinner_sum
    _ = (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            P.real (fournierGuillinAnnulus d (K + 1 + m)))) +
        (∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) *
            (uniformProbMeasure ξ).real (fournierGuillinAnnulus d (K + 1 + m)))) :=
        tsum_add
    _ ≤ ENNReal.ofReal (4 * Real.sqrt d * A * M_poly *
            Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) +
        ENNReal.ofReal (2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)) :=
        add_le_add houter_det houter_rand
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)))]

/-- Sub-exponential empirical probability bound for the truncated norm tail at scale `K`. -/
theorem fgOuterTailProbLe {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {a γ A : ℝ}
    (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    {K : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hcut_mgf : A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) ≤
      (γ / (64 * Real.sqrt d)) * x)
    (N : ℕ) (hN : 1 ≤ N) :
    (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          x / 8 ≤ 2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)} ≤
      ENNReal.ofReal (Real.exp (-(γ / (64 * Real.sqrt d)) * (N : ℝ) * x)) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ if (2 : ℝ) ^ K ≤ ‖u‖ then ‖u‖ else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const measurable_norm)
      measurable_norm measurable_const
  let lam : ℝ := (γ / 2) * ((2 : ℝ) ^ K) ^ (a - 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam_ge : γ / 2 ≤ lam := by
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ one_le_two
    have hr1 : 1 ≤ ((2 : ℝ) ^ K) ^ (a - 1) := Real.one_le_rpow h2k (by linarith)
    dsimp [lam]; nlinarith
  have hpt : ∀ u, ENNReal.ofReal (Real.exp (lam * φ u)) ≤
      1 + ENNReal.ofReal (Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) *
        Real.exp (γ * ‖u‖ ^ a)) := fun u ↦ by
    by_cases hu : (2 : ℝ) ^ K ≤ ‖u‖
    · have hlam_le : lam * φ u ≤ (γ / 2) * ‖u‖ ^ a := by
        simp only [φ, hu, ite_true]
        have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
        have hpow_le : ((2 : ℝ) ^ K) ^ (a - 1) ≤ ‖u‖ ^ (a - 1) :=
          Real.rpow_le_rpow (by positivity) hu (by linarith)
        have hpow_eq : ‖u‖ ^ (a - 1) * ‖u‖ = ‖u‖ ^ a := by
          nth_rw 2 [← Real.rpow_one ‖u‖]
          rw [← Real.rpow_add hu_pos]; congr 1; ring
        calc lam * ‖u‖ = (γ / 2) * (((2 : ℝ) ^ K) ^ (a - 1) * ‖u‖) := by dsimp [lam]; ring
          _ ≤ (γ / 2) * (‖u‖ ^ (a - 1) * ‖u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hu_pos.le) (by linarith)
          _ = (γ / 2) * ‖u‖ ^ a := by rw [hpow_eq]
      have hcut_u : Real.exp ((γ / 2) * ‖u‖ ^ a) ≤
          Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) * Real.exp (γ * ‖u‖ ^ a) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hr_le : ((2 : ℝ) ^ K) ^ a ≤ ‖u‖ ^ a :=
          Real.rpow_le_rpow (by positivity) hu (zero_le_one.trans ha.le)
        nlinarith [hγ, hr_le]
      exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 hlam_le).trans hcut_u)).trans le_add_self
    · simp [φ, hu]
  have hmgf : ∫⁻ u, ENNReal.ofReal (Real.exp (lam * φ u)) ∂P ≤
      ENNReal.ofReal (Real.exp (A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a))) := by
    calc ∫⁻ u, ENNReal.ofReal (Real.exp (lam * φ u)) ∂P
        ≤ ∫⁻ u, (1 + ENNReal.ofReal (Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) *
            Real.exp (γ * ‖u‖ ^ a))) ∂P := lintegral_mono hpt
      _ = 1 + ∫⁻ u, ENNReal.ofReal (Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) *
            Real.exp (γ * ‖u‖ ^ a)) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ = 1 + ENNReal.ofReal (Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)) *
            ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P := by
          congr 1
          simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const a))))
      _ ≤ 1 + ENNReal.ofReal (Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)) * ENNReal.ofReal A :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlight zero_le)
      _ = ENNReal.ofReal (1 + A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity), mul_comm A]
      _ ≤ ENNReal.ofReal (Real.exp (A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a))) :=
          ENNReal.ofReal_le_ofReal ((add_comm 1 _).trans_le (Real.add_one_le_exp _))
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  let t : ℝ := x / (16 * Real.sqrt d)
  have hsub : {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
        x / 8 ≤ 2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i))} =
      {ξ : Fin N → EuclideanSpace ℝ (Fin d) | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} := by
    ext ξ; dsimp [t]
    constructor <;> intro h
    · rw [div_le_iff₀ (by positivity)]; linarith
    · have h2 : t * (2 * Real.sqrt d) = x / 8 := by dsimp [t]; field_simp [hd_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * Real.sqrt d)]
  rw [show {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
      x / 8 ≤ 2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)} =
      {ξ | t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ξ i)} from hsub]
  refine (fgPiMeanTailLeExp P hφ_meas hlam0 hmgf N hN t).trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_))
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlam_t : (γ / 2) * t ≤ lam * t :=
    mul_le_mul_of_nonneg_right hlam_ge (by dsimp [t]; positivity)
  have hgam_t : (γ / 2) * t = (γ / (32 * Real.sqrt d)) * x := by
    dsimp [t]; field_simp [hd_pos.ne']; ring
  have hcalc : -lam * (N : ℝ) * t + (N : ℝ) * (A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)) =
      (N : ℝ) * (-(lam * t) + A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)) := by ring
  rw [hcalc]
  have hgam_half : γ / (32 * Real.sqrt d) * x = 2 * ((γ / (64 * Real.sqrt d)) * x) := by ring
  have hstep : -(lam * t) + A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) ≤
      -(γ / (64 * Real.sqrt d)) * x := by linarith [hlam_t, hgam_t, hgam_half, hcut_mgf]
  calc (N : ℝ) * (-(lam * t) + A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a))
      ≤ (N : ℝ) * (-(γ / (64 * Real.sqrt d)) * x) := mul_le_mul_of_nonneg_left hstep hN0
    _ = -(γ / (64 * Real.sqrt d)) * (N : ℝ) * x := by ring

/-- Choice of outer dyadic cutoff level `K` satisfying the exponential tail and log bound. -/
theorem fgExistsCutoffScale {a γ M_cut : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hM : 1 ≤ M_cut)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ K : ℕ, M_cut * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x ∧
      (2 : ℝ) ^ K ≤ 2 * (1 + (4 / γ) * (Real.log M_cut + 1)) * Real.log (2 + 1 / x) := by
  classical
  have hex : ∃ K : ℕ, M_cut * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x := by
    have ht_exp : Tendsto (fun K : ℕ ↦ ((2 : ℝ) ^ K) ^ a) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < a)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ht_neg : Tendsto (fun K : ℕ ↦ -(γ / 4) * ((2 : ℝ) ^ K) ^ a) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) ht_exp
    have ht_zero : Tendsto (fun K : ℕ ↦ M_cut * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ht_neg).const_mul M_cut
    exact ((tendsto_order.1 ht_zero).2 x hx0).exists.imp fun _ h ↦ h.le
  let K : ℕ := Nat.find hex
  have hK : M_cut * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x := Nat.find_spec hex
  have hlog_ge : 1 ≤ Real.log (2 + 1 / x) := fgOneLeLogTwoAddInv hx0 hx1
  refine ⟨K, hK, ?_⟩
  rcases hK_eq : K with _ | K'
  · have hM_nn : 0 ≤ Real.log M_cut := Real.log_nonneg hM
    have h4g_nn : 0 ≤ (4 / γ) * (Real.log M_cut + 1) := by positivity
    simp only [pow_zero]
    have h1 : 1 ≤ 2 * (1 + (4 / γ) * (Real.log M_cut + 1)) := by linarith
    nlinarith [hlog_ge]
  · have hlt : K' < Nat.find hex := by dsimp only [K] at hK_eq; omega
    have hK'_gt : x < M_cut * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K') ^ a) :=
      not_le.1 (Nat.find_min hex hlt)
    have hdiv_lt : x / M_cut < Real.exp (-(γ / 4) * ((2 : ℝ) ^ K') ^ a) :=
      (div_lt_iff₀ (zero_lt_one.trans_le hM)).2 (by linarith)
    have hlog_lt : Real.log (x / M_cut) < -(γ / 4) * ((2 : ℝ) ^ K') ^ a := by
      calc Real.log (x / M_cut)
          < Real.log (Real.exp (-(γ / 4) * ((2 : ℝ) ^ K') ^ a)) :=
            Real.log_lt_log (div_pos hx0 (zero_lt_one.trans_le hM)) hdiv_lt
        _ = -(γ / 4) * ((2 : ℝ) ^ K') ^ a := Real.log_exp _
    have hneg_log : Real.log (M_cut / x) = -Real.log (x / M_cut) := by
      rw [← Real.log_inv, inv_div]
    have hpow_lt : ((2 : ℝ) ^ K') ^ a < (4 / γ) * Real.log (M_cut / x) := by
      have hneg_lt : (γ / 4) * ((2 : ℝ) ^ K') ^ a < Real.log (M_cut / x) := by
        linarith [hlog_lt, hneg_log]
      calc ((2 : ℝ) ^ K') ^ a
          = (4 / γ) * ((γ / 4) * ((2 : ℝ) ^ K') ^ a) := by field_simp [hγ.ne']
        _ < (4 / γ) * Real.log (M_cut / x) := mul_lt_mul_of_pos_left hneg_lt (by positivity)
    have hlog_bound : Real.log (M_cut / x) ≤ (Real.log M_cut + 1) * Real.log (2 + 1 / x) := by
      have heq : M_cut / x = M_cut * (1 / x) := div_eq_mul_one_div M_cut x
      rw [heq, Real.log_mul (zero_lt_one.trans_le hM).ne' (by positivity)]
      have h1x : Real.log (1 / x) ≤ Real.log (2 + 1 / x) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith [Real.log_nonneg hM, hlog_ge]
    have h2K'_le_pow : (2 : ℝ) ^ K' ≤ ((2 : ℝ) ^ K') ^ a :=
      Real.self_le_rpow_of_one_le (one_le_pow₀ one_le_two) ha.le
    calc (2 : ℝ) ^ (K' + 1) = 2 * (2 : ℝ) ^ K' := by rw [pow_succ']
      _ ≤ 2 * ((2 : ℝ) ^ K') ^ a := by linarith
      _ ≤ 2 * ((4 / γ) * Real.log (M_cut / x)) := by linarith [hpow_lt]
      _ ≤ 2 * ((4 / γ) * ((Real.log M_cut + 1) * Real.log (2 + 1 / x))) := by gcongr
      _ ≤ 2 * (1 + (4 / γ) * (Real.log M_cut + 1)) * Real.log (2 + 1 / x) := by
          have : 0 ≤ Real.log (2 + 1 / x) := zero_le_one.trans hlog_ge
          nlinarith

/-- Finite inverse-square budget weights sum strictly below `1`. -/
theorem fgInnerBudgetAlphaSumLtOne (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ (-2 : ℝ))) < 1 := by
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ (-2 : ℝ))) ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
        have hstep : (((n + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) ≤
            1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          rw [show (((n + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) =
              1 / (((n : ℝ) + 2) * ((n : ℝ) + 2)) by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]; push_cast; ring]
          rw [show 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by
            push_cast; field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
  have hK := hsum K
  have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  rw [← Finset.mul_sum]
  linarith

end AnnulusAndOuter

end PaperLib.MeasureTheory
