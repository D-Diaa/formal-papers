module

public import PaperLib.Probability.MarkovProcess.JumpChain
public import PaperLib.Probability.MarkovProcess.JumpPathMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dyson Expansion and Endpoint-Conditioned Path Measure for Finite-State CTMCs

Proves the Dyson series marginalization identity for finite-state continuous-time Markov chains
(CTMCs): the length-stratified path masses `ProbabilityTheory.ctmcLengthMass Q T x y m` sum to the
matrix exponential transition probability `NormedSpace.exp (T • Q) x y`. From this identity, proves
global integrability of `ProbabilityTheory.ctmcPathDensity Q T x y` against
`ProbabilityTheory.ctmcPathRefMeasure S`, exact path-integral marginalization
`ProbabilityTheory.integral_ctmcPathDensity_eq_exp_smul`, strict positivity criteria for transition
probabilities, and normalization of the endpoint-conditioned Markov bridge law
`ProbabilityTheory.endpointCondPathMeasure Q T x y` into a probability measure, illustrated by a
concrete two-state witness.

All theorems are proved under standard Lean axioms.

## Main declarations

* Dyson expansion and path-integral marginalization:
  `ProbabilityTheory.hasSum_ctmcLengthMass_exp_smul`,
  `ProbabilityTheory.integrable_ctmcPathDensity`,
  `ProbabilityTheory.integral_ctmcPathDensity_eq_exp_smul`.
* Positivity of transition probabilities:
  `ProbabilityTheory.exp_smul_diag_pos`,
  `ProbabilityTheory.exp_smul_pos_of_pos_offDiag`.
* Endpoint-conditioned path probability measure:
  `ProbabilityTheory.endpointCondPathMeasure`,
  `ProbabilityTheory.endpointCondPathMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_endpointCondPathMeasure`.
* Concrete two-state witness:
  `ProbabilityTheory.ctmcLengthMass_twoStateGenerator_one_one`,
  `ProbabilityTheory.exp_smul_twoStateGenerator_one_one_pos`.
-/

public section

universe u

open MeasureTheory Finset Filter
open scoped ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Dyson Series Auxiliary Recursion and ODE Uniqueness -/

section DysonSeries

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- Recursive Duhamel Dyson terms defined on all of `ℝ` (agreeing with `ctmcLengthMass` on
`t ≥ 0`). Defining the recursion on all of `ℝ` makes every term two-sided differentiable at `0`. -/
private noncomputable def dysonTerm (Q : Matrix S S ℝ) : ℕ → ℝ → Matrix S S ℝ
  | 0, t => Matrix.diagonal fun x ↦ Real.exp (-t * Matrix.departureRate Q x)
  | m + 1, t => Matrix.of fun x y ↦
      ∫ s in (0 : ℝ)..t,
        (∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y) *
          Real.exp (-(t - s) * Matrix.departureRate Q y)

private lemma dysonTerm_eq_ctmcLengthMass (Q : Matrix S S ℝ) :
    ∀ (m : ℕ) {t : ℝ}, 0 ≤ t → ∀ x y : S, dysonTerm Q m t x y = ctmcLengthMass Q t x y m
  | 0, t, _, x, y => by
    rw [dysonTerm, ctmcLengthMass_zero, Matrix.diagonal_apply]
  | m + 1, t, ht, x, y => by
    rw [dysonTerm, Matrix.of_apply, ctmcLengthMass_succ Q ht x y m]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dysonTerm_eq_ctmcLengthMass Q m hs.1 x u]

private lemma dysonTerm_succ_eq_mul_integral (Q : Matrix S S ℝ) (m : ℕ) (t : ℝ) (x y : S) :
    dysonTerm Q (m + 1) t x y =
      Real.exp (-t * Matrix.departureRate Q y) *
        ∫ s in (0 : ℝ)..t,
          (∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y) *
            Real.exp (s * Matrix.departureRate Q y) := by
  rw [dysonTerm, Matrix.of_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Real.exp (-(t - s) * Matrix.departureRate Q y) =
      Real.exp (-t * Matrix.departureRate Q y) * Real.exp (s * Matrix.departureRate Q y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma continuous_dysonTerm (Q : Matrix S S ℝ) :
    ∀ (m : ℕ) (x y : S), Continuous fun t : ℝ ↦ dysonTerm Q m t x y
  | 0, x, y => by
    simp only [dysonTerm, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      exact Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    · simp only [hxy, ↓reduceIte]
      exact continuous_const
  | m + 1, x, y => by
    have hfun : (fun t : ℝ ↦ dysonTerm Q (m + 1) t x y) =
        fun t ↦ Real.exp (-t * Matrix.departureRate Q y) *
          ∫ s in (0 : ℝ)..t,
            (∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y) *
              Real.exp (s * Matrix.departureRate Q y) :=
      funext fun t ↦ dysonTerm_succ_eq_mul_integral Q m t x y
    rw [hfun]
    have hinner : Continuous fun s : ℝ ↦
        (∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y) *
          Real.exp (s * Matrix.departureRate Q y) :=
      (continuous_finsetSum _ fun u _ ↦
        (continuous_dysonTerm Q m x u).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hinner.intervalIntegrable a b) 0)

private lemma dysonTerm_zero_at_zero (Q : Matrix S S ℝ) (x y : S) :
    dysonTerm Q 0 0 x y = (1 : Matrix S S ℝ) x y := by
  simp [dysonTerm, Matrix.diagonal_apply, Matrix.one_apply]

private lemma dysonTerm_succ_at_zero (Q : Matrix S S ℝ) (m : ℕ) (x y : S) :
    dysonTerm Q (m + 1) 0 x y = 0 := by
  simp [dysonTerm]

private lemma hasDerivAt_dysonTerm_zero {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t : ℝ) (x y : S) :
    HasDerivAt (fun u : ℝ ↦ dysonTerm Q 0 u x y) (dysonTerm Q 0 t x y * Q y y) t := by
  simp only [dysonTerm, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * Matrix.departureRate Q x)
        (-Matrix.departureRate Q x) t := by
      simpa using (hasDerivAt_id t).neg.mul_const (Matrix.departureRate Q x)
    exact h1.exp.congr_deriv (by rw [hQ.departureRate_eq_neg_diag x, neg_neg])
  · simp only [hxy, ↓reduceIte, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)

private lemma hasDerivAt_dysonTerm_succ {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (m : ℕ) (t : ℝ) (x y : S) :
    HasDerivAt (fun u : ℝ ↦ dysonTerm Q (m + 1) u x y)
      ((∑ u ∈ Finset.univ.erase y, dysonTerm Q m t x u * Q u y) +
        dysonTerm Q (m + 1) t x y * Q y y) t := by
  have hfun : (fun u : ℝ ↦ dysonTerm Q (m + 1) u x y) =
      fun u ↦ Real.exp (-u * Matrix.departureRate Q y) *
        ∫ s in (0 : ℝ)..u,
          (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
            Real.exp (s * Matrix.departureRate Q y) :=
    funext fun u ↦ dysonTerm_succ_eq_mul_integral Q m u x y
  rw [hfun]
  have hinner : Continuous fun s : ℝ ↦
      (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
        Real.exp (s * Matrix.departureRate Q y) :=
    (continuous_finsetSum _ fun z _ ↦
      (continuous_dysonTerm Q m x z).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * Matrix.departureRate Q y))
      (Real.exp (-t * Matrix.departureRate Q y) * Q y y) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * Matrix.departureRate Q y)
        (-Matrix.departureRate Q y) t := by
      simpa using (hasDerivAt_id t).neg.mul_const (Matrix.departureRate Q y)
    exact h1.exp.congr_deriv (by rw [hQ.departureRate_eq_neg_diag y, neg_neg])
  have hd_int : HasDerivAt
      (fun u ↦ ∫ s in (0 : ℝ)..u,
        (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
          Real.exp (s * Matrix.departureRate Q y))
      ((∑ z ∈ Finset.univ.erase y, dysonTerm Q m t x z * Q z y) *
        Real.exp (t * Matrix.departureRate Q y)) t :=
    intervalIntegral.integral_hasDerivAt_right (hinner.intervalIntegrable 0 t)
      (hinner.stronglyMeasurableAtFilter volume (𝓝 t)) hinner.continuousAt
  have hprod := hd_exp.mul hd_int
  have hsimp :
      Real.exp (-t * Matrix.departureRate Q y) * Q y y *
          (∫ s in (0 : ℝ)..t,
            (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
              Real.exp (s * Matrix.departureRate Q y)) +
        Real.exp (-t * Matrix.departureRate Q y) *
          ((∑ z ∈ Finset.univ.erase y, dysonTerm Q m t x z * Q z y) *
            Real.exp (t * Matrix.departureRate Q y)) =
      (∑ z ∈ Finset.univ.erase y, dysonTerm Q m t x z * Q z y) +
        dysonTerm Q (m + 1) t x y * Q y y := by
    rw [dysonTerm_succ_eq_mul_integral Q m t x y]
    have hcancel : Real.exp (-t * Matrix.departureRate Q y) *
        Real.exp (t * Matrix.departureRate Q y) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-t * Matrix.departureRate Q y) * Q y y *
            (∫ s in (0 : ℝ)..t,
              (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
                Real.exp (s * Matrix.departureRate Q y)) +
          Real.exp (-t * Matrix.departureRate Q y) *
            ((∑ z ∈ Finset.univ.erase y, dysonTerm Q m t x z * Q z y) *
              Real.exp (t * Matrix.departureRate Q y))
        = (Real.exp (-t * Matrix.departureRate Q y) * Real.exp (t * Matrix.departureRate Q y)) *
            (∑ z ∈ Finset.univ.erase y, dysonTerm Q m t x z * Q z y) +
          (Real.exp (-t * Matrix.departureRate Q y) *
            ∫ s in (0 : ℝ)..t,
              (∑ z ∈ Finset.univ.erase y, dysonTerm Q m s x z * Q z y) *
                Real.exp (s * Matrix.departureRate Q y)) * Q y y := by ring
      _ = _ := by rw [hcancel, one_mul]
  rwa [hsimp] at hprod

private lemma abs_dysonTerm_le (Q : Matrix S S ℝ) {R : ℝ} (hR : 0 ≤ R) :
    let D := ∑ i : S, |Matrix.departureRate Q i|
    let MQ := ∑ a : S, ∑ b : S, |Q a b|
    let E := Real.exp (R * D)
    let C := E * MQ
    ∀ (m : ℕ) {t : ℝ}, |t| ≤ R → ∀ x y : S,
      |dysonTerm Q m t x y| ≤ E * (C * |t|) ^ m / (m.factorial : ℝ) := by
  intro D MQ E C m
  have hMQ : 0 ≤ MQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 ≤ C := mul_nonneg hE.le hMQ
  induction m with
  | zero =>
    intro t ht x y
    simp only [dysonTerm, Matrix.diagonal_apply, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hdy : |Matrix.departureRate Q x| ≤ D :=
        Finset.single_le_sum (f := fun i : S ↦ |Matrix.departureRate Q i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
      calc -t * Matrix.departureRate Q x
          ≤ |-t * Matrix.departureRate Q x| := le_abs_self _
        _ = |t| * |Matrix.departureRate Q x| := by rw [abs_mul, abs_neg]
        _ ≤ R * D := mul_le_mul ht hdy (abs_nonneg _) hR
    · simp only [hxy, ↓reduceIte, abs_zero]
      exact hE.le
  | succ m hm =>
    intro t ht x y
    rw [dysonTerm, Matrix.of_apply]
    have hbd_integrand : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖(∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y) *
          Real.exp (-(t - s) * Matrix.departureRate Q y)‖ ≤
          E * C * (C * |s|) ^ m / (m.factorial : ℝ) := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIoc_of_le h0t] at hs
          rw [abs_of_pos hs.1, abs_of_nonneg h0t]
          exact hs.2
        · rw [Set.uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]
          linarith [hs.1]
      have hts_abs : |t - s| ≤ R := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIoc_of_le h0t] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hs.1, abs_of_nonneg h0t]
        · rw [Set.uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
          linarith [hs.2, abs_of_nonpos ht0]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(t - s) * Matrix.departureRate Q y) ≤ E := by
        refine Real.exp_le_exp.mpr ?_
        have hdy : |Matrix.departureRate Q y| ≤ D :=
          Finset.single_le_sum (f := fun i : S ↦ |Matrix.departureRate Q i|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
        calc -(t - s) * Matrix.departureRate Q y
            ≤ |-(t - s) * Matrix.departureRate Q y| := le_abs_self _
          _ = |t - s| * |Matrix.departureRate Q y| := by rw [abs_mul, abs_neg]
          _ ≤ R * D := mul_le_mul hts_abs hdy (abs_nonneg _) hR
      have hsum_le : |∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y| ≤
          (E * (C * |s|) ^ m / (m.factorial : ℝ)) * MQ := by
        calc |∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y|
            ≤ ∑ u ∈ Finset.univ.erase y, |dysonTerm Q m s x u| * |Q u y| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ u ∈ Finset.univ.erase y,
                (E * (C * |s|) ^ m / (m.factorial : ℝ)) * |Q u y| :=
              Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_right (hm (hs_abs.trans ht) x u) (abs_nonneg _)
          _ = (E * (C * |s|) ^ m / (m.factorial : ℝ)) * ∑ u ∈ Finset.univ.erase y, |Q u y| :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (E * (C * |s|) ^ m / (m.factorial : ℝ)) * MQ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcol : ∑ u ∈ Finset.univ.erase y, |Q u y| ≤ ∑ u : S, |Q u y| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset y Finset.univ)
                  fun _ _ _ ↦ abs_nonneg _
              refine hcol.trans ?_
              exact Finset.sum_le_sum fun u _ ↦
                Finset.single_le_sum (f := fun b : S ↦ |Q u b|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
      calc |∑ u ∈ Finset.univ.erase y, dysonTerm Q m s x u * Q u y| *
            Real.exp (-(t - s) * Matrix.departureRate Q y)
          ≤ ((E * (C * |s|) ^ m / (m.factorial : ℝ)) * MQ) * E :=
            mul_le_mul hsum_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = E * C * (C * |s|) ^ m / (m.factorial : ℝ) := by
            dsimp only [C]; ring
    have hint_g : IntervalIntegrable
        (fun s ↦ E * C * (C * |s|) ^ m / (m.factorial : ℝ)) volume 0 t :=
      ((continuous_const.mul ((continuous_const.mul continuous_abs).pow m)).div_const _
        ).intervalIntegrable 0 t
    have heval : |∫ s in (0 : ℝ)..t, E * C * (C * |s|) ^ m / (m.factorial : ℝ)| =
        E * (C * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hfactor : ∀ s : ℝ,
          E * C * (C * |s|) ^ m / (m.factorial : ℝ) =
            (E * C ^ (m + 1) / (m.factorial : ℝ)) * |s| ^ m := fun s ↦ by
        rw [mul_pow]; ring
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ E * C ^ (m + 1) / (m.factorial : ℝ))]
      have habs_pow : |∫ s in (0 : ℝ)..t, |s| ^ m| = |t| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        rcases le_total 0 t with h0t | ht0
        · have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t, |s| ^ m = s ^ m := fun s hs ↦ by
            rw [Set.uIcc_of_le h0t] at hs
            rw [abs_of_nonneg hs.1]
          rw [intervalIntegral.integral_congr hcongr, integral_pow, zero_pow (Nat.succ_ne_zero m),
            sub_zero, abs_of_nonneg (by positivity), abs_of_nonneg h0t]
          push_cast
          rfl
        · have hnt : 0 ≤ -t := neg_nonneg.mpr ht0
          have hcongr : ∀ s ∈ Set.uIcc t (0 : ℝ), |s| ^ m = (-s) ^ m := fun s hs ↦ by
            rw [Set.uIcc_of_le ht0] at hs
            rw [abs_of_nonpos hs.2]
          rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_comp_neg (fun s ↦ s ^ m), neg_zero, integral_pow,
            zero_pow (Nat.succ_ne_zero m), sub_zero, abs_of_nonpos ht0,
            abs_of_nonneg (by positivity)]
          push_cast
          rfl
      rw [habs_pow, mul_pow]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac_ne, hm1_ne]
      dsimp only [C]
      ring
    rcases le_total 0 t with h0t | ht0
    · have hnorm' := intervalIntegral.norm_integral_le_of_norm_le h0t
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le h0t] at hbd_integrand
          exact hbd_integrand s hs)
        hint_g
      rw [Real.norm_eq_abs] at hnorm'
      have hpos_int : 0 ≤ ∫ s in (0 : ℝ)..t, E * C * (C * |s|) ^ m / (m.factorial : ℝ) :=
        intervalIntegral.integral_nonneg h0t fun s _ ↦ by positivity
      rw [abs_of_nonneg hpos_int] at heval
      exact hnorm'.trans_eq heval
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hnorm' := intervalIntegral.norm_integral_le_of_norm_le ht0
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hs' : s ∈ Set.uIoc (0 : ℝ) t := by
            rw [Set.uIoc_of_ge ht0]
            exact hs
          exact hbd_integrand s hs')
        hint_g.symm
      rw [Real.norm_eq_abs] at hnorm'
      have hpos_int : 0 ≤ ∫ s in t..(0 : ℝ), E * C * (C * |s|) ^ m / (m.factorial : ℝ) :=
        intervalIntegral.integral_nonneg ht0 fun s _ ↦ by positivity
      rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hpos_int] at heval
      exact hnorm'.trans_eq heval

/-! ### 2. Dyson Expansion, Path-Integral Marginalization, and Positivity -/

/-- **Main Dyson / path-integral marginalization theorem**: for any finite-state Markov generator
`Q` and `0 ≤ T`, the length-stratified jump-path masses sum to the transition semigroup entry
`NormedSpace.exp (T • Q) x y`. -/
theorem hasSum_ctmcLengthMass_exp_smul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    HasSum (fun m : ℕ ↦ ctmcLengthMass Q T x y m) (NormedSpace.exp (T • Q) x y) := by
  let R : ℝ := T + 1
  have hR : 0 < R := by linarith
  let D : ℝ := ∑ i : S, |Matrix.departureRate Q i|
  let MQ : ℝ := ∑ a : S, ∑ b : S, |Q a b|
  let E : ℝ := Real.exp (R * D)
  let C : ℝ := E * MQ
  have hMQ : 0 ≤ MQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 ≤ C := mul_nonneg hE.le hMQ
  let u : ℕ → ℝ := fun m ↦ E * (C * R) ^ m / (m.factorial : ℝ)
  have hu_sum : Summable u := by
    simpa [u, mul_div_assoc] using (Real.summable_pow_div_factorial (C * R)).mul_left E
  have hbound : ∀ (m : ℕ) {t : ℝ}, |t| ≤ R → ∀ a b : S, |dysonTerm Q m t a b| ≤ u m := by
    intro m t ht a b
    refine (abs_dysonTerm_le Q hR.le m ht a b).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hC (abs_nonneg t))
          (mul_le_mul_of_nonneg_left ht hC) m) hE.le)
      (Nat.cast_nonneg _)
  have hsum_dyson : ∀ {t : ℝ}, |t| ≤ R → ∀ a b : S,
      Summable fun m : ℕ ↦ dysonTerm Q m t a b := fun ht a b ↦
    Summable.of_norm_bounded hu_sum fun m ↦ by
      rw [Real.norm_eq_abs]; exact hbound m ht a b
  let M : ℝ → Matrix S S ℝ := fun t ↦ Matrix.of fun a b ↦ ∑' m : ℕ, dysonTerm Q m t a b
  have hM_deriv : ∀ {t : ℝ}, |t| < R → ∀ a b : S,
      HasDerivAt (fun s ↦ M s a b) ((M t * Q) a b) t := by
    intro t ht a b
    let g' : ℕ → ℝ → ℝ := fun m s ↦
      match m with
      | 0 => dysonTerm Q 0 s a b * Q b b
      | k + 1 => (∑ z ∈ Finset.univ.erase b, dysonTerm Q k s a z * Q z b) +
          dysonTerm Q (k + 1) s a b * Q b b
    let v : ℕ → ℝ := fun m ↦
      match m with
      | 0 => u 0 * |Q b b|
      | k + 1 => u k * MQ + u (k + 1) * |Q b b|
    have hv_sum : Summable v := by
      rw [← summable_nat_add_iff 1]
      exact (hu_sum.mul_right MQ).add ((hu_sum.comp_injective Nat.succ_injective).mul_right _)
    have hg_deriv : ∀ (m : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) R →
        HasDerivAt (fun r ↦ dysonTerm Q m r a b) (g' m s) s := by
      intro m s _
      cases m with
      | zero => exact hasDerivAt_dysonTerm_zero hQ s a b
      | succ k => exact hasDerivAt_dysonTerm_succ hQ k s a b
    have hg'_bd : ∀ (m : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) R → ‖g' m s‖ ≤ v m := by
      intro m s hs
      have hsR : |s| ≤ R := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
      rw [Real.norm_eq_abs]
      cases m with
      | zero =>
        simp only [g', v, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound 0 hsR a b) (abs_nonneg _)
      | succ k =>
        simp only [g', v]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · calc |∑ z ∈ Finset.univ.erase b, dysonTerm Q k s a z * Q z b|
              ≤ ∑ z ∈ Finset.univ.erase b, |dysonTerm Q k s a z| * |Q z b| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
            _ ≤ ∑ z ∈ Finset.univ.erase b, u k * |Q z b| :=
                Finset.sum_le_sum fun z _ ↦
                  mul_le_mul_of_nonneg_right (hbound k hsR a z) (abs_nonneg _)
            _ = u k * ∑ z ∈ Finset.univ.erase b, |Q z b| := (Finset.mul_sum _ _ _).symm
            _ ≤ u k * MQ := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hcol : ∑ z ∈ Finset.univ.erase b, |Q z b| ≤ ∑ z : S, |Q z b| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset b Finset.univ)
                    fun _ _ _ ↦ abs_nonneg _
                exact hcol.trans (Finset.sum_le_sum fun z _ ↦
                  Finset.single_le_sum (f := fun c : S ↦ |Q z c|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hbound (k + 1) hsR a b) (abs_nonneg _)
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self hR
    have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hd_tsum := hasDerivAt_tsum_of_isPreconnected hv_sum Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg'_bd h0_mem
      (hsum_dyson (by simp [hR.le]) a b) ht_mem
    have htsum_eq : ∑' m : ℕ, g' m t = (M t * Q) a b := by
      have htsum_g' : Summable fun m : ℕ ↦ g' m t :=
        Summable.of_norm_bounded hv_sum fun m ↦ hg'_bd m t ht_mem
      rw [htsum_g'.tsum_eq_zero_add]
      have hsum_left : Summable fun k : ℕ ↦
          ∑ z ∈ Finset.univ.erase b, dysonTerm Q k t a z * Q z b :=
        summable_sum fun z _ ↦ (hsum_dyson ht.le a z).mul_right (Q z b)
      have hsum_right : Summable fun k : ℕ ↦ dysonTerm Q (k + 1) t a b * Q b b :=
        ((hsum_dyson ht.le a b).comp_injective Nat.succ_injective).mul_right (Q b b)
      simp only [g']
      rw [hsum_left.tsum_add hsum_right,
        Summable.tsum_finsetSum (fun z _ ↦ (hsum_dyson ht.le a z).mul_right (Q z b))]
      have hdiag_recombine :
          dysonTerm Q 0 t a b * Q b b + ∑' k : ℕ, dysonTerm Q (k + 1) t a b * Q b b =
            (∑' m : ℕ, dysonTerm Q m t a b) * Q b b := by
        rw [← ((hsum_dyson ht.le a b).mul_right (Q b b)).tsum_eq_zero_add, tsum_mul_right]
      have hoff_eq :
          ∑ z ∈ Finset.univ.erase b, (∑' k : ℕ, dysonTerm Q k t a z * Q z b) =
            ∑ z ∈ Finset.univ.erase b, (∑' k : ℕ, dysonTerm Q k t a z) * Q z b :=
        Finset.sum_congr rfl fun z _ ↦ tsum_mul_right
      rw [hoff_eq]
      calc dysonTerm Q 0 t a b * Q b b +
            ((∑ z ∈ Finset.univ.erase b, (∑' k : ℕ, dysonTerm Q k t a z) * Q z b) +
              ∑' k : ℕ, dysonTerm Q (k + 1) t a b * Q b b)
          = (∑ z ∈ Finset.univ.erase b, (∑' k : ℕ, dysonTerm Q k t a z) * Q z b) +
            (dysonTerm Q 0 t a b * Q b b +
              ∑' k : ℕ, dysonTerm Q (k + 1) t a b * Q b b) := by ring
        _ = (∑ z ∈ Finset.univ.erase b, (∑' k : ℕ, dysonTerm Q k t a z) * Q z b) +
            (∑' m : ℕ, dysonTerm Q m t a b) * Q b b := by rw [hdiag_recombine]
        _ = ∑ z : S, M t a z * Q z b := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
            simp [M]
        _ = (M t * Q) a b := (Matrix.mul_apply (M := M t) (N := Q) (i := a) (k := b)).symm
    simpa [M, htsum_eq] using hd_tsum
  have hE_deriv : ∀ (t : ℝ) (z b : S),
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • Q) z b)
        (-(Q * NormedSpace.exp ((-t) • Q)) z b) t := by
    intro t z b
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) z)
        ((Q * NormedSpace.exp ((-t) • Q)) z) (-t) :=
      (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_left Q (-t))) z
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) z b)
        ((Q * NormedSpace.exp ((-t) • Q)) z b) (-t) :=
      (hasDerivAt_pi.mp h1) b
    simpa [Function.comp_def] using h2.comp t (hasDerivAt_neg t)
  have hG_deriv : ∀ {t : ℝ}, |t| < R → ∀ a b : S,
      HasDerivAt (fun s : ℝ ↦ (M s * NormedSpace.exp ((-s) • Q)) a b) 0 t := by
    intro t ht a b
    have hfun : (fun s : ℝ ↦ (M s * NormedSpace.exp ((-s) • Q)) a b) =
        fun s ↦ ∑ z : S, M s a z * NormedSpace.exp ((-s) • Q) z b :=
      funext fun s ↦ Matrix.mul_apply (M := M s) (N := NormedSpace.exp ((-s) • Q)) (i := a) (k := b)
    rw [hfun]
    have hsum_d := HasDerivAt.fun_sum fun z (_ : z ∈ (Finset.univ : Finset S)) ↦
      (hM_deriv ht a z).mul (hE_deriv t z b)
    have hzero : (∑ z : S,
        ((M t * Q) a z * NormedSpace.exp ((-t) • Q) z b +
          M t a z * -(Q * NormedSpace.exp ((-t) • Q)) z b)) = 0 := by
      simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Matrix.mul_apply, Matrix.mul_assoc, add_neg_cancel]
    rwa [hzero] at hsum_d
  have hG_const : ∀ a b : S,
      (M T * NormedSpace.exp ((-T) • Q)) a b = (M 0 * NormedSpace.exp ((0 : ℝ) • Q)) a b := by
    intro a b
    have hT_mem : T ∈ Metric.ball (0 : ℝ) R := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hT, R]
      linarith
    have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected
      (fun s hs ↦ (hG_deriv (by simpa [Metric.mem_ball, Real.dist_eq] using hs) a
        b).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hG_deriv (by simpa [Metric.mem_ball, Real.dist_eq] using hs) a b).deriv)
      hT_mem (Metric.mem_ball_self hR)
    simpa using hconst
  have hM0 : M 0 = 1 := by
    ext a b
    simp only [M, Matrix.of_apply]
    rw [tsum_eq_single 0]
    · exact dysonTerm_zero_at_zero Q a b
    · intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact dysonTerm_succ_at_zero Q j a b
  have hMT_mul : M T * NormedSpace.exp ((-T) • Q) = 1 := by
    ext a b
    rw [hG_const a b, hM0, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hMT : M T = NormedSpace.exp (T • Q) := by
    calc M T = M T * (NormedSpace.exp ((-T) • Q) * NormedSpace.exp (T • Q)) := by
          rw [← Matrix.exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
            Matrix.mul_one]
      _ = (M T * NormedSpace.exp ((-T) • Q)) * NormedSpace.exp (T • Q) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = NormedSpace.exp (T • Q) := by rw [hMT_mul, Matrix.one_mul]
  have hhas : HasSum (fun m : ℕ ↦ dysonTerm Q m T x y) (M T x y) :=
    (hsum_dyson (by rw [abs_of_nonneg hT]; linarith) x y).hasSum
  rw [hMT] at hhas
  exact hhas.congr_fun fun m ↦ (dysonTerm_eq_ctmcLengthMass Q m hT x y).symm

private lemma lintegral_ctmcPathDensity_eq_ofReal_exp_smul
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    ∫⁻ P, ENNReal.ofReal (ctmcPathDensity Q T x y P) ∂(ctmcPathRefMeasure S) =
      ENNReal.ofReal (NormedSpace.exp (T • Q) x y) := by
  have hmeas : Measurable fun P : CTMCJumpPath S ↦ ENNReal.ofReal (ctmcPathDensity Q T x y P) :=
    ENNReal.measurable_ofReal.comp (measurable_ctmcPathDensity Q T x y)
  rw [lintegral_ctmcPathRefMeasure hmeas]
  have hterm : ∀ m : ℕ,
      (∑ z : Fin m → S, ∫⁻ t, ENNReal.ofReal (ctmcPathDensity Q T x y ⟨m, t, z⟩)) =
        ENNReal.ofReal (ctmcLengthMass Q T x y m) := by
    intro m
    have hz_eq : ∀ z : Fin m → S,
        (∫⁻ t, ENNReal.ofReal (ctmcPathDensity Q T x y ⟨m, t, z⟩)) =
          ENNReal.ofReal (∫ t in orderedTimeSimplex T m, ctmcPathDensity Q T x y ⟨m, t, z⟩) := by
      intro z
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ctmcPathDensity_slice Q T x y m z)
        (Filter.Eventually.of_forall fun t ↦ ctmcPathDensity_nonneg hQ T x y ⟨m, t, z⟩)]
      congr 1
      rw [← integral_indicator (measurableSet_orderedTimeSimplex T m)]
      congr 1
      ext t
      by_cases ht : t ∈ orderedTimeSimplex T m
      · simp [ht]
      · simp only [Set.indicator_of_notMem ht]
        exact ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex Q T x y ht z
    simp_rw [hz_eq]
    rw [ctmcLengthMass_def, ENNReal.ofReal_sum_of_nonneg]
    intro z _
    exact setIntegral_nonneg (measurableSet_orderedTimeSimplex T m) fun t _ ↦
      ctmcPathDensity_nonneg hQ T x y ⟨m, t, z⟩
  simp_rw [hterm]
  have hhas := hasSum_ctmcLengthMass_exp_smul hQ hT x y
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ ctmcLengthMass_nonneg hQ T x y m) hhas.summable,
    hhas.tsum_eq]

/-- For a Markov generator `Q` and `0 ≤ T`, the path density `ctmcPathDensity Q T x y` is
integrable with respect to `ctmcPathRefMeasure S`. -/
theorem integrable_ctmcPathDensity [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    Integrable (ctmcPathDensity Q T x y) (ctmcPathRefMeasure S) := by
  refine ⟨(measurable_ctmcPathDensity Q T x y).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ P, ‖ctmcPathDensity Q T x y P‖ₑ ∂(ctmcPathRefMeasure S)) =
      ∫⁻ P, ENNReal.ofReal (ctmcPathDensity Q T x y P) ∂(ctmcPathRefMeasure S) := by
    refine lintegral_congr fun P ↦ ?_
    rw [Real.eNorm_eq_ofReal (ctmcPathDensity_nonneg hQ T x y P)]
  rw [heq, lintegral_ctmcPathDensity_eq_ofReal_exp_smul hQ hT x y]
  exact ENNReal.ofReal_lt_top

/-- **Path-integral marginalization**: integrating `ctmcPathDensity Q T x y` over all jump paths
against `ctmcPathRefMeasure S` recovers the transition probability `NormedSpace.exp (T • Q) x y`. -/
theorem integral_ctmcPathDensity_eq_exp_smul [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    ∫ P, ctmcPathDensity Q T x y P ∂(ctmcPathRefMeasure S) =
      NormedSpace.exp (T • Q) x y := by
  have hint := integrable_ctmcPathDensity hQ hT x y
  have hnn : 0 ≤ᵐ[ctmcPathRefMeasure S] ctmcPathDensity Q T x y :=
    Filter.Eventually.of_forall fun P ↦ ctmcPathDensity_nonneg hQ T x y P
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_ctmcPathDensity_eq_ofReal_exp_smul hQ hT x y] at h1
  have hI_nn : 0 ≤ ∫ P, ctmcPathDensity Q T x y P ∂(ctmcPathRefMeasure S) :=
    integral_nonneg fun P ↦ ctmcPathDensity_nonneg hQ T x y P
  have hE_nn : 0 ≤ NormedSpace.exp (T • Q) x y :=
    (Matrix.isStochasticMatrix_exp_smul hQ hT).nonneg x y
  exact (ENNReal.ofReal_eq_ofReal_iff hI_nn hE_nn).mp h1

/-- Diagonal entries of `NormedSpace.exp (T • Q)` are strictly positive for every Markov generator
`Q` and `0 ≤ T` (bounded below by the zero-jump mass). -/
theorem exp_smul_diag_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {T : ℝ} (hT : 0 ≤ T) (x : S) :
    0 < NormedSpace.exp (T • Q) x x := by
  have hhas := hasSum_ctmcLengthMass_exp_smul hQ hT x x
  have hle : ctmcLengthMass Q T x x 0 ≤ NormedSpace.exp (T • Q) x x := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.le_tsum 0 fun m _ ↦ ctmcLengthMass_nonneg hQ T x x m
  rw [ctmcLengthMass_zero] at hle
  simp only [↓reduceIte] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- If every off-diagonal entry of a Markov generator `Q` is strictly positive and `0 < T`, then
every entry of `NormedSpace.exp (T • Q)` is strictly positive. -/
theorem exp_smul_pos_of_pos_offDiag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {T : ℝ} (hT : 0 < T) (hoff : ∀ a b, a ≠ b → 0 < Q a b) (x y : S) :
    0 < NormedSpace.exp (T • Q) x y := by
  by_cases hxy : x = y
  · subst hxy
    exact exp_smul_diag_pos hQ hT.le x
  · have hhas := hasSum_ctmcLengthMass_exp_smul hQ hT.le x y
    have hle : ctmcLengthMass Q T x y 1 ≤ NormedSpace.exp (T • Q) x y := by
      rw [← hhas.tsum_eq]
      exact hhas.summable.le_tsum 1 fun m _ ↦ ctmcLengthMass_nonneg hQ T x y m
    refine lt_of_lt_of_le ?_ hle
    rw [ctmcLengthMass_one Q hT.le hxy]
    have hq : 0 < Q x y := hoff x y hxy
    split_ifs with hdeq
    · positivity
    · rcases lt_or_gt_of_ne hdeq with hlt | hgt
      · have hnum : Real.exp (-T * Matrix.departureRate Q y) -
            Real.exp (-T * Matrix.departureRate Q x) < 0 := by
          rw [sub_neg]
          exact Real.exp_lt_exp.mpr (by nlinarith)
        have hden : Matrix.departureRate Q x - Matrix.departureRate Q y < 0 := sub_neg.mpr hlt
        exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hq hnum) hden
      · have hnum : 0 < Real.exp (-T * Matrix.departureRate Q y) -
            Real.exp (-T * Matrix.departureRate Q x) := by
          rw [sub_pos]
          exact Real.exp_lt_exp.mpr (by nlinarith)
        have hden : 0 < Matrix.departureRate Q x - Matrix.departureRate Q y := sub_pos.mpr hgt
        exact div_pos (mul_pos hq hnum) hden

/-! ### 3. Endpoint-Conditioned Path Measure -/

/-- The endpoint-conditioned CTMC path measure (Markov bridge law from `x` to `y` over `[0, T]`)
defined by reweighting `ctmcPathRefMeasure S` by the normalized path density. -/
noncomputable def endpointCondPathMeasure [MeasurableSpace S] (Q : Matrix S S ℝ) (T : ℝ)
    (x y : S) : Measure (CTMCJumpPath S) :=
  (ctmcPathRefMeasure S).withDensity
    (fun P ↦ ENNReal.ofReal (ctmcPathDensity Q T x y P / NormedSpace.exp (T • Q) x y))

/-- Definitional unfolding of `endpointCondPathMeasure`. -/
theorem endpointCondPathMeasure_def [MeasurableSpace S] (Q : Matrix S S ℝ) (T : ℝ) (x y : S) :
    endpointCondPathMeasure Q T x y =
      (ctmcPathRefMeasure S).withDensity
        (fun P ↦ ENNReal.ofReal (ctmcPathDensity Q T x y P / NormedSpace.exp (T • Q) x y)) := by
  rfl

/-- When `Q` is a Markov generator, `0 ≤ T`, and `0 < NormedSpace.exp (T • Q) x y`, the
endpoint-conditioned path measure `endpointCondPathMeasure Q T x y` is a probability measure. -/
theorem isProbabilityMeasure_endpointCondPathMeasure [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {T : ℝ} (hT : 0 ≤ T) {x y : S} (hpos : 0 < NormedSpace.exp (T • Q) x y) :
    IsProbabilityMeasure (endpointCondPathMeasure Q T x y) := by
  refine ⟨?_⟩
  rw [endpointCondPathMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun P ↦ ctmcPathDensity Q T x y P / NormedSpace.exp (T • Q) x y)
      (ctmcPathRefMeasure S) :=
    (integrable_ctmcPathDensity hQ hT x y).div_const _
  have hnn : 0 ≤ᵐ[ctmcPathRefMeasure S]
      fun P ↦ ctmcPathDensity Q T x y P / NormedSpace.exp (T • Q) x y :=
    Filter.Eventually.of_forall fun P ↦
      div_nonneg (ctmcPathDensity_nonneg hQ T x y P) hpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    integral_ctmcPathDensity_eq_exp_smul hQ hT x y, div_self hpos.ne', ENNReal.ofReal_one]

end DysonSeries

/-! ### 4. Concrete Two-State Witness -/

section TwoStateWitness

/-- For the symmetric unit-rate two-state generator `Matrix.twoStateGenerator 1 1` on `Fin 2`,
the one-jump mass from `0` to `1` over `[0, 1]` equals `Real.exp (-1)`. -/
theorem ctmcLengthMass_twoStateGenerator_one_one :
    ctmcLengthMass (Matrix.twoStateGenerator 1 1) 1 0 1 1 = Real.exp (-1) := by
  rw [ctmcLengthMass_one _ zero_le_one (by decide : (0 : Fin 2) ≠ 1)]
  simp [Matrix.departureRate_twoStateGenerator, Matrix.twoStateGenerator_apply]

/-- For the symmetric unit-rate two-state generator `Matrix.twoStateGenerator 1 1` on `Fin 2`,
the transition probability `NormedSpace.exp ((1 : ℝ) • Matrix.twoStateGenerator 1 1) 0 1` is
strictly positive. -/
theorem exp_smul_twoStateGenerator_one_one_pos :
    0 < NormedSpace.exp ((1 : ℝ) • Matrix.twoStateGenerator 1 1) 0 1 := by
  refine exp_smul_pos_of_pos_offDiag
    (Matrix.isMarkovGenerator_twoStateGenerator zero_le_one zero_le_one) zero_lt_one ?_ 0 1
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Matrix.twoStateGenerator_apply]

end TwoStateWitness

end ProbabilityTheory
