module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Angelesco
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Jacobi–Piñeiro Multiple Orthogonal Polynomials and Descartes–Müntz Bounds

Develops the foundational analytic and algebraic theory of univariate Jacobi–Piñeiro multiple
orthogonal polynomials on `[0, 1]` with respect to the beta weights
`w_{α, β}(x) = x ^ α * (1 - x) ^ β` (`-1 < α j`, `-1 < β`, `α i - α j ∉ ℤ` for `i ≠ j`),
together with the general Descartes–Müntz zero-multiplicity bound on `(0, ∞)` for real power
combinations.

## Main definitions

* `PaperLib.Polynomial.jacobiPineiroWeight`: the beta weight `x ↦ x ^ α * (1 - x) ^ β`.
* `PaperLib.Polynomial.jacobiPineiroMeasure`: the Borel measure on `[0, 1]` with Lebesgue density
  `jacobiPineiroWeight α β`.
* `PaperLib.Polynomial.IsJacobiPineiroParam`: the AT-system parameter condition `-1 < β`,
  `-1 < α j`, and `α i - α j ∉ ℤ` for `i ≠ j`.
* `PaperLib.Polynomial.muntzSum`: real linear combination `t ↦ ∑ m : Fin N, d m * t ^ lam m` of
  real power functions.
* `PaperLib.Polynomial.muntzZeroMult`: order of the first nonvanishing iterated derivative of
  `muntzSum lam d` at a positive real point.

## Main results

* `PaperLib.Polynomial.integrableOn_jacobiPineiroWeight_iff`,
  `PaperLib.Polynomial.integrable_pow_jacobiPineiroMeasure`,
  `PaperLib.Polynomial.isTypeIIMultipleOrthogonal_jacobiPineiroMeasure_iff`:
  integrability characterization, moment integrability, and measure–weight orthogonality bridge.
* `PaperLib.Polynomial.sum_muntzZeroMult_le`: Descartes–Müntz Rolle zero-multiplicity bound on
  `(0, ∞)` for strictly increasing real exponents.
* `PaperLib.Polynomial.atSystem_jacobiPineiro_sum_multiplicity_Ioi_lt`,
  `PaperLib.Polynomial.atSystem_jacobiPineiro_card_roots_lt`:
  Jacobi–Piñeiro AT-system zero-counting bounds on `(0, ∞)` and `(0, 1)`.
* `PaperLib.Polynomial.exists_sign_flip_roots_Ioo_of_poly`,
  `PaperLib.Polynomial.exists_atSystem_sign_match_Ioo`:
  odd-multiplicity sign-flip root selection and AT-system sign matching on `(0, 1)`.
* `PaperLib.Polynomial.atSystem_jacobiPineiro_sign_card_ge_of_ortho`,
  `PaperLib.Polynomial.le_card_roots_filter_odd_of_ortho_jacobiPineiro`,
  `PaperLib.Polynomial.le_card_roots_Ioo_of_ortho_jacobiPineiro`,
  `PaperLib.Polynomial.eq_zero_of_ortho_jacobiPineiro`:
  root-count lower bounds and kernel triviality for Jacobi–Piñeiro orthogonality.

## References

* L. R. Piñeiro, *On simultaneous approximations for a collection of Markov functions*,
  Vestnik Moskov. Univ. Ser. I Mat. Mekh. (1987), no. 2, 67–70.
* E. M. Nikishin and V. N. Sorokin, *Rational Approximations and Orthogonality*,
  Translations of Mathematical Monographs, vol. 92, Amer. Math. Soc., 1991, Chapter 4.
  DOI: `10.1090/mmono/092`.
* W. Van Assche and E. Coussement, *Some classical multiple orthogonal polynomials*,
  J. Comput. Appl. Math. **127** (2001), 317–347. DOI: `10.1016/s0377-0427(00)00503-3`.
* A. I. Aptekarev, A. Branquinho, and W. Van Assche, *Multiple orthogonal polynomials for
  classical weights*, Trans. Amer. Math. Soc. **355** (2003), 3887–3914.
  DOI: `10.1090/s0002-9947-03-03330-0`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, Chapter 23. DOI: `10.1017/cbo9781107325982`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ENNReal Polynomial Topology

namespace PaperLib.Polynomial

/-! ### 1. Jacobi–Piñeiro weights, measures, and AT-system parameters -/

/-- The univariate Jacobi–Piñeiro weight function `w_{α, β}(x) = x ^ α * (1 - x) ^ β`. -/
@[expose]
def jacobiPineiroWeight (α β : ℝ) (x : ℝ) : ℝ :=
  x ^ α * (1 - x) ^ β

/-- Pointwise evaluation of `jacobiPineiroWeight`. -/
theorem jacobiPineiroWeight_apply (α β x : ℝ) :
    jacobiPineiroWeight α β x = x ^ α * (1 - x) ^ β := rfl

/-- The Borel measure on `[0, 1]` with Lebesgue density `jacobiPineiroWeight α β`. -/
@[expose]
def jacobiPineiroMeasure (α β : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (jacobiPineiroWeight α β x))

/-- Strict positivity of `jacobiPineiroWeight α β x` on `Set.Ioo 0 1`. -/
theorem jacobiPineiroWeight_pos {α β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < jacobiPineiroWeight α β x :=
  mul_pos (Real.rpow_pos_of_pos hx0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) β)

/-- Nonnegativity of `jacobiPineiroWeight α β x` on `Set.Icc 0 1`. -/
theorem jacobiPineiroWeight_nonneg {α β x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ jacobiPineiroWeight α β x :=
  mul_nonneg (Real.rpow_nonneg hx0 α) (Real.rpow_nonneg (sub_nonneg.mpr hx1) β)

/-- Continuity of `jacobiPineiroWeight α β` on `Set.Ioo 0 1`. -/
@[fun_prop]
theorem continuousOn_jacobiPineiroWeight (α β : ℝ) :
    ContinuousOn (jacobiPineiroWeight α β) (Set.Ioo 0 1) :=
  (continuousOn_id.rpow_const fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne').mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr hx.2).ne')

/-- The Jacobi–Piñeiro weight is integrable on `Set.Ioo 0 1` iff `-1 < α` and `-1 < β`. -/
theorem integrableOn_jacobiPineiroWeight_Ioo_iff (α β : ℝ) :
    IntegrableOn (jacobiPineiroWeight α β) (Set.Ioo 0 1) ↔ -1 < α ∧ -1 < β := by
  have heq : jacobiPineiroWeight α β =
      fun x : ℝ ↦ x ^ ((α + 1) - 1) * (1 - x) ^ ((β + 1) - 1) := by
    ext x; simp [jacobiPineiroWeight]
  rw [heq, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩

/-- The Jacobi–Piñeiro weight is integrable on `Set.Icc 0 1` iff `-1 < α` and `-1 < β`. -/
theorem integrableOn_jacobiPineiroWeight_iff (α β : ℝ) :
    IntegrableOn (jacobiPineiroWeight α β) (Set.Icc 0 1) ↔ -1 < α ∧ -1 < β := by
  rw [← integrableOn_jacobiPineiroWeight_Ioo_iff]
  exact ⟨fun h ↦ h.congr_set_ae Ioo_ae_eq_Icc, fun h ↦ h.congr_set_ae Ioo_ae_eq_Icc.symm⟩

/-- Integrability of `jacobiPineiroWeight α β` on `Set.Icc 0 1` for `-1 < α` and `-1 < β`. -/
theorem integrableOn_jacobiPineiroWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntegrableOn (jacobiPineiroWeight α β) (Set.Icc 0 1) :=
  (integrableOn_jacobiPineiroWeight_iff α β).mpr ⟨hα, hβ⟩

/-- Integrability of `P.eval x * x ^ k * jacobiPineiroWeight α β x` on `Set.Icc 0 1`
for `-1 < α` and `-1 < β`. -/
theorem integrableOn_poly_mul_jacobiPineiroWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (P : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x ↦ P.eval x * x ^ k * jacobiPineiroWeight α β x) (Set.Icc 0 1) := by
  have hbase := integrableOn_jacobiPineiroWeight hα hβ
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval x * x ^ k) (Set.Icc 0 1) :=
    (P.continuous.mul (continuous_pow k)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmul : IntegrableOn
      (fun x ↦ (P.eval x * x ^ k) * jacobiPineiroWeight α β x) (Set.Icc 0 1) :=
    hbase.bdd_mul (c := max M 0)
      ((P.continuous.mul (continuous_pow k)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        (hM x hx).trans (le_max_left M 0))
  exact hmul.congr_fun (fun x _ ↦ by ring) measurableSet_Icc

/-- Set-integral evaluation for `jacobiPineiroMeasure α β`. -/
theorem integral_jacobiPineiroMeasure (α β : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(jacobiPineiroMeasure α β) =
      ∫ x in Set.Icc (0 : ℝ) 1, f x * jacobiPineiroWeight α β x := by
  conv_lhs => rw [jacobiPineiroMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  rw [PaperLib.MeasureTheory.integral_withDensity_restrict_eq_setIntegral measurableSet_Ioo
      (continuousOn_jacobiPineiroWeight α β)
      (fun x hx ↦ (jacobiPineiroWeight_pos hx.1 hx.2).le) f,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]

/-- Every monomial `x ↦ x ^ k` is integrable with respect to `jacobiPineiroMeasure α β`
for `-1 < α` and `-1 < β`. -/
theorem integrable_pow_jacobiPineiroMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (jacobiPineiroMeasure α β) := by
  rw [jacobiPineiroMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    integrable_withDensity_iff_integrable_smul₀'
      ((continuousOn_jacobiPineiroWeight α β).aemeasurable measurableSet_Ioo).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ k * jacobiPineiroWeight α β x) (Set.Ioo 0 1) := by
    simpa using (integrableOn_poly_mul_jacobiPineiroWeight hα hβ 1 k).mono_set
      Set.Ioo_subset_Icc_self
  refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  rw [ENNReal.toReal_ofReal (jacobiPineiroWeight_pos hx.1 hx.2).le, smul_eq_mul, mul_comm]

/-- Equivalence between measure-based `PaperLib.Polynomial.IsTypeIIMultipleOrthogonal` for
`jacobiPineiroMeasure` and weight-based `IsMonicTypeIIOn` on `Set.Icc 0 1`. -/
theorem isTypeIIMultipleOrthogonal_jacobiPineiroMeasure_iff {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]} :
    IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P ↔
      IsMonicTypeIIOn (Set.Icc 0 1) (fun j ↦ jacobiPineiroWeight (α j) β) n P := by
  constructor
  · intro hP
    refine
      { monic := hP.monic
        natDegree := hP.natDegree
        ortho := fun j k hk ↦ ?_ }
    refine ⟨integrableOn_poly_mul_jacobiPineiroWeight (hα j) hβ P k, ?_⟩
    have h0 := hP.integral_pow_mul_eval_eq_zero hk
    rw [integral_jacobiPineiroMeasure] at h0
    have hcomm : (fun x : ℝ ↦ P.eval x * x ^ k * jacobiPineiroWeight (α j) β x) =
        fun x ↦ x ^ k * P.eval x * jacobiPineiroWeight (α j) β x := by
      ext x; ring
    rw [hcomm]
    exact h0
  · intro hP
    rw [isTypeIIMultipleOrthogonal_iff]
    refine ⟨hP.monic, hP.natDegree, fun j k hk ↦ ?_⟩
    rw [integral_jacobiPineiroMeasure]
    have hcomm : (fun x : ℝ ↦ x ^ k * P.eval x * jacobiPineiroWeight (α j) β x) =
        fun x ↦ P.eval x * x ^ k * jacobiPineiroWeight (α j) β x := by
      ext x; ring
    rw [hcomm]
    exact (hP.ortho j k hk).2

/-- AT-system parameter condition for Jacobi–Piñeiro weights `x ^ α j * (1 - x) ^ β`:
`-1 < β`, `-1 < α j` for every `j`, and `α i - α j ∉ ℤ` for all `i ≠ j`. -/
def IsJacobiPineiroParam {r : ℕ} (α : Fin r → ℝ) (β : ℝ) : Prop :=
  -1 < β ∧ (∀ j, -1 < α j) ∧ Pairwise fun i j ↦ ∀ z : ℤ, α i - α j ≠ z

/-- Characterization of `IsJacobiPineiroParam`. -/
theorem isJacobiPineiroParam_iff {r : ℕ} {α : Fin r → ℝ} {β : ℝ} :
    IsJacobiPineiroParam α β ↔
      -1 < β ∧ (∀ j, -1 < α j) ∧ Pairwise fun i j ↦ ∀ z : ℤ, α i - α j ≠ z := Iff.rfl

/-- Lower bound `-1 < β` from `IsJacobiPineiroParam`. -/
theorem IsJacobiPineiroParam.beta_gt {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (h : IsJacobiPineiroParam α β) : -1 < β := h.1

/-- Lower bound `-1 < α j` from `IsJacobiPineiroParam`. -/
theorem IsJacobiPineiroParam.alpha_gt {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (h : IsJacobiPineiroParam α β) (j : Fin r) : -1 < α j := h.2.1 j

/-- Non-integer difference `α i - α j ≠ z` for `i ≠ j` from `IsJacobiPineiroParam`. -/
theorem IsJacobiPineiroParam.pairwise_sub_ne_int {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (h : IsJacobiPineiroParam α β) {i j : Fin r} (hij : i ≠ j) (z : ℤ) : α i - α j ≠ z :=
  h.2.2 hij z

/-! ### 2. Descartes–Müntz power-system zero multiplicity bound on `(0, ∞)` -/

section Muntz

/-- Real linear combination `t ↦ ∑ m : Fin N, d m * t ^ lam m` of power functions on `ℝ`. -/
@[expose]
def muntzSum {N : ℕ} (lam d : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ m : Fin N, d m * t ^ lam m

/-- Pointwise evaluation of `muntzSum`. -/
theorem muntzSum_apply {N : ℕ} (lam d : Fin N → ℝ) (t : ℝ) :
    muntzSum lam d t = ∑ m : Fin N, d m * t ^ lam m := rfl

/-- Every Müntz sum `muntzSum lam d` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_muntzSum {N : ℕ} (lam d : Fin N → ℝ) :
    ContDiffOn ℝ ⊤ (muntzSum lam d) (Set.Ioi 0) := fun t ht ↦
  (show ContDiffAt ℝ ⊤ (fun x : ℝ ↦ ∑ m : Fin N, d m * x ^ lam m) t from
    ContDiffAt.sum fun _ _ ↦ contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp ht).ne')).contDiffWithinAt

private lemma iteratedDeriv_rpow_const (p : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ x ^ p) t =
      (∏ i ∈ Finset.range k, (p - (i : ℝ))) * t ^ (p - (k : ℝ)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Real.deriv_rpow_const' p, iteratedDeriv_const_mul_field, ih (p - 1),
      Finset.prod_range_succ', Nat.cast_zero, sub_zero]
    have hprod : ∏ i ∈ Finset.range k, (p - 1 - (i : ℝ)) =
        ∏ i ∈ Finset.range k, (p - ((i + 1 : ℕ) : ℝ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    have hexp : p - 1 - (k : ℝ) = p - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hprod, hexp]; ring

/-- Explicit formula for the `k`-th iterated derivative of `muntzSum lam d` at `t₀ > 0`. -/
theorem iteratedDeriv_muntzSum {N : ℕ} (lam d : Fin N → ℝ) (k : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    iteratedDeriv k (muntzSum lam d) t₀ =
      ∑ m : Fin N, d m * (∏ i ∈ Finset.range k, (lam m - (i : ℝ))) * t₀ ^ (lam m - (k : ℝ)) := by
  have hsmooth : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      ContDiffAt ℝ k (fun t : ℝ ↦ d m * t ^ lam m) t₀ := fun _ _ ↦
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne ht₀.ne')
  change iteratedDeriv k (fun t : ℝ ↦ ∑ m : Fin N, d m * t ^ lam m) t₀ = _
  rw [iteratedDeriv_fun_sum hsmooth]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_const (lam m) k t₀, mul_assoc]

/-- Nonvanishing of an iterated derivative of order `< N` for a nontrivial Müntz sum with
strictly increasing exponents at any `t₀ > 0`. -/
theorem exists_iteratedDeriv_muntzSum_ne_zero {N : ℕ} (hN : 0 < N) {lam d : Fin N → ℝ}
    (hlam : StrictMono lam) (hd : d ≠ 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ k < N, iteratedDeriv k (muntzSum lam d) t₀ ≠ 0 := by
  by_contra hzero; push Not at hzero
  let w : Fin N → ℝ := fun m ↦ d m * t₀ ^ lam m
  let F : ℕ → ℝ[X] := fun k ↦ ∏ i ∈ Finset.range k, (X - C (i : ℝ))
  have hF : ∀ k < N, ∑ m : Fin N, w m * (F k).eval (lam m) = 0 := fun k hk ↦ by
    have h0 := congrArg (· * t₀ ^ (k : ℝ)) (hzero k hk)
    rw [zero_mul, iteratedDeriv_muntzSum lam d k ht₀, Finset.sum_mul] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpow : t₀ ^ (lam m - (k : ℝ)) * t₀ ^ (k : ℝ) = t₀ ^ lam m := by
      rw [← Real.rpow_add ht₀, sub_add_cancel]
    have hev : (F k).eval (lam m) = ∏ i ∈ Finset.range k, (lam m - (i : ℝ)) := by
      simp [F, eval_prod]
    rw [hev, mul_assoc (d m * _), hpow]; dsimp only [w]; ring
  have hspan : ∀ (n : ℕ) (R : ℝ[X]), R.natDegree = n → n < N →
      ∑ m : Fin N, w m * R.eval (lam m) = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R hdeg hnN; by_cases hR : R = 0; · simp [hR]
      let P : ℝ[X] := F n
      have hP_mon : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      have hP_deg : P.natDegree = n := by
        rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      let R' : ℝ[X] := R - C R.leadingCoeff * P
      have hR'_sum : ∑ m : Fin N, w m * R'.eval (lam m) = 0 := by
        by_cases hR' : R' = 0; · simp [hR']
        have hdeg_eq : R.degree = (C R.leadingCoeff * P).degree := by
          rw [degree_eq_natDegree hR, hdeg, degree_C_mul (leadingCoeff_ne_zero.mpr hR),
            degree_eq_natDegree hP_mon.ne_zero, hP_deg]
        have hlt := degree_sub_lt_left hdeg_eq hR
          (by rw [leadingCoeff_mul_monic hP_mon, leadingCoeff_C])
        rw [degree_eq_natDegree hR', degree_eq_natDegree hR, hdeg] at hlt
        have hlt_nat : R'.natDegree < n := by exact_mod_cast hlt
        exact ih R'.natDegree hlt_nat R' rfl (hlt_nat.trans hnN)
      rw [show R = C R.leadingCoeff * P + R' from by ring]
      simp_rw [eval_add, eval_mul, eval_C, mul_add, sum_add_distrib, hR'_sum, add_zero]
      have hmul : (∑ m : Fin N, w m * (R.leadingCoeff * P.eval (lam m))) =
          R.leadingCoeff * ∑ m : Fin N, w m * P.eval (lam m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hF n hnN, mul_zero]
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hd
  let L : ℝ[X] := ∏ j ∈ Finset.univ.erase m₀, (X - C (lam j))
  have hL_deg : L.natDegree < N := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ m₀)]
    omega
  have hL_single : ∑ m : Fin N, w m * L.eval (lam m) = w m₀ * L.eval (lam m₀) := by
    refine Finset.sum_eq_single m₀ (fun m _ hmm₀ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ m₀) h)
    simp only [L, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmm₀, Finset.mem_univ m⟩) (sub_self _), mul_zero]
  have hL_ne : L.eval (lam m₀) ≠ 0 := by
    simp only [L, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hlam.injective.ne (Finset.mem_erase.mp hj).1.symm)
  exact mul_ne_zero (mul_ne_zero hm₀ (Real.rpow_pos_of_pos ht₀ (lam m₀)).ne') hL_ne
    (hL_single ▸ hspan L.natDegree L rfl hL_deg)

/-- Order of the first nonvanishing iterated derivative of `muntzSum lam d` at `z`, or `0` if
`z ≤ 0` or every derivative at `z` vanishes (in particular when `d = 0`). -/
def muntzZeroMult {N : ℕ} (lam d : Fin N → ℝ) (z : ℝ) : ℕ := by
  classical
  exact if h : 0 < z ∧ ∃ k : ℕ, iteratedDeriv k (muntzSum lam d) z ≠ 0 then Nat.find h.2 else 0

/-- For `z ≤ 0`, `muntzZeroMult lam d z = 0`. -/
theorem muntzZeroMult_of_nonpos {N : ℕ} (lam d : Fin N → ℝ) {z : ℝ} (hz : z ≤ 0) :
    muntzZeroMult lam d z = 0 := by
  classical rw [muntzZeroMult]; split_ifs with h
  · exact absurd h.1 (not_lt.mpr hz)
  · rfl

/-- For the zero coefficient vector `d = 0`, `muntzZeroMult lam 0 z = 0`. -/
@[simp]
theorem muntzZeroMult_zero_right {N : ℕ} (lam : Fin N → ℝ) (z : ℝ) :
    muntzZeroMult lam 0 z = 0 := by
  classical rw [muntzZeroMult]; split_ifs with h
  · obtain ⟨_, k, hk⟩ := h
    rw [show muntzSum lam 0 = 0 from by ext t; simp [muntzSum]] at hk; simp at hk
  · rfl

/-- Every iterated derivative of `muntzSum lam d` of order strictly less than
`muntzZeroMult lam d z` vanishes at `z`. -/
theorem iteratedDeriv_lt_muntzZeroMult {N : ℕ} (lam d : Fin N → ℝ) {z : ℝ} {j : ℕ}
    (hj : j < muntzZeroMult lam d z) : iteratedDeriv j (muntzSum lam d) z = 0 := by
  classical rw [muntzZeroMult] at hj; split_ifs at hj with h
  · exact not_not.mp (Nat.find_min h.2 hj)
  · exact absurd hj (Nat.not_lt_zero j)

/-- For `StrictMono lam`, `d ≠ 0`, and `0 < z`, the `muntzZeroMult lam d z`-th iterated
derivative of `muntzSum lam d` at `z` is nonzero. -/
theorem iteratedDeriv_muntzZeroMult_ne_zero {N : ℕ} {lam d : Fin N → ℝ} (hlam : StrictMono lam)
    (hd : d ≠ 0) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv (muntzZeroMult lam d z) (muntzSum lam d) z ≠ 0 := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hd (Subsingleton.elim d 0)
  obtain ⟨k, _, hk⟩ := exists_iteratedDeriv_muntzSum_ne_zero hN hlam hd hz
  rw [muntzZeroMult]; split_ifs with h
  · exact Nat.find_spec h.2
  · exact absurd ⟨hz, k, hk⟩ h

/-- Characterization of `1 ≤ muntzZeroMult lam d z` as vanishing of `muntzSum lam d z`. -/
theorem one_le_muntzZeroMult_iff {N : ℕ} {lam d : Fin N → ℝ} (hlam : StrictMono lam) (hd : d ≠ 0)
    {z : ℝ} (hz : 0 < z) : 1 ≤ muntzZeroMult lam d z ↔ muntzSum lam d z = 0 := by
  refine ⟨fun h1 ↦ by simpa using iteratedDeriv_lt_muntzZeroMult lam d h1, fun hz0 ↦ by
    by_contra hlt
    have hne := iteratedDeriv_muntzZeroMult_ne_zero hlam hd hz
    rw [show muntzZeroMult lam d z = 0 by omega, iteratedDeriv_zero] at hne; exact hne hz0⟩

private lemma iteratedDeriv_mul_vanish {φ f : ℝ → ℝ} {z : ℝ} {k : ℕ}
    (hφ : ContDiffAt ℝ k φ z) (hf : ContDiffAt ℝ k f z)
    (hvan : ∀ j < k, iteratedDeriv j f z = 0) :
    (∀ j < k, iteratedDeriv j (fun x ↦ φ x * f x) z = 0) ∧
      iteratedDeriv k (fun x ↦ φ x * f x) z = φ z * iteratedDeriv k f z := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [iteratedDeriv_fun_mul (hφ.of_le (Nat.cast_le.mpr hj.le))
      (hf.of_le (Nat.cast_le.mpr hj.le))]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hvan (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj), mul_zero]
  · rw [iteratedDeriv_fun_mul hφ hf, Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [hvan (k - i) (Nat.sub_lt_of_pos_le (Nat.pos_of_ne_zero hi0)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

private lemma deriv_rpow_neg_mul_muntzSum {m : ℕ} (lam d : Fin (m + 2) → ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun x : ℝ ↦ x ^ (-lam 0) * muntzSum lam d x) t =
      muntzSum (fun i : Fin (m + 1) ↦ lam i.succ - lam 0 - 1)
        (fun i : Fin (m + 1) ↦ d i.succ * (lam i.succ - lam 0)) t := by
  let lam' : Fin (m + 1) → ℝ := fun i ↦ lam i.succ - lam 0 - 1
  let d' : Fin (m + 1) → ℝ := fun i ↦ d i.succ * (lam i.succ - lam 0)
  let hfn : ℝ → ℝ := fun x ↦ ∑ r : Fin (m + 2), d r * x ^ (lam r - lam 0)
  have hgh : (fun x : ℝ ↦ x ^ (-lam 0) * muntzSum lam d x) =ᶠ[𝓝 t] hfn :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun x hx ↦ by
      simp only [hfn, muntzSum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_left_comm, ← Real.rpow_add hx, neg_add_eq_sub]
  have h0 : HasDerivAt (fun x : ℝ ↦ d 0 * x ^ (lam 0 - lam 0)) 0 t := by
    simp only [sub_self, Real.rpow_zero, mul_one]; exact hasDerivAt_const t (d 0)
  have hsucc : ∀ r : Fin (m + 1), HasDerivAt (fun x : ℝ ↦ d r.succ * x ^ (lam r.succ - lam 0))
      (d' r * t ^ lam' r) t := fun r ↦ by
    have hd1 := (Real.hasDerivAt_rpow_const (p := lam r.succ - lam 0) (Or.inl ht.ne')).const_mul
      (d r.succ)
    convert hd1 using 1; simp only [d', lam']; ring
  have hhfn : HasDerivAt hfn (muntzSum lam' d' t) t := by
    have hs := h0.add (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hsucc r)
    rw [zero_add] at hs
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      Fin.sum_univ_succ fun r ↦ d r * x ^ (lam r - lam 0))
  rw [hgh.deriv_eq, hhfn.deriv]

private lemma muntzZeroMult_shift {n : ℕ} {lam d : Fin (n + 2) → ℝ} (hlam : StrictMono lam)
    (hd : d ≠ 0) (_hd' : (fun m : Fin (n + 1) ↦ d m.succ * (lam m.succ - lam 0)) ≠ 0)
    {z : ℝ} (hz : 0 < z) (hm : 1 ≤ muntzZeroMult lam d z) :
    muntzZeroMult (fun m : Fin (n + 1) ↦ lam m.succ - lam 0 - 1)
      (fun m : Fin (n + 1) ↦ d m.succ * (lam m.succ - lam 0)) z = muntzZeroMult lam d z - 1 := by
  classical
  let lam' : Fin (n + 1) → ℝ := fun m ↦ lam m.succ - lam 0 - 1
  let d' : Fin (n + 1) → ℝ := fun m ↦ d m.succ * (lam m.succ - lam 0)
  let g : ℝ → ℝ := fun t ↦ t ^ (-lam 0) * muntzSum lam d t
  have hderiv_g : Set.EqOn (deriv g) (muntzSum lam' d') (Set.Ioi 0) :=
    fun _ ht ↦ deriv_rpow_neg_mul_muntzSum lam d ht
  set M : ℕ := muntzZeroMult lam d z
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Nat.succ_eq_add_one] at hp
  have hf : ContDiffAt ℝ M (muntzSum lam d) z :=
    ((contDiffOn_muntzSum lam d z hz).contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le le_top
  obtain ⟨hg_van, hg_ne⟩ := iteratedDeriv_mul_vanish (Real.contDiffAt_rpow_const_of_ne hz.ne') hf
    fun _ hj ↦ iteratedDeriv_lt_muntzZeroMult lam d hj
  have hg_ne' : iteratedDeriv M g z ≠ 0 := by
    dsimp only [g]; rw [hg_ne]
    exact mul_ne_zero (Real.rpow_pos_of_pos hz _).ne'
      (iteratedDeriv_muntzZeroMult_ne_zero hlam hd hz)
  have hdg_van : ∀ j < p, iteratedDeriv j (muntzSum lam' d') z = 0 := fun j hj ↦ by
    rw [← hderiv_g.iteratedDeriv_of_isOpen isOpen_Ioi j hz, ← iteratedDeriv_succ']
    exact hg_van (j + 1) (by omega)
  have hdg_ne : iteratedDeriv p (muntzSum lam' d') z ≠ 0 := by
    rw [← hderiv_g.iteratedDeriv_of_isOpen isOpen_Ioi p hz, ← iteratedDeriv_succ', ← hp]
    exact hg_ne'
  rw [muntzZeroMult]; split_ifs with h
  · rw [hp, Nat.add_sub_cancel]
    exact le_antisymm (Nat.find_le hdg_ne)
      (le_of_not_gt fun hlt ↦ Nat.find_spec h.2 (hdg_van _ hlt))
  · exact absurd ⟨hz, p, hdg_ne⟩ h

/-- **Descartes–Müntz zero-multiplicity bound**: if `0 < N`, `lam` is strictly increasing,
`d ≠ 0`, and `Z ⊆ (0, ∞)` is finite, then the sum of zero multiplicities of `muntzSum lam d`
over `Z` is at most `N - 1`. -/
theorem sum_muntzZeroMult_le {N : ℕ} (hN : 0 < N) {lam d : Fin N → ℝ} (hlam : StrictMono lam)
    (hd : d ≠ 0) {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Set.Ioi 0) :
    ∑ z ∈ Z, muntzZeroMult lam d z ≤ N - 1 := by
  induction N generalizing Z with
  | zero => exact absurd hN (Nat.not_lt_zero 0)
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.le_zero]; refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hd0 : d 0 ≠ 0 := fun h0 ↦ hd (by ext i; fin_cases i; exact h0)
      have hne : muntzSum lam d z ≠ 0 := by
        simpa [muntzSum] using mul_ne_zero hd0 (Real.rpow_pos_of_pos (hZ hz) (lam 0)).ne'
      by_contra hnz
      exact hne ((one_le_muntzZeroMult_iff hlam hd (hZ hz)).mp (Nat.one_le_iff_ne_zero.mpr hnz))
    | succ m =>
      let lam' : Fin (m + 1) → ℝ := fun i ↦ lam i.succ - lam 0 - 1
      let d' : Fin (m + 1) → ℝ := fun i ↦ d i.succ * (lam i.succ - lam 0)
      by_cases hd' : d' = 0
      · have hdsucc : ∀ i : Fin (m + 1), d i.succ = 0 := fun i ↦
          (mul_eq_zero.mp (congr_fun hd' i)).resolve_right (sub_pos.mpr (hlam i.succ_pos)).ne'
        have hd0 : d 0 ≠ 0 := fun h0 ↦ hd (by ext i; exact Fin.cases h0 hdsucc i)
        have hsum_eq : ∑ z ∈ Z, muntzZeroMult lam d z = 0 := Finset.sum_eq_zero fun z hz ↦ by
          have hmuntz : muntzSum lam d z = d 0 * z ^ lam 0 := by
            rw [muntzSum_apply, Fin.sum_univ_succ]; simp [hdsucc]
          have hne := hmuntz ▸ mul_ne_zero hd0 (Real.rpow_pos_of_pos (hZ hz) (lam 0)).ne'
          by_contra hnz
          exact hne ((one_le_muntzZeroMult_iff hlam hd (hZ hz)).mp (Nat.one_le_iff_ne_zero.mpr hnz))
        rw [hsum_eq]; exact Nat.zero_le _
      · have hlam' : StrictMono lam' := fun i j hij ↦ by
          have := hlam (Fin.succ_lt_succ_iff.mpr hij); simp only [lam']; linarith
        let Z₀ : Finset ℝ := Z.filter (fun z ↦ 1 ≤ muntzZeroMult lam d z)
        have hsum_Z₀ : ∑ z ∈ Z, muntzZeroMult lam d z = ∑ z ∈ Z₀, muntzZeroMult lam d z := by
          rw [← Finset.sum_filter_add_sum_filter_not Z (fun z ↦ 1 ≤ muntzZeroMult lam d z)]
          have h0 : ∑ z ∈ Z.filter (fun z ↦ ¬ 1 ≤ muntzZeroMult lam d z),
              muntzZeroMult lam d z = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by have := (Finset.mem_filter.mp hz).2; omega
          rw [h0, add_zero]
        rw [hsum_Z₀]
        rcases Z₀.eq_empty_or_nonempty with hZ₀_emp | hZ₀_ne
        · rw [hZ₀_emp, Finset.sum_empty]; exact Nat.zero_le _
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hZ₀_ne).ne'
          let zSeq : Fin (k + 1) ↪o ℝ := Z₀.orderEmbOfFin hk
          let g : ℝ → ℝ := fun t ↦ t ^ (-lam 0) * muntzSum lam d t
          have hg_cont : ContinuousOn g (Set.Ioi 0) :=
            (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul
              (contDiffOn_muntzSum lam d).continuousOn
          have hrolle : ∀ i : Fin k, ∃ w ∈ Set.Ioo (zSeq i.castSucc) (zSeq i.succ),
              deriv g w = 0 := fun i ↦ by
            have ha := Z₀.orderEmbOfFin_mem hk i.castSucc
            have hb := Z₀.orderEmbOfFin_mem hk i.succ
            have ha_pos : 0 < zSeq i.castSucc := hZ (Finset.mem_filter.mp ha).1
            have hfa : g (zSeq i.castSucc) = 0 := by
              dsimp only [g]; rw [(one_le_muntzZeroMult_iff hlam hd ha_pos).mp
                (Finset.mem_filter.mp ha).2, mul_zero]
            have hfb : g (zSeq i.succ) = 0 := by
              dsimp only [g]; rw [(one_le_muntzZeroMult_iff hlam hd
                (hZ (Finset.mem_filter.mp hb).1)).mp (Finset.mem_filter.mp hb).2, mul_zero]
            exact exists_deriv_eq_zero (zSeq.strictMono (Fin.castSucc_lt_succ (n := k)))
              (hg_cont.mono fun _ hx ↦ ha_pos.trans_le hx.1) (hfa.trans hfb.symm)
          choose w hw_mem hw_deriv using hrolle
          have hw_inj : Function.Injective w := fun i j hij ↦ by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := zSeq.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
              linarith [(hw_mem i).2, (hw_mem j).1]
            · have := zSeq.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
              linarith [(hw_mem j).2, (hw_mem i).1]
          let W : Finset ℝ := Finset.univ.image w
          have hW_card : W.card = k := by
            rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
          have hdisj : Disjoint Z₀ W := by
            rw [Finset.disjoint_left]; intro t htZ₀ htW
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htW
            have htZ₀' : w i ∈ Set.range zSeq := by
              rw [Finset.range_orderEmbOfFin Z₀ hk]; exact Finset.mem_coe.mpr htZ₀
            obtain ⟨j, hj⟩ := htZ₀'
            rcases le_or_gt j i.castSucc with hle | hgt
            · have := zSeq.monotone hle; linarith [(hw_mem i).1]
            · have hle' : i.succ ≤ j := Nat.succ_le_of_lt hgt
              have := zSeq.monotone hle'; linarith [(hw_mem i).2]
          have hZW_sub : ((Z₀ ∪ W : Finset ℝ) : Set ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ by
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxZ₀ | hxW
            · exact hZ (Finset.mem_filter.mp hxZ₀).1
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxW
              exact (hZ (Finset.mem_filter.mp (Z₀.orderEmbOfFin_mem hk i.castSucc)).1).trans
                (hw_mem i).1
          have hih := ih (Nat.succ_pos m) hlam' hd' hZW_sub
          have hW_ge : W.card ≤ ∑ y ∈ W, muntzZeroMult lam' d' y := by
            rw [Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun y hy ↦ ?_
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
            have hwi_pos : 0 < w i :=
              (hZ (Finset.mem_filter.mp (Z₀.orderEmbOfFin_mem hk i.castSucc)).1).trans (hw_mem i).1
            exact (one_le_muntzZeroMult_iff hlam' hd' hwi_pos).mpr
              ((deriv_rpow_neg_mul_muntzSum lam d hwi_pos).symm.trans (hw_deriv i))
          have hZ₀_eq : ∑ z ∈ Z₀, (muntzZeroMult lam d z - 1) + Z₀.card =
              ∑ z ∈ Z₀, muntzZeroMult lam d z := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z hz ↦ Nat.sub_add_cancel (Finset.mem_filter.mp hz).2
          have hZ₀_shift : ∑ z ∈ Z₀, (muntzZeroMult lam d z - 1) =
              ∑ z ∈ Z₀, muntzZeroMult lam' d' z :=
            Finset.sum_congr rfl fun z hz ↦ (muntzZeroMult_shift hlam hd hd'
              (hZ (Finset.mem_filter.mp hz).1) (Finset.mem_filter.mp hz).2).symm
          rw [Finset.sum_union hdisj, Nat.add_sub_cancel] at hih; omega

/-- If `muntzSum lam d` vanishes at `N - 1` distinct points `Z ⊆ (0, ∞)` (with `0 < N`,
`StrictMono lam`, `d ≠ 0`), then every zero `z ∈ Z` has multiplicity exactly `1`. -/
theorem muntzZeroMult_eq_one_of_card_eq {N : ℕ} (hN : 0 < N) {lam d : Fin N → ℝ}
    (hlam : StrictMono lam) (hd : d ≠ 0) {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Set.Ioi 0)
    (hcard : Z.card = N - 1) (hzero : ∀ z ∈ Z, muntzSum lam d z = 0) {z : ℝ} (hz : z ∈ Z) :
    muntzZeroMult lam d z = 1 := by
  have hge : ∀ y ∈ Z, 1 ≤ muntzZeroMult lam d y := fun y hy ↦
    (one_le_muntzZeroMult_iff hlam hd (hZ hy)).mpr (hzero y hy)
  have hsum_ge : Z.card ≤ ∑ y ∈ Z, muntzZeroMult lam d y := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hge
  have hsum_le := sum_muntzZeroMult_le hN hlam hd hZ
  have hsum_eq : ∑ _ ∈ Z, 1 = ∑ y ∈ Z, muntzZeroMult lam d y := by
    rw [← Finset.card_eq_sum_ones]; omega
  exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq z hz).symm

/-- If `muntzSum lam d` vanishes at `N - 1` distinct points `Z ⊆ (0, ∞)` (with `0 < N`,
`StrictMono lam`, `d ≠ 0`), then `deriv (muntzSum lam d) z ≠ 0` at every `z ∈ Z`. -/
theorem deriv_muntzSum_ne_zero_of_card_eq {N : ℕ} (hN : 0 < N) {lam d : Fin N → ℝ}
    (hlam : StrictMono lam) (hd : d ≠ 0) {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Set.Ioi 0)
    (hcard : Z.card = N - 1) (hzero : ∀ z ∈ Z, muntzSum lam d z = 0) {z : ℝ} (hz : z ∈ Z) :
    deriv (muntzSum lam d) z ≠ 0 := by
  have h1 := muntzZeroMult_eq_one_of_card_eq hN hlam hd hZ hcard hzero hz
  have hne := iteratedDeriv_muntzZeroMult_ne_zero hlam hd (hZ hz)
  rwa [h1, iteratedDeriv_one] at hne

/-- If `muntzSum lam d` vanishes at `N - 1` distinct points `Z ⊆ (0, ∞)` (with `0 < N`,
`StrictMono lam`, `d ≠ 0`), then `muntzSum lam d` has no zeros in `(0, ∞) \ Z`. -/
theorem muntzSum_ne_zero_of_notMem_of_card_eq {N : ℕ} (hN : 0 < N) {lam d : Fin N → ℝ}
    (hlam : StrictMono lam) (hd : d ≠ 0) {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Set.Ioi 0)
    (hcard : Z.card = N - 1) (hzero : ∀ z ∈ Z, muntzSum lam d z = 0) {y : ℝ}
    (hy_pos : 0 < y) (hy_not : y ∉ Z) : muntzSum lam d y ≠ 0 := by
  intro hy0
  have hsub : ((insert y Z : Finset ℝ) : Set ℝ) ⊆ Set.Ioi 0 := fun t ht ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | htZ
    exacts [hy_pos, hZ htZ]
  have hle := sum_muntzZeroMult_le hN hlam hd hsub
  have hge : (insert y Z).card ≤ ∑ t ∈ insert y Z, muntzZeroMult lam d t := by
    rw [Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | htZ
    · exact (one_le_muntzZeroMult_iff hlam hd hy_pos).mpr hy0
    · exact (one_le_muntzZeroMult_iff hlam hd (hZ htZ)).mpr (hzero t htZ)
  rw [Finset.card_insert_of_notMem hy_not, hcard] at hge; omega

end Muntz

/-! ### 3. Jacobi–Piñeiro AT-system zero-counting bounds -/

/-- **Jacobi–Piñeiro AT-system multiplicity-weighted zero-counting bound on `(0, ∞)`**: for
pairwise non-integer-separated exponents `α : Fin r → ℝ` (`α i - α j ∉ ℤ` for `i ≠ j`) and any
nonzero polynomial tuple `A : Fin r → ℝ[X]` satisfying `HasTypeIDegreeBound n A`, the total
vanishing order of `x ↦ ∑ j, (A j).eval x * x ^ α j` across any finite subset
`S ⊆ Set.Ioi (0 : ℝ)` is strictly less than `∑ j, n j`. -/
theorem atSystem_jacobiPineiro_sum_multiplicity_Ioi_lt {r : ℕ} {α : Fin r → ℝ}
    (hα : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k) {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hdeg : HasTypeIDegreeBound n A) (hA : A ≠ 0) {S : Finset ℝ} {μ : ℝ → ℕ}
    (hS : ∀ x ∈ S, x ∈ Set.Ioi (0 : ℝ) ∧
      ∀ m < μ x, iteratedDeriv m (fun t ↦ ∑ j, (A j).eval t * t ^ α j) x = 0) :
    (∑ x ∈ S, μ x) < ∑ j, n j := by
  classical
  set N : ℕ := ∑ j, n j
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hA
  have hj₁_pos : 0 < n j₁ := Nat.lt_of_lt_of_le (Nat.succ_pos _) (hdeg j₁ hj₁)
  have hN : 0 < N := lt_of_lt_of_le hj₁_pos
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁))
  let S_exp : Finset ℝ :=
    (Finset.univ : Finset (Fin r)).biUnion fun j ↦
      (Finset.range (n j)).image fun k : ℕ ↦ α j + (k : ℝ)
  have hS_exp_card : S_exp.card = N := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ Nat.cast_injective (add_left_cancel h),
          Finset.card_range]
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ hti htj
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hti
      obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp htj
      exact hα i j hij ((k₂ : ℤ) - (k₁ : ℤ)) (by push_cast; linarith)
  let expSeq : Fin N ↪o ℝ := S_exp.orderEmbOfFin hS_exp_card
  let lam : Fin N → ℝ := fun m ↦ expSeq m
  have hlam : StrictMono lam := expSeq.strictMono
  have hexp_mem : ∀ m : Fin N, ∃ j : Fin r, ∃ k : ℕ, k < n j ∧ lam m = α j + (k : ℝ) := fun m ↦ by
    obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp (S_exp.orderEmbOfFin_mem hS_exp_card m)
    obtain ⟨k, hk, hmk⟩ := Finset.mem_image.mp hmj
    exact ⟨j, k, Finset.mem_range.mp hk, hmk.symm⟩
  choose jm km hkm_lt hkm_eq using hexp_mem
  let ι := Σ j : Fin r, Fin (n j)
  let φ : Fin N → ι := fun m ↦ ⟨jm m, ⟨km m, hkm_lt m⟩⟩
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have hj : jm m₁ = jm m₂ := congrArg Sigma.fst h
    have hk : km m₁ = km m₂ := congrArg (fun p : ι ↦ (p.2 : ℕ)) h
    exact hlam.injective (by rw [hkm_eq m₁, hkm_eq m₂, hj, hk])
  have hcard_eq : Fintype.card (Fin N) = Fintype.card ι := by
    simp [ι, N]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let e : Fin N ≃ ι := Equiv.ofBijective φ hφ_bij
  let d : Fin N → ℝ := fun m ↦ (A (jm m)).coeff (km m)
  have hd : d ≠ 0 := by
    have hk₁_lt : (A j₁).natDegree < n j₁ := Nat.lt_of_succ_le (hdeg j₁ hj₁)
    obtain ⟨m₁, hm₁⟩ := hφ_bij.2 ⟨j₁, ⟨(A j₁).natDegree, hk₁_lt⟩⟩
    intro hd0
    have hcoeff : d m₁ = 0 := congrFun hd0 m₁
    have hj_eq : jm m₁ = j₁ := congrArg Sigma.fst hm₁
    have hk_eq : km m₁ = (A j₁).natDegree := congrArg (fun p : ι ↦ (p.2 : ℕ)) hm₁
    dsimp only [d] at hcoeff
    rw [hj_eq, hk_eq] at hcoeff
    exact leadingCoeff_ne_zero.mpr hj₁ hcoeff
  have hfun_eq : ∀ t : ℝ, 0 < t →
      (∑ j : Fin r, (A j).eval t * t ^ α j) = muntzSum lam d t := fun t ht ↦ by
    let g_sum : ι → ℝ := fun p ↦ (A p.1).coeff (p.2 : ℕ) * t ^ (α p.1 + ((p.2 : ℕ) : ℝ))
    have h1 : ∀ j : Fin r, (A j).eval t * t ^ α j =
        ∑ k : Fin (n j), g_sum ⟨j, k⟩ := fun j ↦ by
      have hev : (A j).eval t = ∑ k ∈ Finset.range (n j), (A j).coeff k * t ^ k := by
        by_cases hAj : A j = 0
        · simp [hAj]
        · exact eval_eq_sum_range' (Nat.lt_of_succ_le (hdeg j hAj)) t
      rw [hev, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g_sum]
      rw [mul_assoc, ← Real.rpow_natCast t (k : ℕ), ← Real.rpow_add ht, add_comm ((k : ℕ) : ℝ)]
    simp_rw [h1]
    rw [← Fintype.sum_sigma (f := g_sum), ← Equiv.sum_comp e g_sum, muntzSum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [e, Equiv.ofBijective_apply, φ, g_sum, d, hkm_eq m]
  have hle_mult : ∀ x ∈ S, μ x ≤ muntzZeroMult lam d x := fun x hx ↦ by
    obtain ⟨hxIoi, hder⟩ := hS x hx
    by_contra hgt
    push Not at hgt
    have hev : (fun t ↦ ∑ j : Fin r, (A j).eval t * t ^ α j) =ᶠ[𝓝 x] muntzSum lam d :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxIoi) fun t ht ↦ hfun_eq t ht
    have h0 := hder (muntzZeroMult lam d x) hgt
    rw [hev.iteratedDeriv_eq (muntzZeroMult lam d x)] at h0
    exact iteratedDeriv_muntzZeroMult_ne_zero hlam hd hxIoi h0
  have hsum_le : ∑ x ∈ S, μ x ≤ N - 1 :=
    (Finset.sum_le_sum hle_mult).trans
      (sum_muntzZeroMult_le hN hlam hd fun x hx ↦ (hS x hx).1)
  omega

/-- **Jacobi–Piñeiro AT-system multiplicity-weighted zero-counting bound on `(0, 1)`**: for
pairwise non-integer-separated exponents `α : Fin r → ℝ` (`α i - α j ∉ ℤ` for `i ≠ j`) and any
nonzero polynomial tuple `A : Fin r → ℝ[X]` satisfying `HasTypeIDegreeBound n A`, the total
vanishing order of `x ↦ ∑ j, (A j).eval x * x ^ α j` across any finite subset `S ⊆ Set.Ioo 0 1`
is strictly less than `∑ j, n j`. -/
theorem atSystem_jacobiPineiro_sum_multiplicity_lt {r : ℕ} {α : Fin r → ℝ}
    (hα : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k) {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hdeg : HasTypeIDegreeBound n A) (hA : A ≠ 0) {S : Finset ℝ} {μ : ℝ → ℕ}
    (hS : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ m < μ x, iteratedDeriv m (fun t ↦ ∑ j, (A j).eval t * t ^ α j) x = 0) :
    (∑ x ∈ S, μ x) < ∑ j, n j :=
  atSystem_jacobiPineiro_sum_multiplicity_Ioi_lt hα hdeg hA
    fun x hx ↦ ⟨(hS x hx).1.1, (hS x hx).2⟩

/-- **Jacobi–Piñeiro AT-system zero-counting bound**: for pairwise non-integer-separated
exponents `α : Fin r → ℝ` (`α i - α j ∉ ℤ` for `i ≠ j`) and any nonzero polynomial tuple
`A : Fin r → ℝ[X]` satisfying `HasTypeIDegreeBound n A`, the linear form
`x ↦ ∑ j, (A j).eval x * x ^ α j` has strictly fewer than `∑ j, n j` distinct zeros in
`Set.Ioo 0 1`. -/
theorem atSystem_jacobiPineiro_card_roots_lt {r : ℕ} {α : Fin r → ℝ}
    (hα : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k) {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hdeg : HasTypeIDegreeBound n A) (hA : A ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∑ j, (A j).eval x * x ^ α j = 0) :
    S.card < ∑ j, n j := by
  have h := atSystem_jacobiPineiro_sum_multiplicity_lt hα hdeg hA (μ := fun _ ↦ 1) fun x hx ↦
    ⟨(hS x hx).1, fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using (hS x hx).2⟩
  simpa using h

/-! ### 4. Sign matching, odd-multiplicity root lower bound, and kernel triviality -/

private lemma contDiffAt_poly_eval (P : ℝ[X]) (n : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ P.eval t) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ (p + q).eval t) = (fun t ↦ p.eval t) + (fun t ↦ q.eval t) := by
      ext t; simp
    rw [heq]
    exact hp.add hq
  | monomial k a =>
    have heq : (fun t : ℝ ↦ (monomial k a).eval t) = fun t ↦ a * t ^ k := by
      ext t; simp
    rw [heq]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

private lemma contDiffOn_atSystem_Ioi {r : ℕ} (α : Fin r → ℝ) (A : Fin r → ℝ[X]) (m : ℕ) :
    ContDiffOn ℝ m (fun x : ℝ ↦ ∑ j, (A j).eval x * x ^ α j) (Set.Ioi 0) := by
  intro x hx
  refine (ContDiffAt.sum fun j _ ↦ ?_).contDiffWithinAt
  exact (contDiffAt_poly_eval (A j) m x).mul
    ((Real.contDiffAt_rpow_const_of_ne hx.ne').of_le le_top)

private lemma mem_finset_iff_exists_orderEmbOfFin {s : Finset ℝ} {x : ℝ} :
    x ∈ s ↔ ∃ k : Fin s.card, s.orderEmbOfFin rfl k = x := by
  constructor
  · intro hx
    let f := s.orderIsoOfFin rfl
    exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
  · rintro ⟨k, rfl⟩
    exact Finset.orderEmbOfFin_mem s rfl k

private lemma prod_sub_swap_sign {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∏ k ∈ s, (x - f k)) = (-1 : ℝ) ^ s.card * ∏ k ∈ s, (f k - x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih,
      pow_succ]
    ring

private lemma eval_constant_sign_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Ioo a b)) (hno : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    ∃ σ ∈ ({1, -1} : Set ℝ), ∀ x ∈ Set.Ioo a b, 0 < σ * f x := by
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let σ : ℝ := if 0 < f m then 1 else -1
  have hσ_mem : σ ∈ ({1, -1} : Set ℝ) := by dsimp [σ]; split_ifs <;> simp
  have hσ_ne : σ ≠ 0 := by rcases hσ_mem with h1 | h1 <;> rw [h1] <;> norm_num
  have hσ_m : 0 < σ * f m := by
    dsimp [σ]
    split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) (hno m hm)]
  refine ⟨σ, hσ_mem, fun x hx ↦ ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx hm
    (continuousOn_const.mul hf) ⟨hle, hσ_m.le⟩
  exact mul_ne_zero hσ_ne (hno c hc) hce

private lemma sign_alternating_eq {p : ℕ} (τ : Fin (p + 1) → ℝ)
    (hτ : ∀ i, τ i ∈ ({1, -1} : Set ℝ)) (hflip : ∀ k : Fin p, τ k.castSucc ≠ τ k.succ) :
    ∀ i : Fin (p + 1), (-1 : ℝ) ^ (p - i.1) = τ i * τ (Fin.last p) := by
  have hsq (j : Fin (p + 1)) : τ j * τ j = 1 := by
    rcases hτ j with h1 | h1 <;> rw [h1] <;> norm_num
  have hneg (k : Fin p) : τ k.castSucc = -τ k.succ := by
    rcases hτ k.castSucc with h1 | h1 <;> rcases hτ k.succ with h2 | h2 <;>
      have := hflip k <;> simp_all
  suffices h : ∀ d : ℕ, ∀ i : Fin (p + 1), p - i.1 = d →
      (-1 : ℝ) ^ d = τ i * τ (Fin.last p) from fun i ↦ h (p - i.1) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have : i = Fin.last p := Fin.ext (by simp; omega)
    subst this; simp [hsq]
  | succ d ih =>
    intro i hi
    have hip : i.1 < p := by omega
    let k : Fin p := ⟨i.1, hip⟩
    have hi_eq : i = k.castSucc := Fin.ext rfl
    rw [hi_eq, hneg k, neg_mul, pow_succ', ← ih k.succ (by simp [k]; omega)]
    ring

private def jpSubLo (S : Finset ℝ) (i : Fin (S.card + 1)) : ℝ :=
  if h : i.1 = 0 then 0 else S.orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩

private def jpSubHi (S : Finset ℝ) (i : Fin (S.card + 1)) : ℝ :=
  if h : i.1 < S.card then S.orderEmbOfFin rfl ⟨i.1, h⟩ else 1

private lemma jpSubLo_lt_jpSubHi {S : Finset ℝ} (hS : ∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin (S.card + 1)) : jpSubLo S i < jpSubHi S i := by
  have he (k : Fin S.card) : S.orderEmbOfFin rfl k ∈ Set.Ioo (0 : ℝ) 1 :=
    hS _ (Finset.orderEmbOfFin_mem S rfl k)
  dsimp only [jpSubLo, jpSubHi]
  split_ifs with h0 hp hp2
  · exact (he ⟨i.1, hp⟩).1
  · exact zero_lt_one
  · exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  · exact (he ⟨i.1 - 1, by omega⟩).2

private lemma jpSub_Ioo_subset {S : Finset ℝ} (hS : ∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin (S.card + 1)) : Set.Ioo (jpSubLo S i) (jpSubHi S i) ⊆ Set.Ioo (0 : ℝ) 1 := by
  have he (k : Fin S.card) : S.orderEmbOfFin rfl k ∈ Set.Ioo (0 : ℝ) 1 :=
    hS _ (Finset.orderEmbOfFin_mem S rfl k)
  intro x hx
  have ha0 : 0 ≤ jpSubLo S i := by
    dsimp only [jpSubLo]
    split_ifs
    · exact le_rfl
    · exact (he _).1.le
  have hb1 : jpSubHi S i ≤ 1 := by
    dsimp only [jpSubHi]
    split_ifs
    · exact (he _).2.le
    · exact le_rfl
  exact ⟨lt_of_le_of_lt ha0 hx.1, lt_of_lt_of_le hx.2 hb1⟩

private lemma jpSub_notMem_of_mem {S : Finset ℝ} {i : Fin (S.card + 1)} {x : ℝ}
    (hx : x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i)) : x ∉ S := by
  intro hxS
  obtain ⟨k, rfl⟩ := mem_finset_iff_exists_orderEmbOfFin.mp hxS
  rcases lt_or_ge k.1 i.1 with hlt | hge
  · have hi0 : i.1 ≠ 0 := by omega
    have hle : S.orderEmbOfFin rfl k ≤ jpSubLo S i := by
      dsimp only [jpSubLo]; rw [dite_eq_right hi0]
      exact (S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [hx.1]
  · have hip : i.1 < S.card := lt_of_le_of_lt hge k.isLt
    have hle : jpSubHi S i ≤ S.orderEmbOfFin rfl k := by
      dsimp only [jpSubHi]; rw [dite_eq_left hip]
      exact (S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hge)
    linarith [hx.2]

private lemma jpSub_mem_of_notMem {S : Finset ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hxS : x ∉ S) : ∃ i : Fin (S.card + 1), x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i) := by
  classical
  let e := S.orderEmbOfFin rfl
  let A : Finset (Fin S.card) := Finset.univ.filter (fun k : Fin S.card ↦ x < e k)
  by_cases hA : A.Nonempty
  · let k₀ := A.min' hA
    refine ⟨k₀.castSucc, ?_, ?_⟩
    · dsimp only [jpSubLo, Fin.val_castSucc]
      split_ifs with hk0
      · exact hx.1
      · let k' : Fin S.card := ⟨k₀.1 - 1, by omega⟩
        have hlt_k₀ : k' < k₀ := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hk'A : k' ∉ A := fun hk' ↦ hlt_k₀.not_ge (Finset.min'_le A k' hk')
        have hle : e k' ≤ x :=
          not_lt.mp fun hlt ↦ hk'A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_of_le_of_ne hle fun heq ↦ hxS (heq ▸ Finset.orderEmbOfFin_mem S rfl k')
    · dsimp only [jpSubHi, Fin.val_castSucc]
      split_ifs with hlt
      · exact (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
      · exact absurd k₀.isLt hlt
  · refine ⟨Fin.last S.card, ?_, ?_⟩
    · dsimp only [jpSubLo, Fin.val_last]
      split_ifs with h0
      · exact hx.1
      · let k' : Fin S.card := ⟨S.card - 1, by omega⟩
        have hk'A : k' ∉ A := fun hk' ↦ hA ⟨k', hk'⟩
        have hle : e k' ≤ x :=
          not_lt.mp fun hlt ↦ hk'A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_of_le_of_ne hle fun heq ↦ hxS (heq ▸ Finset.orderEmbOfFin_mem S rfl k')
    · dsimp only [jpSubHi, Fin.val_last]
      split_ifs with hlt
      · omega
      · exact hx.2

private lemma jpSub_prod_sign_pos {S : Finset ℝ} {τ : Fin (S.card + 1) → ℝ}
    (hτ : ∀ i, τ i ∈ ({1, -1} : Set ℝ)) (hflip : ∀ k : Fin S.card, τ k.castSucc ≠ τ k.succ)
    {f : ℝ → ℝ} (hf : ∀ i x, x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i) → 0 < τ i * f x)
    (i : Fin (S.card + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i)) :
    0 < τ (Fin.last S.card) * f x * ∏ s ∈ S, (x - s) := by
  classical
  let e := S.orderEmbOfFin rfl
  have hS_eq : S = Finset.univ.image e := by
    ext s; simp [e, mem_finset_iff_exists_orderEmbOfFin]
  have hprod_eq : (∏ s ∈ S, (x - s)) = ∏ k : Fin S.card, (x - e k) := by
    conv_lhs => rw [hS_eq]
    exact Finset.prod_image fun _ _ _ _ h ↦ e.injective h
  let C_lt := Finset.univ.filter (fun k : Fin S.card ↦ k.1 < i.1)
  let C_ge := Finset.univ.filter (fun k : Fin S.card ↦ i.1 ≤ k.1)
  have hpart : (∏ k : Fin S.card, (x - e k)) =
      (∏ k ∈ C_lt, (x - e k)) * (∏ k ∈ C_ge, (x - e k)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin S.card ↦ k.1 < i.1)]
    congr 2; ext k; simp [C_ge]
  have hlt_pos : 0 < ∏ k ∈ C_lt, (x - e k) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hki : k.1 < i.1 := (Finset.mem_filter.mp hk).2
    have hi0 : i.1 ≠ 0 := by omega
    have hle : e k ≤ jpSubLo S i := by
      dsimp only [jpSubLo]; rw [dite_eq_right hi0]
      exact e.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [hx.1]
  have hge_pos : 0 < ∏ k ∈ C_ge, (e k - x) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hik : i.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hip : i.1 < S.card := lt_of_le_of_lt hik k.isLt
    have hle : jpSubHi S i ≤ e k := by
      dsimp only [jpSubHi]; rw [dite_eq_left hip]
      exact e.monotone (Fin.mk_le_mk.mpr hik)
    linarith [hx.2]
  have hcard_ge : C_ge.card = S.card - i.1 := by
    have himg : C_ge.image Fin.val = Finset.Ico i.1 S.card := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        C_ge]
      exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ ⟨hk, k.isLt⟩, fun hm ↦ ⟨⟨m, hm.2⟩, hm.1, rfl⟩⟩
    rw [← Finset.card_image_of_injective C_ge Fin.val_injective, himg, Nat.card_Ico]
  have hsq : τ (Fin.last S.card) * τ (Fin.last S.card) = 1 := by
    rcases hτ (Fin.last S.card) with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hprod_eq, hpart, prod_sub_swap_sign C_ge e x, hcard_ge,
    sign_alternating_eq τ hτ hflip i]
  have hrew : τ (Fin.last S.card) * f x *
        ((∏ k ∈ C_lt, (x - e k)) * (τ i * τ (Fin.last S.card) * ∏ k ∈ C_ge, (e k - x))) =
      (τ (Fin.last S.card) * τ (Fin.last S.card)) *
        ((∏ k ∈ C_lt, (x - e k)) * (∏ k ∈ C_ge, (e k - x))) * (τ i * f x) := by ring
  rw [hrew, hsq, one_mul]
  exact mul_pos (mul_pos hlt_pos hge_pos) (hf i x hx)

private lemma exists_sign_odd_roots_Ioo {Q : ℝ[X]} (hQ : Q ≠ 0)
    [DecidablePred fun x ↦ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd (Q.rootMultiplicity x)] :
    let S := Q.roots.toFinset.filter (fun x ↦ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd (Q.rootMultiplicity x))
    ∃ ε : ℝ,
      ε ∈ ({1, -1} : Set ℝ) ∧
        (∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.eval s = 0) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ε * Q.eval x * ∏ s ∈ S, (x - s)) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, Q.eval x ≠ 0 → 0 < ε * Q.eval x * ∏ s ∈ S, (x - s)) := by
  classical
  intro S
  obtain ⟨q, hqp, _, hqroots⟩ := Q.exists_prod_multiset_X_sub_C_mul
  have hQfac : Q = (∏ r ∈ Q.roots.toFinset, (X - C r) ^ Q.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hQ (by rw [hQfac, hq0, mul_zero])
  set A : Finset ℝ := Q.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)
  set B : Finset ℝ := Q.roots.toFinset.filter (· ∉ Set.Ioo (0 : ℝ) 1)
  have hSA : S ⊆ A := fun r hr ↦ by
    simp only [S, A, Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
  let R₀ : ℝ[X] := (∏ r ∈ B, (X - C r) ^ Q.rootMultiplicity r) * q
  have hR₀_no_roots : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R₀.eval x ≠ 0 := fun x hx hR₀x ↦ by
    rw [eval_mul, eval_prod] at hR₀x
    rcases mul_eq_zero.mp hR₀x with hB0 | hq0
    · obtain ⟨r, hrB, hr0⟩ := Finset.prod_eq_zero_iff.mp hB0
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      have hxr := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0); subst hxr
      exact (Finset.mem_filter.mp hrB).2 hx
    · have hmem := (mem_roots hqne).mpr hq0; rw [hqroots] at hmem
      exact Multiset.notMem_zero x hmem
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    eval_constant_sign_Ioo zero_lt_one R₀.continuous.continuousOn hR₀_no_roots
  let Qsq : ℝ → ℝ := fun x ↦ ∏ r ∈ A, (x - r) ^ (Q.rootMultiplicity r - if r ∈ S then 1 else 0)
  have hQ_eq : ∀ x : ℝ, Q.eval x = Qsq x * (∏ r ∈ S, (x - r)) * R₀.eval x := fun x ↦ by
    have hQev : Q.eval x = (∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) * R₀.eval x := by
      have hAB : ∏ r ∈ Q.roots.toFinset, (X - C r) ^ Q.rootMultiplicity r =
          (∏ r ∈ A, (X - C r) ^ Q.rootMultiplicity r) *
            ∏ r ∈ B, (X - C r) ^ Q.rootMultiplicity r := by
        simpa only [A, B] using
          (Finset.prod_filter_mul_prod_filter_not Q.roots.toFinset (· ∈ Set.Ioo (0 : ℝ) 1)
            (fun r ↦ (X - C r) ^ Q.rootMultiplicity r)).symm
      conv_lhs => rw [hQfac, hAB, mul_assoc]
      simp only [R₀, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hSprod : ∏ r ∈ S, (x - r) = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA fun r _ hrS ↦ by simp [hrS]]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [hQev, hSprod]; congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_add]
    by_cases hrS : r ∈ S
    · have hpos : 1 ≤ Q.rootMultiplicity r := (rootMultiplicity_pos hQ).mpr
        ((mem_roots hQ).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hSA hrS)).1))
      simp [hrS, Nat.sub_add_cancel hpos]
    · simp [hrS]
  have heven_exp : ∀ r ∈ A, Even (Q.rootMultiplicity r - if r ∈ S then 1 else 0) := fun r hr ↦ by
    by_cases hodd : Odd (Q.rootMultiplicity r)
    · have hrS : r ∈ S := by
        simp only [S, A, Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]; obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    · have hrS : r ∉ S := fun h ↦ hodd (Finset.mem_filter.mp h).2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, Nat.sub_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hQsq_nonneg : ∀ x : ℝ, 0 ≤ Qsq x := fun x ↦
    Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hprod_fac : ∀ x : ℝ, ε * Q.eval x * ∏ s ∈ S, (x - s) =
      Qsq x * ((∏ s ∈ S, (x - s)) * (∏ s ∈ S, (x - s))) * (ε * R₀.eval x) := fun x ↦ by
    rw [hQ_eq x]; ring
  refine ⟨ε, hε_mem, fun s hs ↦ ?_, fun x hx ↦ ?_, fun x hx hQx ↦ ?_⟩
  · have hmem := Finset.mem_filter.mp hs
    exact ⟨hmem.2.1, (mem_roots hQ).mp (Multiset.mem_toFinset.mp hmem.1)⟩
  · rw [hprod_fac x]
    exact mul_nonneg (mul_nonneg (hQsq_nonneg x) (mul_self_nonneg _)) (hε_pos x hx).le
  · rw [hprod_fac x]
    have hQsq_pos : 0 < Qsq x := Finset.prod_pos fun r hr ↦ lt_of_le_of_ne
      ((heven_exp r hr).pow_nonneg (x - r))
      (pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ by
        subst h
        exact hQx ((mem_roots hQ).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)))).symm
    have hS_ne : (∏ s ∈ S, (x - s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs ↦ sub_ne_zero.mpr fun h ↦ by
        subst h
        exact hQx ((mem_roots hQ).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs).1))
    exact mul_pos (mul_pos hQsq_pos (mul_self_pos.mpr hS_ne)) (hε_pos x hx)

/-- **Sign-flip root subset of a nonzero polynomial on `(0, 1)`**: for any nonzero `Q : ℝ[X]`,
there exist a sign `ε ∈ {1, -1}` and a finite set `S ⊆ Set.Ioo 0 1` of roots of `Q` such that
`0 ≤ ε * Q.eval x * ∏ s ∈ S, (x - s)` on `Set.Ioo 0 1`, with strict inequality wherever
`Q.eval x ≠ 0`. -/
theorem exists_sign_flip_roots_Ioo_of_poly {Q : ℝ[X]} (hQ : Q ≠ 0) :
    ∃ (ε : ℝ) (S : Finset ℝ),
      ε ∈ ({1, -1} : Set ℝ) ∧
        (∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.eval s = 0) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ε * Q.eval x * ∏ s ∈ S, (x - s)) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, Q.eval x ≠ 0 → 0 < ε * Q.eval x * ∏ s ∈ S, (x - s)) := by
  classical
  obtain ⟨ε, hε, hS, hnonneg, hpos⟩ := exists_sign_odd_roots_Ioo hQ
  exact ⟨ε, _, hε, hS, hnonneg, hpos⟩

private lemma exists_nonzero_atSystem_vanishing_on {r : ℕ} (α : Fin r → ℝ) (n : Fin r → ℕ)
    {Z : Finset ℝ} (hZ_card : Z.card < ∑ j, n j) :
    ∃ A : Fin r → ℝ[X],
      HasTypeIDegreeBound n A ∧ A ≠ 0 ∧
        ∀ z ∈ Z, ∑ j, (A j).eval z * z ^ α j = 0 := by
  classical
  let ι := Σ j : Fin r, Fin (n j)
  let polyOf : (ι → ℝ) → Fin r → ℝ[X] := fun c j ↦
    ∑ k : Fin (n j), C (c ⟨j, k⟩) * X ^ (k : ℕ)
  have hpoly_add (u v : ι → ℝ) (j : Fin r) : polyOf (u + v) j = polyOf u j + polyOf v j := by
    simp only [polyOf, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hpoly_smul (a : ℝ) (c : ι → ℝ) (j : Fin r) : polyOf (a • c) j = a • polyOf c j := by
    simp only [polyOf, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let ev : (ι → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun c z ↦ ∑ j : Fin r, (polyOf c j).eval (z : ℝ) * (z : ℝ) ^ α j
      map_add' := fun u v ↦ by
        ext z
        simp only [Pi.add_apply, hpoly_add, eval_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext z
        simp only [Pi.smul_apply, hpoly_smul, eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum] }
  have hfin_V : Module.finrank ℝ (ι → ℝ) = ∑ j : Fin r, n j := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [ι]
  have hfin_Z : Module.finrank ℝ (Z → ℝ) = Z.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hlt : Module.finrank ℝ (Z → ℝ) < Module.finrank ℝ (ι → ℝ) := by
    rw [hfin_V, hfin_Z]; exact hZ_card
  have hker : LinearMap.ker ev ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hlt
  obtain ⟨v, hv⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hker)
  let c : ι → ℝ := v
  have hc_mem : c ∈ LinearMap.ker ev := v.2
  have hc_ne : c ≠ 0 := Subtype.coe_ne_coe.mpr hv
  refine ⟨polyOf c, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hnj : n j = 0
    · exfalso
      apply hj
      simp only [polyOf]
      exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hnj ▸ k)
    · have hle : (polyOf c j).natDegree ≤ n j - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
  · intro hA0
    apply hc_ne
    ext ⟨j, k⟩
    have hj0 := congrArg (fun P : ℝ[X] ↦ P.coeff (k : ℕ)) (congrFun hA0 j)
    rw [Pi.zero_apply, coeff_zero] at hj0
    simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] at hj0
    simpa using hj0
  · intro z hz
    exact congrFun (LinearMap.mem_ker.mp hc_mem) ⟨z, hz⟩

/-- **AT-system sign-matching theorem on `(0, 1)`**: for pairwise non-integer-separated
exponents `α : Fin r → ℝ` (`α i - α j ∉ ℤ` for `i ≠ j`) and any finite set
`S ⊆ Set.Ioo (0 : ℝ) 1` with `S.card < ∑ j, n j`, there exists a nonzero polynomial tuple
`A : Fin r → ℝ[X]` satisfying `HasTypeIDegreeBound n A` whose linear form
`x ↦ ∑ j, (A j).eval x * x ^ α j` vanishes on `S` and strictly matches the sign of
`∏ s ∈ S, (x - s)` on `Set.Ioo (0 : ℝ) 1 \ S`. -/
theorem exists_atSystem_sign_match_Ioo {r : ℕ} (α : Fin r → ℝ)
    (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k) (n : Fin r → ℕ)
    {S : Finset ℝ} (hS_ioo : ∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1) (hS_card : S.card < ∑ j, n j) :
    ∃ A : Fin r → ℝ[X],
      HasTypeIDegreeBound n A ∧ A ≠ 0 ∧
        (∀ s ∈ S, ∑ j, (A j).eval s * s ^ α j = 0) ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ S →
          0 < (∑ j, (A j).eval x * x ^ α j) * ∏ s ∈ S, (x - s) := by
  classical
  set M := ∑ j, n j
  set d := (M - 1) - S.card
  let T : Finset ℝ := (Finset.range d).image (fun k : ℕ ↦ (2 : ℝ) + k)
  have hT_inj : Function.Injective (fun k : ℕ ↦ (2 : ℝ) + k) := fun a b hab ↦
    Nat.cast_injective (add_left_cancel hab)
  have hT_card : T.card = d := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_range]
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rcases Finset.mem_image.mp hxT with ⟨k, _, rfl⟩
    have hx1 : (2 : ℝ) + k < 1 := (hS_ioo _ hxS).2
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hST_card : (S ∪ T).card < M := by
    rw [Finset.card_union_of_disjoint hST_disj, hT_card]
    omega
  obtain ⟨A₀, hdeg₀, hA₀, hA₀_vanish⟩ := exists_nonzero_atSystem_vanishing_on α n hST_card
  let f : ℝ → ℝ := fun x ↦ ∑ j, (A₀ j).eval x * x ^ α j
  have hf_vanish_S : ∀ s ∈ S, f s = 0 := fun s hs ↦
    hA₀_vanish s (Finset.mem_union_left T hs)
  have hf_no_zero_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ S → f x ≠ 0 := by
    intro x hx hxS hfx
    have hxT : x ∉ T := fun hxT ↦ by
      rcases Finset.mem_image.mp hxT with ⟨k, _, rfl⟩
      linarith [hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hxST : x ∉ S ∪ T := by simp [hxS, hxT]
    have hlt := atSystem_jacobiPineiro_sum_multiplicity_Ioi_lt hα_diff hdeg₀ hA₀
      (S := insert x (S ∪ T)) (μ := fun _ ↦ 1) fun z hz ↦ by
        have hzIoi : z ∈ Set.Ioi (0 : ℝ) := by
          rcases Finset.mem_insert.mp hz with rfl | hzST
          · exact hx.1
          · rcases Finset.mem_union.mp hzST with hzS | hzT
            · exact (hS_ioo z hzS).1
            · rcases Finset.mem_image.mp hzT with ⟨k, _, rfl⟩
              exact Set.mem_Ioi.mpr (by positivity)
        refine ⟨hzIoi, fun m hm ↦ ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        rcases Finset.mem_insert.mp hz with rfl | hzST
        · simpa using hfx
        · simpa using hA₀_vanish z hzST
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hxST,
      Finset.card_union_of_disjoint hST_disj, hT_card] at hlt
    omega
  have hf_deriv_ne : ∀ s ∈ S, deriv f s ≠ 0 := by
    intro s hs hds
    let μ : ℝ → ℕ := fun z ↦ if z = s then 2 else 1
    have hlt := atSystem_jacobiPineiro_sum_multiplicity_Ioi_lt hα_diff hdeg₀ hA₀
      (S := S ∪ T) (μ := μ) fun z hz ↦ by
        have hzIoi : z ∈ Set.Ioi (0 : ℝ) := by
          rcases Finset.mem_union.mp hz with hzS | hzT
          · exact (hS_ioo z hzS).1
          · rcases Finset.mem_image.mp hzT with ⟨k, _, rfl⟩
            exact Set.mem_Ioi.mpr (by positivity)
        refine ⟨hzIoi, fun m hm ↦ ?_⟩
        by_cases hzs : z = s
        · subst hzs
          have hm2 : m = 0 ∨ m = 1 := by
            dsimp only [μ] at hm; rw [ite_eq_left rfl] at hm; omega
          rcases hm2 with rfl | rfl
          · simpa using hf_vanish_S z hs
          · simpa [iteratedDeriv_one] using hds
        · have hm0 : m = 0 := by
            dsimp only [μ] at hm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzs)] at hm
            omega
          subst hm0; simpa using hA₀_vanish z hz
    have hsum : ∑ z ∈ S ∪ T, μ z = M := by
      have hsST : s ∈ S ∪ T := Finset.mem_union_left T hs
      have hrewrite : ∑ z ∈ S ∪ T, μ z = ∑ z ∈ S ∪ T, (1 + if z = s then 1 else 0) :=
        Finset.sum_congr rfl fun z _ ↦ by dsimp only [μ]; split_ifs <;> simp
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hsST h),
        Finset.card_union_of_disjoint hST_disj, hT_card]
      omega
    omega
  have hf_cont : ContinuousOn f (Set.Ioo 0 1) :=
    (contDiffOn_atSystem_Ioi α A₀ 0).continuousOn.mono Set.Ioo_subset_Ioi_self
  have hno_zero (i : Fin (S.card + 1)) :
      ∀ x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i), f x ≠ 0 := fun x hx ↦
    hf_no_zero_Ioo x (jpSub_Ioo_subset hS_ioo i hx) (jpSub_notMem_of_mem hx)
  have hτ_ex : ∀ i : Fin (S.card + 1),
      ∃ τ ∈ ({1, -1} : Set ℝ), ∀ x ∈ Set.Ioo (jpSubLo S i) (jpSubHi S i), 0 < τ * f x :=
    fun i ↦ eval_constant_sign_Ioo (jpSubLo_lt_jpSubHi hS_ioo i)
      (hf_cont.mono (jpSub_Ioo_subset hS_ioo i)) (hno_zero i)
  choose τ hτ_mem hτ_pos using hτ_ex
  let e := S.orderEmbOfFin rfl
  have hτ_flip : ∀ k : Fin S.card, τ k.castSucc ≠ τ k.succ := by
    intro k heq
    have hlo_lt : jpSubLo S k.castSucc < e k := by
      dsimp only [jpSubLo, Fin.val_castSucc]; split_ifs
      · exact (hS_ioo _ (Finset.orderEmbOfFin_mem S rfl k)).1
      · exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlt_hi : e k < jpSubHi S k.succ := by
      dsimp only [jpSubHi, Fin.val_succ]; split_ifs
      · exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · exact (hS_ioo _ (Finset.orderEmbOfFin_mem S rfl k)).2
    have hmin : IsLocalMin (fun y ↦ τ k.castSucc * f y) (e k) := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hlo_lt, hlt_hi⟩) fun y hy ↦ ?_
      have hfk0 : f (e k) = 0 := hf_vanish_S _ (Finset.orderEmbOfFin_mem S rfl k)
      dsimp only; rw [hfk0, mul_zero]
      rcases lt_trichotomy y (e k) with hlt | rfl | hgt
      · have hyhi : y < jpSubHi S k.castSucc := by
          dsimp only [jpSubHi, Fin.val_castSucc]; rw [dite_eq_left k.isLt]; exact hlt
        exact (hτ_pos k.castSucc y ⟨hy.1, hyhi⟩).le
      · rw [hfk0, mul_zero]
      · have hylo : jpSubLo S k.succ < y := by
          dsimp only [jpSubLo]; rw [dite_eq_right (by simp : (k.succ).1 ≠ 0)]; exact hgt
        rw [heq]; exact (hτ_pos k.succ y ⟨hylo, hy.2⟩).le
    have hdiff : DifferentiableAt ℝ f (e k) :=
      ((contDiffOn_atSystem_Ioi α A₀ 1).contDiffAt
        (isOpen_Ioi.mem_nhds (hS_ioo _ (Finset.orderEmbOfFin_mem S rfl k)).1)).differentiableAt
        one_ne_zero
    have hder0 := hmin.hasDerivAt_eq_zero (hdiff.hasDerivAt.const_mul (τ k.castSucc))
    have hτ_ne : τ k.castSucc ≠ 0 := by
      rcases hτ_mem k.castSucc with h1 | h1 <;> rw [h1] <;> norm_num
    exact hf_deriv_ne (e k) (Finset.orderEmbOfFin_mem S rfl k)
      ((mul_eq_zero.mp hder0).resolve_left hτ_ne)
  let τL := τ (Fin.last S.card)
  have hτL_mem := hτ_mem (Fin.last S.card)
  have hτL_ne : τL ≠ 0 := by
    rcases hτL_mem with h1 | h1 <;> dsimp only [τL] <;> rw [h1] <;> norm_num
  refine ⟨τL • A₀, hdeg₀.smul τL, smul_ne_zero hτL_ne hA₀, ?_, ?_⟩
  · intro s hs
    have hsmul : ∑ j, ((τL • A₀) j).eval s * s ^ α j = τL * f s := by
      simp only [f, Pi.smul_apply, eval_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsmul, hf_vanish_S s hs, mul_zero]
  · intro x hx hxS
    obtain ⟨i, hi⟩ := jpSub_mem_of_notMem hx hxS
    have hsmul : ∑ j, ((τL • A₀) j).eval x * x ^ α j = τL * f x := by
      simp only [f, Pi.smul_apply, eval_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsmul]
    exact jpSub_prod_sign_pos hτ_mem hτ_flip hτ_pos i hi

/-- **Lower bound on sign-flip root count from Jacobi–Piñeiro orthogonality**: if `Q : ℝ[X]` is
nonzero, orthogonal on `[0, 1]` to `x ^ k * jacobiPineiroWeight (α j) β` for all `j` and `k < n j`,
and `S ⊆ Set.Ioo 0 1` is any sign-matching root set of `Q`, then `∑ j, n j ≤ S.card`. -/
theorem atSystem_jacobiPineiro_sign_card_ge_of_ortho {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {Q : ℝ[X]} (hQ : Q ≠ 0) {ε : ℝ} {S : Finset ℝ}
    (hS_ioo : ∀ s ∈ S, s ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.eval s = 0)
    (hsign : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ε * Q.eval x * ∏ s ∈ S, (x - s))
    (hsign_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Q.eval x ≠ 0 → 0 < ε * Q.eval x * ∏ s ∈ S, (x - s))
    (hortho : ∀ j, ∀ k < n j,
      ∫ x in Set.Icc (0 : ℝ) 1, Q.eval x * x ^ k * jacobiPineiroWeight (α j) β x = 0) :
    ∑ j, n j ≤ S.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hdeg, _, _, hA_sign⟩ :=
    exists_atSystem_sign_match_Ioo α hα_diff n (fun s hs ↦ (hS_ioo s hs).1) hlt
  let f : ℝ → ℝ := fun x ↦ ∑ j, (A j).eval x * x ^ α j
  let g : ℝ → ℝ := fun x ↦ ε * Q.eval x * f x * (1 - x) ^ β
  have hg_eq : g = fun x ↦ ∑ j, ε * (Q.eval x * (A j).eval x * jacobiPineiroWeight (α j) β x) := by
    ext x
    simp only [g, f, jacobiPineiroWeight, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j : Fin r,
      IntegrableOn
          (fun x ↦ ε * (Q.eval x * (A j).eval x * jacobiPineiroWeight (α j) β x))
          (Set.Icc 0 1) ∧
        ∫ x in Set.Icc (0 : ℝ) 1,
          ε * (Q.eval x * (A j).eval x * jacobiPineiroWeight (α j) β x) = 0 := by
    intro j
    by_cases hAj0 : A j = 0
    · simp [hAj0]
    · have hAj_lt : (A j).natDegree < n j := Nat.lt_of_succ_le (hdeg j hAj0)
      have hterm : (fun x ↦ ε * (Q.eval x * (A j).eval x * jacobiPineiroWeight (α j) β x)) =
          fun x ↦ ∑ i ∈ Finset.range ((A j).natDegree + 1),
            (ε * (A j).coeff i) * (Q.eval x * x ^ i * jacobiPineiroWeight (α j) β x) := by
        ext x
        rw [(A j).eval_eq_sum_range x, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hint_term : ∀ i ∈ Finset.range ((A j).natDegree + 1),
          IntegrableOn
            (fun x ↦ (ε * (A j).coeff i) * (Q.eval x * x ^ i * jacobiPineiroWeight (α j) β x))
            (Set.Icc 0 1) := fun i _ ↦
        (integrableOn_poly_mul_jacobiPineiroWeight (hα j) hβ Q i).const_mul _
      rw [hterm]
      refine ⟨integrable_finsetSum _ hint_term, ?_⟩
      rw [integral_finsetSum _ hint_term]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < n j :=
        lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hAj_lt)
      rw [integral_const_mul, hortho j i hi_lt, mul_zero]
  have hg_int_Ioo : IntegrableOn g (Set.Ioo 0 1) := by
    rw [hg_eq]
    exact IntegrableOn.mono_set
      (integrable_finsetSum _ fun j _ ↦ (hint_j j).1) Set.Ioo_subset_Icc_self
  have hg_int_zero_Ioo : ∫ x in Set.Ioo (0 : ℝ) 1, g x = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, hg_eq,
      integral_finsetSum _ fun j _ ↦ (hint_j j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hint_j j).2
  have hg_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    have hbeta : 0 < (1 - x) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β
    by_cases hxS : x ∈ S
    · simp [g, (hS_ioo x hxS).2]
    · have hp_ne : (∏ s ∈ S, (x - s)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s hs ↦ sub_ne_zero.mpr fun h ↦ hxS (h ▸ hs)
      have hp_sq : 0 < (∏ s ∈ S, (x - s)) * (∏ s ∈ S, (x - s)) := mul_self_pos.mpr hp_ne
      have hprod : 0 ≤ (ε * Q.eval x * f x) *
          ((∏ s ∈ S, (x - s)) * (∏ s ∈ S, (x - s))) := by
        rw [show (ε * Q.eval x * f x) * ((∏ s ∈ S, (x - s)) * (∏ s ∈ S, (x - s))) =
          (ε * Q.eval x * ∏ s ∈ S, (x - s)) * (f x * ∏ s ∈ S, (x - s)) from by ring]
        exact mul_nonneg (hsign x hx) (hA_sign x hx hxS).le
      exact mul_nonneg (nonneg_of_mul_nonneg_left hprod hp_sq) hbeta.le
  obtain ⟨c, hcIoo, hc_not_root⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hQc : Q.eval c ≠ 0 := fun hc0 ↦
    hc_not_root (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr hc0))
  have hcS : c ∉ S := fun hcS ↦ hQc (hS_ioo c hcS).2
  have hgc_pos : 0 < g c := by
    have hprod : 0 < (ε * Q.eval c * f c) *
        ((∏ s ∈ S, (c - s)) * (∏ s ∈ S, (c - s))) := by
      rw [show (ε * Q.eval c * f c) * ((∏ s ∈ S, (c - s)) * (∏ s ∈ S, (c - s))) =
        (ε * Q.eval c * ∏ s ∈ S, (c - s)) * (f c * ∏ s ∈ S, (c - s)) from by ring]
      exact mul_pos (hsign_pos c hcIoo hQc) (hA_sign c hcIoo hcS)
    exact mul_pos (pos_of_mul_pos_left hprod (mul_self_nonneg _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hcIoo.2) β)
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
    (((continuous_const.mul Q.continuous).continuousOn).mul
      ((contDiffOn_atSystem_Ioi α A 0).continuousOn.mono Set.Ioo_subset_Ioi_self)).mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const
        fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne')
  have hnhds : Set.Ioo (0 : ℝ) 1 ∩ g ⁻¹' Set.Ioi 0 ∈ 𝓝 c :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hcIoo)
      ((hg_cont.continuousAt (isOpen_Ioo.mem_nhds hcIoo)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hgc_pos))
  obtain ⟨U, hU_sub, hU_open, hcU⟩ := mem_nhds_iff.mp hnhds
  have hvol_pos : 0 < volume (Function.support g ∩ Set.Ioo 0 1) := by
    refine lt_of_lt_of_le (hU_open.measure_pos volume ⟨c, hcU⟩) (measure_mono fun x hx ↦ ?_)
    exact ⟨ne_of_gt (hU_sub hx).2, (hU_sub hx).1⟩
  have hint_pos := (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nonneg) hg_int_Ioo).mpr hvol_pos
  linarith

/-- **Odd-multiplicity root-count lower bound from Jacobi–Piñeiro orthogonality**: any nonzero
polynomial `Q : ℝ[X]` orthogonal on `[0, 1]` to `x ^ k * jacobiPineiroWeight (α j) β` for all `j`
and `k < n j` has at least `∑ j, n j` distinct odd-multiplicity roots in `Set.Ioo 0 1`. -/
theorem le_card_roots_filter_odd_of_ortho_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hortho : ∀ j, ∀ k < n j,
      ∫ x in Set.Icc (0 : ℝ) 1, Q.eval x * x ^ k * jacobiPineiroWeight (α j) β x = 0)
    [DecidablePred fun x ↦ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd (Q.rootMultiplicity x)] :
    ∑ j, n j ≤ (Q.roots.toFinset.filter
      (fun x ↦ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd (Q.rootMultiplicity x))).card := by
  obtain ⟨ε, _, hS_ioo, hsign, hsign_pos⟩ := exists_sign_odd_roots_Ioo hQ
  exact atSystem_jacobiPineiro_sign_card_ge_of_ortho hα hα_diff hβ hQ hS_ioo hsign hsign_pos hortho

/-- **Root-count lower bound from Jacobi–Piñeiro orthogonality**: any nonzero polynomial `Q : ℝ[X]`
orthogonal on `[0, 1]` to `x ^ k * jacobiPineiroWeight (α j) β` for all `j` and `k < n j` has
at least `∑ j, n j` distinct roots in `Set.Ioo 0 1`. -/
theorem le_card_roots_Ioo_of_ortho_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hortho : ∀ j, ∀ k < n j,
      ∫ x in Set.Icc (0 : ℝ) 1, Q.eval x * x ^ k * jacobiPineiroWeight (α j) β x = 0) :
    ∑ j, n j ≤ (Q.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card := by
  classical
  refine (le_card_roots_filter_odd_of_ortho_jacobiPineiro hα hα_diff hβ hQ hortho).trans ?_
  exact Finset.card_le_card fun s hs ↦ by
    simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩

/-- **Jacobi–Piñeiro kernel triviality**: if `-1 < α j`, `-1 < β`, `α i - α j ∉ ℤ` for
`i ≠ j`, and a polynomial `Q : ℝ[X]` of degree `< ∑ j, n j` is orthogonal to `x ^ k` with
respect to `jacobiPineiroWeight (α j) β` on `[0, 1]` for all `j` and `k < n j`, then `Q = 0`. -/
theorem eq_zero_of_ortho_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree < ∑ j, n j)
    (hortho : ∀ j, ∀ k < n j,
      ∫ x in Set.Icc (0 : ℝ) 1, Q.eval x * x ^ k * jacobiPineiroWeight (α j) β x = 0) :
    Q = 0 := by
  by_contra hQ0
  have hge := le_card_roots_Ioo_of_ortho_jacobiPineiro hα hα_diff hβ hQ0 hortho
  have hle : (Q.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card ≤ Q.natDegree :=
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans (card_roots' Q))
  omega

end PaperLib.Polynomial

end
