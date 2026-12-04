module

public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSet
public import PaperLib.Dynamics.NilfactorGowers.ShortStepBounds
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump
public import PaperLib.Dynamics.NilfactorGowers.WeylPrimeArcs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient

/-!
# Unified Arithmetic Multipliers, Canonical Rationals, and Ionescu–Wainger Shells

This module bridges `MajorArcApprox`, `WeylPrimeArcs`, and `MultiFreqSet`, providing a unified
interface for both polynomial (`isPrime = false`) and von Mangoldt (`isPrime = true`) averages:

1. **Unified definitions & exact bridges**: `arithMult`, `arithGauss`, `arithAvg`, `qDen`,
   `canonNum`, `arithGaussAt`, and `iwShell`, with exact identities linking `MajorArcApprox` to
   `CompleteGaussDecay`/`WeylPrimeArcs`.
2. **Canonical primitive rational representation**: every `θ : Fin d → ℚ` is written uniquely as
   `canonNum θ / qDen θ` with `gcd(qDen θ, canonNum θ) = 1`, giving uniform Gauss-sum decay
   `‖arithGaussAt d isPrime θ‖ ≤ C * (qDen θ)^(-σ)`.
3. **Unified major-arc and minor-arc bounds** at the common threshold `(log N)^M` for both
   polynomial and von Mangoldt multipliers.
4. **Monotonicity, disjoint shell decomposition, and support separation** of `iwSet d N ρ` and
   `iwShell d ρ s`, plus exact algebraic product identities for separated `smoothBump` sums.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory
open MeasureTheory.IonescuWainger MeasureTheory.LatticeTransference
open MeasureTheory.MajorArcApprox MeasureTheory.ShortStepBounds
open MeasureTheory.GaussSampling MeasureTheory.WeylPrimeArcs

namespace MeasureTheory.PolyArcBridge

/-! ### 1. Unified Arithmetic Multipliers, Canonical Rationals, and Shells -/

/-- Unified discrete Fourier multiplier: `polyMult` (`false`) or `vonMangoldtMult` (`true`). -/
noncomputable def arithMult (d : ℕ) (isPrime : Bool) (N : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  if isPrime then vonMangoldtMult d N ξ else polyMult d N ξ

@[simp]
theorem arithMult_false (d N : ℕ) (ξ : Fin d → ℝ) :
    arithMult d false N ξ = polyMult d N ξ := rfl

@[simp]
theorem arithMult_true (d N : ℕ) (ξ : Fin d → ℝ) :
    arithMult d true N ξ = vonMangoldtMult d N ξ := rfl

/-- Unified complete Gauss sum: `polyGaussSum` (`false`) or `primeGaussSum` (`true`). -/
noncomputable def arithGauss (d : ℕ) (isPrime : Bool) (q : ℕ) (a : Fin d → ℤ) : ℂ :=
  if isPrime then primeGaussSum d q a else polyGaussSum d q a

@[simp]
theorem arithGauss_false (d q : ℕ) (a : Fin d → ℤ) :
    arithGauss d false q a = polyGaussSum d q a := rfl

@[simp]
theorem arithGauss_true (d q : ℕ) (a : Fin d → ℤ) :
    arithGauss d true q a = primeGaussSum d q a := rfl

/-- Unified lattice average on `ℤ^d`: `polyLatticeAvg` (`false`) or
`vonMangoldtLatticeAvg` (`true`). -/
noncomputable def arithAvg (d : ℕ) (isPrime : Bool) (N : ℕ)
    (g : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  if isPrime then vonMangoldtLatticeAvg d N g else polyLatticeAvg d N g

@[simp]
theorem arithAvg_false (d N : ℕ) (g : (Fin d → ℤ) → ℂ) :
    arithAvg d false N g = polyLatticeAvg d N g := rfl

@[simp]
theorem arithAvg_true (d N : ℕ) (g : (Fin d → ℤ) → ℂ) :
    arithAvg d true N g = vonMangoldtLatticeAvg d N g := rfl

/-- Least common denominator of a rational frequency vector `θ : Fin d → ℚ`. -/
def qDen {d : ℕ} (θ : Fin d → ℚ) : ℕ :=
  Finset.univ.lcm fun i ↦ (θ i).den

@[simp]
theorem qDen_zero (d : ℕ) : qDen (0 : Fin d → ℚ) = 1 :=
  Nat.eq_one_of_dvd_one (Finset.lcm_dvd fun _ _ ↦ by simp)

/-- Canonical integer numerator vector `a` with `θ i = a i / qDen θ` and `gcd(qDen θ, a) = 1`. -/
def canonNum {d : ℕ} (θ : Fin d → ℚ) : Fin d → ℤ :=
  fun i ↦ (θ i).num * ((qDen θ / (θ i).den : ℕ) : ℤ)

@[simp]
theorem canonNum_zero (d : ℕ) : canonNum (0 : Fin d → ℚ) = 0 := by
  ext i; simp [canonNum]

/-- Canonical arithmetic Gauss sum evaluated at a rational frequency `θ : Fin d → ℚ`. -/
noncomputable def arithGaussAt (d : ℕ) (isPrime : Bool) (θ : Fin d → ℚ) : ℂ :=
  arithGauss d isPrime (qDen θ) (canonNum θ)

/-- Fractional-part representative in `[0, 1)^d` of `a / q` modulo `ℤ^d`. -/
def fracRat {d : ℕ} (q : ℕ) (a : Fin d → ℤ) : Fin d → ℚ :=
  fun i ↦ ((a i % (q : ℤ) : ℤ) : ℚ) / (q : ℚ)

@[simp]
theorem fracRat_zero (d q : ℕ) : fracRat q (0 : Fin d → ℤ) = 0 := by
  ext i; simp [fracRat]

/-- Disjoint dyadic Ionescu–Wainger shells `R̃_0 = U_1^ρ`, `R̃_s = U_{2^s}^ρ \ U_{2^{s-1}}^ρ`. -/
noncomputable def iwShell (d : ℕ) (ρ : ℝ) (s : ℕ) : Finset (Fin d → ℚ) :=
  if s = 0 then iwSet d 1 ρ else iwSet d (2 ^ s) ρ \ iwSet d (2 ^ (s - 1)) ρ

@[simp]
theorem iwShell_zero (d : ℕ) (ρ : ℝ) : iwShell d ρ 0 = iwSet d 1 ρ := by
  simp [iwShell]

/-! ### 2. Exact Bridges Between `MajorArcApprox` and `CompleteGaussDecay` -/

private lemma exp_polyPhase_eq {d : ℕ} (t : ℝ) (ξ : Fin d → ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, t ^ (j.1 + 1) * ξ j : ℝ) : ℂ)) =
      CircleMethod.stdExp (polyPhase d ξ t) := by
  rw [CircleMethod.stdExp_def, polyPhase_def]

theorem polyMult_eq_inv_mul_polyExpSum (d N : ℕ) (ξ : Fin d → ℝ) :
    polyMult d N ξ = ((N : ℂ)⁻¹) * polyExpSum d N ξ := by
  rw [polyMult_apply, polyExpSum_def]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ exp_polyPhase_eq (n : ℝ) ξ

theorem vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum (d N : ℕ) (ξ : Fin d → ℝ) :
    vonMangoldtMult d N ξ = ((N : ℂ)⁻¹) * vonMangoldtPolyExpSum d N ξ := by
  rw [vonMangoldtMult_apply, vonMangoldtPolyExpSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [exp_polyPhase_eq (n : ℝ) ξ]

theorem contPolyMult_eq_polyOscInt (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) :
    contPolyMult d t ξ = polyOscInt d t ξ := by
  rw [contPolyMult_apply, polyOscInt_def]
  exact intervalIntegral.integral_congr fun u _ ↦ exp_polyPhase_eq (t * u) ξ

theorem polyGaussSum_eq_completePolySum (d q : ℕ) (a : Fin d → ℤ) :
    polyGaussSum d q a = completePolySum d q a := by
  rw [polyGaussSum_apply, completePolySum_def]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ exp_polyPhase_eq (r : ℝ) (fun j ↦ (a j : ℝ) / (q : ℝ))

theorem primeGaussSum_eq_primeCompletePolySum (d q : ℕ) (a : Fin d → ℤ) :
    primeGaussSum d q a = primeCompletePolySum d q a := by
  rw [primeGaussSum_apply, primeCompletePolySum_def]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ exp_polyPhase_eq (r : ℝ) (fun j ↦ (a j : ℝ) / (q : ℝ))

theorem arithAvg_eq_discMult {d N : ℕ} (isPrime : Bool) {g : (Fin d → ℤ) → ℂ}
    (hg : g.support.Finite) (m : Fin d → ℤ) :
    arithAvg d isPrime N g m = discMult (arithMult d isPrime N) g m := by
  cases isPrime
  · exact polyLatticeAvg_eq_discMult hg m
  · exact vonMangoldtLatticeAvg_eq_discMult hg m

theorem exists_eLpNorm_arithAvg_le (isPrime : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N : ℕ) {p : ℝ≥0∞}, 1 ≤ N → 1 ≤ p → p ≠ ⊤ →
      ∀ (g : (Fin d → ℤ) → ℂ),
        eLpNorm (arithAvg d isPrime N g) p Measure.count ≤
          ENNReal.ofReal C * eLpNorm g p Measure.count := by
  cases isPrime
  · refine ⟨1, zero_lt_one, fun d N {p} hN hp hpt g ↦ ?_⟩
    simpa [arithAvg_false] using eLpNorm_polyLatticeAvg_le hN hp hpt g
  · obtain ⟨C, hC, hbd⟩ := exists_eLpNorm_vonMangoldtLatticeAvg_le
    exact ⟨C, hC, fun d N {p} _ hp hpt g ↦ hbd d N hp hpt g⟩

theorem exists_norm_arithMult_le (isPrime : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N : ℕ) (ξ : Fin d → ℝ),
      ‖arithMult d isPrime N ξ‖ ≤ C := by
  cases isPrime
  · refine ⟨1, zero_lt_one, fun d N ξ ↦ ?_⟩
    rw [arithMult_false, polyMult_eq_inv_mul_polyExpSum, norm_mul, norm_inv,
      Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsum : ‖polyExpSum d N ξ‖ ≤ (N : ℝ) := by
        rw [polyExpSum_def]
        calc ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (polyPhase d ξ (n : ℝ))‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖CircleMethod.stdExp (polyPhase d ξ (n : ℝ))‖ :=
              norm_sum_le _ _
          _ = (N : ℝ) := by simp [CircleMethod.norm_stdExp, Nat.card_Icc]
      calc (N : ℝ)⁻¹ * ‖polyExpSum d N ξ‖ ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
  · obtain ⟨C, hC, hPNT⟩ := exists_vonMangoldt_sum_pnt_error
    refine ⟨4 * C + 2, by positivity, fun d N ξ ↦ ?_⟩
    rw [arithMult_true, vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum, norm_mul, norm_inv,
      Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; linarith
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsum : ‖vonMangoldtPolyExpSum d N ξ‖ ≤
          ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
        rw [vonMangoldtPolyExpSum_def]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hvM : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤
          (4 * C + 2) * (N : ℝ) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
        · simp [ArithmeticFunction.vonMangoldt_apply_one]; linarith
        · have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
            have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            have hlog2 := Real.log_two_gt_d9
            linarith [Real.log_le_log (by norm_num) h2]
          have hsq : (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
          have habs := (abs_sub_le_iff.mp (hPNT N hN2)).1
          have hdiv : C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ 4 * C * (N : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hCN : 0 ≤ C * (N : ℝ) := by positivity
            nlinarith
          linarith
      calc (N : ℝ)⁻¹ * ‖vonMangoldtPolyExpSum d N ξ‖
          ≤ (N : ℝ)⁻¹ * ((4 * C + 2) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum.trans hvM) (by positivity)
        _ = 4 * C + 2 := by field_simp [hNpos.ne']

theorem continuous_arithMult (d : ℕ) (isPrime : Bool) (N : ℕ) :
    Continuous (arithMult d isPrime N) := by
  cases isPrime
  · change Continuous (polyMult d N)
    have hfun : polyMult d N = fun ξ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ)) := by
      ext ξ; exact polyMult_apply d N ξ
    rw [hfun]; fun_prop
  · change Continuous (vonMangoldtMult d N)
    have hfun : vonMangoldtMult d N = fun ξ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ)) := by
      ext ξ; exact vonMangoldtMult_apply d N ξ
    rw [hfun]; fun_prop

private lemma stdExp_polyPhase_add_int {d : ℕ} (n : ℕ) (ξ : Fin d → ℝ) (ℓ : Fin d → ℤ) :
    CircleMethod.stdExp (polyPhase d (fun j ↦ ξ j + (ℓ j : ℝ)) (n : ℝ)) =
      CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) := by
  have hsum : polyPhase d (fun j ↦ ξ j + (ℓ j : ℝ)) (n : ℝ) =
      polyPhase d ξ (n : ℝ) + ((∑ j : Fin d, (n : ℤ) ^ (j.1 + 1) * ℓ j : ℤ) : ℝ) := by
    simp only [polyPhase_def, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, CircleMethod.stdExp_add]
  have h1 : CircleMethod.stdExp (((∑ j : Fin d, (n : ℤ) ^ (j.1 + 1) * ℓ j : ℤ) : ℝ)) = 1 := by
    rw [CircleMethod.stdExp_def, Complex.ofReal_intCast]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I (∑ j : Fin d, (n : ℤ) ^ (j.1 + 1) * ℓ j)
  rw [h1, mul_one]

theorem arithMult_add_int (d : ℕ) (isPrime : Bool) (N : ℕ) (ξ : Fin d → ℝ) (ℓ : Fin d → ℤ) :
    arithMult d isPrime N (fun j ↦ ξ j + (ℓ j : ℝ)) = arithMult d isPrime N ξ := by
  cases isPrime
  · rw [arithMult_false, arithMult_false, polyMult_eq_inv_mul_polyExpSum,
      polyMult_eq_inv_mul_polyExpSum, polyExpSum_def, polyExpSum_def]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ stdExp_polyPhase_add_int n ξ ℓ
  · rw [arithMult_true, arithMult_true, vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum,
      vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum,
      vonMangoldtPolyExpSum_def, vonMangoldtPolyExpSum_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [stdExp_polyPhase_add_int n ξ ℓ]

/-! ### 3. Canonical Primitive Rational Representation & Gauss-Sum Decay -/

theorem qDen_pos {d : ℕ} (θ : Fin d → ℚ) : 0 < qDen θ := by
  classical
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h := Finset.lcm_eq_zero_iff.mp h0
  obtain ⟨i, _, hi⟩ := h
  exact (θ i).den_nz hi

theorem den_dvd_qDen {d : ℕ} (θ : Fin d → ℚ) (i : Fin d) : (θ i).den ∣ qDen θ :=
  Finset.dvd_lcm (Finset.mem_univ i)

theorem qDen_dvd_of_forall_dvd {d Q : ℕ} {θ : Fin d → ℚ} (h : ∀ i, (θ i).den ∣ Q) :
    qDen θ ∣ Q :=
  Finset.lcm_dvd fun i _ ↦ h i

theorem rat_eq_canonNum_div_qDen {d : ℕ} (θ : Fin d → ℚ) (i : Fin d) :
    (θ i : ℝ) = (canonNum θ i : ℝ) / (qDen θ : ℝ) := by
  have hdvd : (θ i).den ∣ qDen θ := den_dvd_qDen θ i
  have hq : (qDen θ : ℝ) = ((θ i).den : ℝ) * ((qDen θ / (θ i).den : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdiv_pos : 0 < qDen θ / (θ i).den :=
    Nat.div_pos (Nat.le_of_dvd (qDen_pos θ) hdvd) (θ i).pos
  have hdiv_ne : ((qDen θ / (θ i).den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
  have hrat : (θ i : ℝ) = ((θ i).num : ℝ) / ((θ i).den : ℝ) := by
    exact_mod_cast (Rat.num_div_den (θ i)).symm
  rw [hrat, canonNum, hq, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hdiv_ne]

private lemma nat_prime_dvd_finset_prod' {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

theorem canonNum_qDen_primitive {d : ℕ} (θ : Fin d → ℚ) :
    ∀ g : ℕ, g ∣ qDen θ → (∀ j : Fin d, (g : ℤ) ∣ canonNum θ j) → g = 1 := by
  intro g hg hga
  by_contra hg1
  have hg0 : g ≠ 0 := fun h ↦ (qDen_pos θ).ne' (zero_dvd_iff.mp (h ▸ hg))
  let p : ℕ := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpq : p ∣ qDen θ := hpg.trans hg
  let e : ℕ := (qDen θ).factorization p
  have he1 : 1 ≤ e :=
    Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp (qDen_pos θ).ne' hpq)
  have hex : ∃ i : Fin d, p ^ e ∣ (θ i).den := by
    by_contra hall
    push Not at hall
    have hdvd_div : qDen θ ∣ qDen θ / p := by
      refine qDen_dvd_of_forall_dvd fun i ↦ ?_
      have hdiv_pos : 0 < qDen θ / p := Nat.div_pos (Nat.le_of_dvd (qDen_pos θ) hpq) hp.pos
      rw [← Nat.factorization_le_iff_dvd (θ i).den_nz hdiv_pos.ne']
      intro r
      have hfac_div : (qDen θ / p).factorization = (qDen θ).factorization - p.factorization :=
        Nat.factorization_div hpq
      rw [hfac_div, Finsupp.tsub_apply, hp.factorization]
      by_cases hrp : r = p
      · subst hrp
        rw [Finsupp.single_eq_same]
        have hlt : ((θ i).den).factorization p < e := by
          by_contra hge
          push Not at hge
          apply hall i
          have hpow : p ^ e ∣ p ^ (((θ i).den).factorization p) := Nat.pow_dvd_pow p hge
          exact hpow.trans (Nat.ordProj_dvd _ _)
        omega
      · rw [Finsupp.single_eq_of_ne hrp, Nat.sub_zero]
        exact ((Nat.factorization_le_iff_dvd (θ i).den_nz (qDen_pos θ).ne').mpr
          (den_dvd_qDen θ i)) r
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (qDen_pos θ) hpq) hp.pos) hdvd_div
    have hlt := Nat.div_lt_self (qDen_pos θ) hp.one_lt
    omega
  obtain ⟨i, hi⟩ := hex
  have hp_den : p ∣ (θ i).den := (dvd_pow_self p (by omega : e ≠ 0)).trans hi
  have hp_ndvd_quot : ¬ p ∣ qDen θ / (θ i).den := by
    intro hpd
    have hmul : p ^ (e + 1) ∣ qDen θ := by
      rw [pow_succ, ← Nat.mul_div_cancel' (den_dvd_qDen θ i)]
      exact Nat.mul_dvd_mul hi hpd
    have hle := (Nat.factorization_le_iff_dvd (pow_pos hp.pos _).ne' (qDen_pos θ).ne').mpr hmul p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
    change e + 1 ≤ e at hle
    omega
  have hp_num_mul : p ∣ (θ i).num.natAbs * (qDen θ / (θ i).den) := by
    have h1 : (p : ℤ) ∣ canonNum θ i := (Int.natCast_dvd_natCast.mpr hpg).trans (hga i)
    rw [canonNum] at h1
    have h2 : p ∣ ((θ i).num * ((qDen θ / (θ i).den : ℕ) : ℤ)).natAbs :=
      Int.natCast_dvd.mp h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact h2
  have hp_num : p ∣ (θ i).num.natAbs :=
    (hp.dvd_mul.mp hp_num_mul).resolve_right hp_ndvd_quot
  have hp1 : p ∣ 1 := by
    rw [← (θ i).reduced]
    exact Nat.dvd_gcd hp_num hp_den
  exact hp.not_dvd_one hp1

theorem fracRat_mem_unitFracSet {d q : ℕ} (hq : 0 < q) (a : Fin d → ℤ) :
    fracRat q a ∈ unitFracSet d q := by
  have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  refine Finset.mem_image.mpr ⟨fun i ↦ (a i % (q : ℤ)).toNat,
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, ?_⟩
  · have hnn := Int.emod_nonneg (a i) hq0.ne'
    have hlt := Int.emod_lt_of_pos (a i) hq0
    omega
  · funext i
    dsimp only [fracRat]
    congr 1
    have hnn := Int.emod_nonneg (a i) hq0.ne'
    exact_mod_cast Int.toNat_of_nonneg hnn

theorem fracRat_add_div_eq {d q : ℕ} (hq : 0 < q) (a : Fin d → ℤ) (i : Fin d) :
    (fracRat q a i : ℝ) + ((a i / (q : ℤ) : ℤ) : ℝ) = (a i : ℝ) / (q : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hmod : ((a i % (q : ℤ) : ℤ) : ℝ) + (q : ℝ) * ((a i / (q : ℤ) : ℤ) : ℝ) = (a i : ℝ) := by
    have h := Int.emod_add_mul_ediv (a i) (q : ℤ)
    exact_mod_cast h
  dsimp only [fracRat]
  push_cast
  field_simp [hqR]
  linarith

theorem qDen_fracRat_dvd {d q : ℕ} (hq : 0 < q) (a : Fin d → ℤ) :
    qDen (fracRat q a) ∣ q :=
  qDen_dvd_of_forall_dvd fun i ↦ ((mem_unitFracSet hq).mp (fracRat_mem_unitFracSet hq a) i).2.2

theorem norm_arithGaussAt_le_one (d : ℕ) (isPrime : Bool) (θ : Fin d → ℚ) :
    ‖arithGaussAt d isPrime θ‖ ≤ 1 := by
  have hq : 0 < qDen θ := qDen_pos θ
  cases isPrime
  · rw [arithGaussAt, arithGauss_false, polyGaussSum_eq_completePolySum, completePolySum_def,
      norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ r ∈ Finset.range (qDen θ), CircleMethod.stdExp
        (polyPhase d (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ)) (r : ℝ))‖ ≤ (qDen θ : ℝ) := by
      calc _ ≤ ∑ r ∈ Finset.range (qDen θ), ‖CircleMethod.stdExp
              (polyPhase d (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ)) (r : ℝ))‖ :=
            norm_sum_le _ _
        _ = (qDen θ : ℝ) := by simp [CircleMethod.norm_stdExp]
    have hqp : (0 : ℝ) < qDen θ := Nat.cast_pos.mpr hq
    calc (qDen θ : ℝ)⁻¹ * _ ≤ (qDen θ : ℝ)⁻¹ * (qDen θ : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hqp.ne'
  · rw [arithGaussAt, arithGauss_true, primeGaussSum_eq_primeCompletePolySum,
      primeCompletePolySum_def, norm_mul, norm_inv, Complex.norm_natCast]
    have htot : 0 < (qDen θ).totient := Nat.totient_pos.mpr hq
    have htp : (0 : ℝ) < (qDen θ).totient := Nat.cast_pos.mpr htot
    have hcard : ((Finset.range (qDen θ)).filter (fun r ↦ Nat.Coprime r (qDen θ))).card =
        (qDen θ).totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext r; simp [Nat.coprime_comm]
    have hsum : ‖∑ r ∈ (Finset.range (qDen θ)).filter (fun r ↦ Nat.Coprime r (qDen θ)),
        CircleMethod.stdExp
          (polyPhase d (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ)) (r : ℝ))‖ ≤
        ((qDen θ).totient : ℝ) := by
      calc _ ≤ ∑ r ∈ (Finset.range (qDen θ)).filter (fun r ↦ Nat.Coprime r (qDen θ)),
              ‖CircleMethod.stdExp
                (polyPhase d (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ)) (r : ℝ))‖ :=
            norm_sum_le _ _
        _ = ((qDen θ).totient : ℝ) := by simp [CircleMethod.norm_stdExp, hcard]
    calc ((qDen θ).totient : ℝ)⁻¹ * _ ≤ ((qDen θ).totient : ℝ)⁻¹ * ((qDen θ).totient : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ htp.ne'

theorem exists_arithGaussAt_decay (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool) :
    ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ θ : Fin d → ℚ, ‖arithGaussAt d isPrime θ‖ ≤ C * (qDen θ : ℝ) ^ (-σ) := by
  cases isPrime
  · obtain ⟨C, σ, hC, hσ, hbd⟩ := exists_completePolySum_decay d hd
    refine ⟨C, σ, hC, hσ, fun θ ↦ ?_⟩
    rw [arithGaussAt, arithGauss_false, polyGaussSum_eq_completePolySum]
    exact hbd (qDen θ) (canonNum θ) (qDen_pos θ) (canonNum_qDen_primitive θ)
  · obtain ⟨C, σ, hC, hσ, hbd⟩ := exists_primeCompletePolySum_decay d hd
    refine ⟨C, σ, hC, hσ, fun θ ↦ ?_⟩
    rw [arithGaussAt, arithGauss_true, primeGaussSum_eq_primeCompletePolySum]
    exact hbd (qDen θ) (canonNum θ) (qDen_pos θ) (canonNum_qDen_primitive θ)

/-! ### 4. Unified Major-Arc and Minor-Arc Bounds -/

private lemma one_le_log_of_ge_three {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h3 : Real.exp 1 ≤ (N : ℝ) := by
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h3

private lemma log_rpow_div_self_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 3 ≤ N) :
    (Real.log (N : ℝ)) ^ α / (N : ℝ) ≤ (α / Real.exp 1) ^ α := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le (one_le_log_of_ge_three hN)
  have h1 : Real.log ((N : ℝ) ^ (1 / α)) ≤ (N : ℝ) ^ (1 / α) / Real.exp 1 := by
    have hdiv_pos : 0 < (N : ℝ) ^ (1 / α) / Real.exp 1 :=
      div_pos (Real.rpow_pos_of_pos hNp (1 / α)) (Real.exp_pos 1)
    have h2 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (Real.rpow_pos_of_pos hNp (1 / α)).ne' (Real.exp_pos 1).ne',
      Real.log_exp] at h2
    linarith
  rw [Real.log_rpow hNp] at h1
  have h2 : Real.log (N : ℝ) ≤ (α / Real.exp 1) * (N : ℝ) ^ (1 / α) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hα.le
    calc Real.log (N : ℝ) = α * (1 / α * Real.log (N : ℝ)) := by field_simp [hα.ne']
      _ ≤ α * ((N : ℝ) ^ (1 / α) / Real.exp 1) := hmul
      _ = (α / Real.exp 1) * (N : ℝ) ^ (1 / α) := by ring
  have hpow := Real.rpow_le_rpow hlog_pos.le h2 hα.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNp.le,
    one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact (div_le_iff₀ hNp).mpr hpow

/-- Unified major-arc approximation at canonical rationals `θ` for both `polyMult` and
`vonMangoldtMult`. -/
theorem exists_arithMult_majorArc_bound (d : ℕ) (isPrime : Bool) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 3 ≤ N → ∀ (θ : Fin d → ℚ), (qDen θ : ℝ) ≤ (Real.log (N : ℝ)) ^ A →
      ∀ (β : Fin d → ℝ),
        ‖arithMult d isPrime N (fun j ↦ (θ j : ℝ) + β j) -
            arithGaussAt d isPrime θ * contPolyMult d (N : ℝ) β‖ ≤
          C * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) * (Real.log (N : ℝ)) ^ (-B) := by
  cases isPrime
  · let C_log : ℝ := ((A + B) / Real.exp 1) ^ (A + B)
    let C : ℝ := 3 * (2 * Real.pi + 1) * max C_log 1
    refine ⟨C, by positivity, fun N hN θ hqA β ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge_three hN
    have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog_ge1
    have harg : (fun j : Fin d ↦ (θ j : ℝ) + β j) =
        fun j : Fin d ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j := by
      ext j; rw [rat_eq_canonNum_div_qDen θ j]
    rw [arithMult_false, arithGaussAt, arithGauss_false, polyMult_eq_inv_mul_polyExpSum,
      polyGaussSum_eq_completePolySum, contPolyMult_eq_polyOscInt, harg]
    have hfac : ((N : ℂ)⁻¹) * polyExpSum d N (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j) -
        completePolySum d (qDen θ) (canonNum θ) * polyOscInt d (N : ℝ) β =
        ((N : ℂ)⁻¹) * (polyExpSum d N (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j) -
          (N : ℂ) * completePolySum d (qDen θ) (canonNum θ) * polyOscInt d (N : ℝ) β) := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNne]
    rw [hfac, norm_mul, norm_inv, Complex.norm_natCast]
    have hma := norm_polyExpSum_sub_majorArc_le hN1 (qDen_pos θ) (canonNum θ) β
    have hq_le : 2 * (qDen θ : ℝ) + 1 ≤ 3 * (Real.log (N : ℝ)) ^ A := by
      have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ A := Real.one_le_rpow hlog_ge1 hA.le
      linarith
    have hV_le : 1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| ≤
        (2 * Real.pi + 1) * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
      have hVnn : 0 ≤ ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hpi := Real.pi_pos
      nlinarith
    have hlog_div : (Real.log (N : ℝ)) ^ A / (N : ℝ) ≤
        max C_log 1 * (Real.log (N : ℝ)) ^ (-B) := by
      have hAB := log_rpow_div_self_le (by positivity : 0 < A + B) hN
      rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ hNp (by positivity), ← Real.rpow_add hlog_pos]
      have h1 : (Real.log (N : ℝ)) ^ (A + B) ≤ C_log * (N : ℝ) := (div_le_iff₀ hNp).mp hAB
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNp.le)
    calc (N : ℝ)⁻¹ * ‖_‖
        ≤ (N : ℝ)⁻¹ * ((2 * (qDen θ : ℝ) + 1) *
            (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|)) :=
          mul_le_mul_of_nonneg_left hma (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ((3 * (Real.log (N : ℝ)) ^ A) *
            ((2 * Real.pi + 1) * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|))) := by
          gcongr
      _ = 3 * (2 * Real.pi + 1) * ((Real.log (N : ℝ)) ^ A / (N : ℝ)) *
            (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by ring
      _ ≤ 3 * (2 * Real.pi + 1) * (max C_log 1 * (Real.log (N : ℝ)) ^ (-B)) *
            (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
          have hnn : 0 ≤ 1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| :=
            add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
          gcongr
      _ = C * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) * (Real.log (N : ℝ)) ^ (-B) := by
          dsimp only [C]; ring
  · obtain ⟨C, hC, hma⟩ := exists_vonMangoldtPolyExpSum_majorArc_bound d A B hA hB
    refine ⟨C, hC, fun N hN θ hqA β ↦ ?_⟩
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have harg : (fun j : Fin d ↦ (θ j : ℝ) + β j) =
        fun j : Fin d ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j := by
      ext j; rw [rat_eq_canonNum_div_qDen θ j]
    rw [arithMult_true, arithGaussAt, arithGauss_true,
      vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum,
      primeGaussSum_eq_primeCompletePolySum, contPolyMult_eq_polyOscInt, harg]
    have hfac : ((N : ℂ)⁻¹) * vonMangoldtPolyExpSum d N
          (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j) -
        primeCompletePolySum d (qDen θ) (canonNum θ) * polyOscInt d (N : ℝ) β =
        ((N : ℂ)⁻¹) * (vonMangoldtPolyExpSum d N
          (fun j ↦ (canonNum θ j : ℝ) / (qDen θ : ℝ) + β j) -
          (N : ℂ) * primeCompletePolySum d (qDen θ) (canonNum θ) * polyOscInt d (N : ℝ) β) := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNne]
    rw [hfac, norm_mul, norm_inv, Complex.norm_natCast]
    have hbd := hma N (qDen θ) (canonNum θ) β hN (qDen_pos θ) hqA
    calc (N : ℝ)⁻¹ * ‖_‖
        ≤ (N : ℝ)⁻¹ * (C * (N : ℝ) * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) *
            (Real.log (N : ℝ)) ^ (-B)) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) *
            (Real.log (N : ℝ)) ^ (-B) := by field_simp [hNp.ne']

/-- Reduction of a minor-arc condition over canonical rationals `θ ∈ [0, 1)^d` to arbitrary
`(q, a)` as required by `PolyMinorArcs` and `WeylPrimeArcs`. -/
private lemma minorArc_of_rat {d N : ℕ} {Q : ℝ} {ξ : Fin d → ℝ}
    (hmin : ∀ θ : Fin d → ℚ, (∀ i, 0 ≤ θ i ∧ θ i < 1) → (qDen θ : ℝ) ≤ Q →
      ∀ ℓ : Fin d → ℤ, ∃ j : Fin d, Q / (N : ℝ) ^ (j.1 + 1) <
        |ξ j - (θ j : ℝ) - (ℓ j : ℝ)|) :
    ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ Q →
      ∃ j : Fin d, Q / (N : ℝ) ^ (j.1 + 1) < |ξ j - (a j : ℝ) / q| := by
  intro q a hq1 hqQ
  let θ := fracRat q a
  let ℓ : Fin d → ℤ := fun j ↦ a j / (q : ℤ)
  have hθ_bds : ∀ i, 0 ≤ θ i ∧ θ i < 1 := fun i ↦ by
    have h := (mem_unitFracSet hq1).mp (fracRat_mem_unitFracSet hq1 a) i
    exact ⟨h.1, h.2.1⟩
  have hqDen_le : (qDen θ : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq1 (qDen_fracRat_dvd hq1 a))).trans hqQ
  obtain ⟨j, hj⟩ := hmin θ hθ_bds hqDen_le ℓ
  refine ⟨j, ?_⟩
  have heq : ξ j - (θ j : ℝ) - (ℓ j : ℝ) = ξ j - (a j : ℝ) / (q : ℝ) := by
    linarith [fracRat_add_div_eq hq1 a j]
  rwa [← heq]

/-- Unified minor-arc bound at the common threshold `(log N)^M` for both `polyMult` and
`vonMangoldtMult`. -/
theorem exists_arithMult_minorArc_bound (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {B : ℝ} (hB : 0 < B) :
    ∃ (C M : ℝ), 0 < C ∧ 1 ≤ M ∧
      ∀ (N : ℕ), 3 ≤ N → ∀ (ξ : Fin d → ℝ),
        (∀ θ : Fin d → ℚ, (∀ i, 0 ≤ θ i ∧ θ i < 1) →
          (qDen θ : ℝ) ≤ (Real.log (N : ℝ)) ^ M →
          ∀ ℓ : Fin d → ℤ, ∃ j : Fin d,
            (Real.log (N : ℝ)) ^ M / (N : ℝ) ^ (j.1 + 1) <
              |ξ j - (θ j : ℝ) - (ℓ j : ℝ)|) →
        ‖arithMult d isPrime N ξ‖ ≤ C * (Real.log (N : ℝ)) ^ (-B) := by
  cases isPrime
  · obtain ⟨C₀, K₀, δ₀, hC₀, hK₀, hδ₀, hpoly⟩ := exists_polyExpSum_minorArc_bound d hd
    let M : ℝ := max 1 ((B + K₀ + 1) / δ₀)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    let α : ℝ := 1 / (2 * M * (4 : ℝ) ^ d)
    have hα : 0 < α := by positivity
    let N₀ : ℕ := max 3 (Nat.ceil ((1 / α) ^ (2 * M * (4 : ℝ) ^ d)))
    have hN₀_ge3 : 3 ≤ N₀ := le_max_left _ _
    let C : ℝ := max (C₀ * (2 : ℝ) ^ K₀) ((Real.log (N₀ : ℝ)) ^ B)
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
      zero_lt_one.trans_le (one_le_log_of_ge_three hN₀_ge3)
    refine ⟨C, M, by positivity, hM1, fun N hN ξ hmin ↦ ?_⟩
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge_three hN
    have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog_ge1
    by_cases hsmall : N ≤ N₀
    · have h1 : ‖arithMult d false N ξ‖ ≤ 1 := by
        rw [arithMult_false, polyMult_eq_inv_mul_polyExpSum, norm_mul, norm_inv,
          Complex.norm_natCast]
        have hsum : ‖polyExpSum d N ξ‖ ≤ (N : ℝ) := by
          rw [polyExpSum_def]
          calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖CircleMethod.stdExp (polyPhase d ξ (n : ℝ))‖ :=
                norm_sum_le _ _
            _ = (N : ℝ) := by simp [CircleMethod.norm_stdExp, Nat.card_Icc]
        calc (N : ℝ)⁻¹ * ‖polyExpSum d N ξ‖ ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := inv_mul_cancel₀ hNp.ne'
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log hNp (Nat.cast_le.mpr hsmall)
      have hpow_le : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N₀ : ℝ)) ^ B :=
        Real.rpow_le_rpow hlog_pos.le hlog_le hB.le
      have hinv : 1 ≤ (Real.log (N₀ : ℝ)) ^ B * (Real.log (N : ℝ)) ^ (-B) := by
        rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hpow_le
      exact h1.trans (hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · push Not at hsmall
      have hQ1 : 1 ≤ (Real.log (N : ℝ)) ^ M := Real.one_le_rpow hlog_ge1 hMpos.le
      have hQ_le : (Real.log (N : ℝ)) ^ M ≤ (N : ℝ) ^ (1 / (4 : ℝ) ^ d) := by
        have hlog_alpha : Real.log (N : ℝ) ≤ (N : ℝ) ^ α / α := by
          have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp α)
          rw [Real.log_rpow hNp] at h2
          rw [le_div_iff₀ hα]
          linarith
        have hbase : (1 / α) ≤ (N : ℝ) ^ α := by
          have hN_ge : (1 / α) ^ (2 * M * (4 : ℝ) ^ d) ≤ (N : ℝ) := by
            have hceil_le : Nat.ceil ((1 / α) ^ (2 * M * (4 : ℝ) ^ d)) ≤ N₀ := le_max_right _ _
            have h1 : (1 / α) ^ (2 * M * (4 : ℝ) ^ d) ≤ (N₀ : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
            exact h1.trans (by exact_mod_cast hsmall.le)
          have hrp := Real.rpow_le_rpow (by positivity) hN_ge hα.le
          rw [← Real.rpow_mul (by positivity)] at hrp
          have hexp : 2 * M * (4 : ℝ) ^ d * α = 1 := by
            dsimp only [α]; field_simp [hMpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 4) d).ne']
          rwa [hexp, Real.rpow_one] at hrp
        have hlog_2a : Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 * α) := by
          calc Real.log (N : ℝ) ≤ (N : ℝ) ^ α / α := hlog_alpha
            _ = (1 / α) * (N : ℝ) ^ α := by ring
            _ ≤ (N : ℝ) ^ α * (N : ℝ) ^ α := mul_le_mul_of_nonneg_right hbase (by positivity)
            _ = (N : ℝ) ^ (2 * α) := by rw [← Real.rpow_add hNp]; congr 1; ring
        have hpow := Real.rpow_le_rpow hlog_pos.le hlog_2a hMpos.le
        rw [← Real.rpow_mul hNp.le] at hpow
        have hexp : 2 * α * M = 1 / (4 : ℝ) ^ d := by
          dsimp only [α]; field_simp [hMpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 4) d).ne']
        rwa [hexp] at hpow
      have hweyl := hpoly N (by omega) ξ ((Real.log (N : ℝ)) ^ M) hQ1 hQ_le
        (minorArc_of_rat hmin)
      rw [arithMult_false, polyMult_eq_inv_mul_polyExpSum, norm_mul, norm_inv,
        Complex.norm_natCast]
      have h1plus : (1 + Real.log (N : ℝ)) ^ K₀ ≤ (2 : ℝ) ^ K₀ * (Real.log (N : ℝ)) ^ K₀ := by
        rw [← Real.mul_rpow (by norm_num) hlog_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hK₀.le
      have hexp_le : K₀ + M * (-δ₀) ≤ -B := by
        have hM_ge : (B + K₀ + 1) / δ₀ ≤ M := le_max_right _ _
        have hmul : B + K₀ + 1 ≤ M * δ₀ := (div_le_iff₀ hδ₀).mp hM_ge
        linarith
      calc (N : ℝ)⁻¹ * ‖polyExpSum d N ξ‖
          ≤ (N : ℝ)⁻¹ * (C₀ * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K₀ *
              ((Real.log (N : ℝ)) ^ M) ^ (-δ₀)) :=
            mul_le_mul_of_nonneg_left hweyl (by positivity)
        _ = C₀ * (1 + Real.log (N : ℝ)) ^ K₀ * (Real.log (N : ℝ)) ^ (M * (-δ₀)) := by
            rw [← Real.rpow_mul hlog_pos.le]; field_simp [hNp.ne']
        _ ≤ C₀ * ((2 : ℝ) ^ K₀ * (Real.log (N : ℝ)) ^ K₀) *
              (Real.log (N : ℝ)) ^ (M * (-δ₀)) := by gcongr
        _ = (C₀ * (2 : ℝ) ^ K₀) * (Real.log (N : ℝ)) ^ (K₀ + M * (-δ₀)) := by
            rw [Real.rpow_add hlog_pos]; ring
        _ ≤ C * (Real.log (N : ℝ)) ^ (-B) := by
            exact mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_le) (by positivity) (by positivity)
  · obtain ⟨C, M₀, hC, hM₀, hvM⟩ := exists_vonMangoldtPolyExpSum_minorArc_bound d hd B hB
    let M : ℝ := max 1 M₀
    refine ⟨C, M, hC, le_max_left _ _, fun N hN ξ hmin ↦ ?_⟩
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge_three hN
    have hM_le : (Real.log (N : ℝ)) ^ M₀ ≤ (Real.log (N : ℝ)) ^ M :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_right _ _)
    have hmin_M₀ : ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ M₀ →
        ∃ j : Fin d, (Real.log (N : ℝ)) ^ M₀ / (N : ℝ) ^ (j.1 + 1) < |ξ j - (a j : ℝ) / q| := by
      intro q a hq1 hqM₀
      obtain ⟨j, hj⟩ := minorArc_of_rat hmin q a hq1 (hqM₀.trans hM_le)
      refine ⟨j, lt_of_le_of_lt ?_ hj⟩
      exact div_le_div_of_nonneg_right hM_le (by positivity)
    have hbd := hvM N (by omega) ξ hmin_M₀
    rw [arithMult_true, vonMangoldtMult_eq_inv_mul_vonMangoldtPolyExpSum, norm_mul, norm_inv,
      Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖vonMangoldtPolyExpSum d N ξ‖
        ≤ (N : ℝ)⁻¹ * (C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C * (Real.log (N : ℝ)) ^ (-B) := by field_simp [hNp.ne']

/-! ### 5. Ionescu–Wainger Monotonicity, Disjoint Shells & Support Disjointness -/

theorem mem_iwSet_bounds {d N : ℕ} {ρ : ℝ} {θ : Fin d → ℚ} (hθ : θ ∈ iwSet d N ρ) :
    ∀ i : Fin d, 0 ≤ θ i ∧ θ i < 1 := by
  have hθ' : θ ∈ (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d N ρ) := hθ
  obtain ⟨k, _, hθk⟩ := Finset.mem_biUnion.mp hθ'
  have hθk' : θ ∈ ((largePrimes N ρ).powersetCard k).biUnion (blockFreqs d (iwPrimeSystem N ρ)) :=
    hθk
  obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk'
  have hSP : S ⊆ (iwPrimeSystem N ρ).P := (Finset.mem_powersetCard.mp hS).1
  have hmem_u : θ ∈ unitFracSet d ((iwPrimeSystem N ρ).blockMod S) := (Finset.mem_filter.mp hθS).1
  intro i
  have hi := (mem_unitFracSet ((iwPrimeSystem N ρ).blockMod_pos hSP)).mp hmem_u i
  exact ⟨hi.1, hi.2.1⟩

theorem iwSet_one (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : iwSet d 1 ρ = {0} := by
  ext θ
  rw [Finset.mem_singleton]
  constructor
  · intro hθ
    have hθ' : θ ∈ (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d 1 ρ) := hθ
    obtain ⟨k, _, hθk⟩ := Finset.mem_biUnion.mp hθ'
    have hθk' : θ ∈ ((largePrimes 1 ρ).powersetCard k).biUnion
        (blockFreqs d (iwPrimeSystem 1 ρ)) := hθk
    obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk'
    have hSP : S ⊆ largePrimes 1 ρ := (Finset.mem_powersetCard.mp hS).1
    have hcut : iwCutoff 1 ρ = 1 := by
      change Nat.floor (((1 : ℕ) : ℝ) ^ (ρ / 4)) = 1
      simp
    have hlarge_empty : largePrimes 1 ρ = ∅ := by
      ext p
      change p ∈ (Finset.Icc (iwCutoff 1 ρ + 1) 1).filter Nat.Prime ↔ p ∈ (∅ : Finset ℕ)
      rw [hcut]; simp
    have hSempty : S = ∅ := Finset.subset_empty.mp (hlarge_empty ▸ hSP)
    have hsmall1 : smallPrimeMod 1 ρ = 1 := by
      change ∏ p ∈ (Finset.Icc 1 (iwCutoff 1 ρ)).filter Nat.Prime, p ^ Nat.log p 1 = 1
      rw [hcut]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact absurd hle (not_le.mpr hpr.one_lt)
    have hmod1 : (iwPrimeSystem 1 ρ).blockMod S = 1 := by
      change smallPrimeMod 1 ρ * ∏ p ∈ S, primePowMod 1 p = 1
      rw [hsmall1, hSempty]; simp
    have hmem_u : θ ∈ unitFracSet d 1 := hmod1 ▸ (Finset.mem_filter.mp hθS).1
    funext i
    obtain ⟨h0, hlt, hd1⟩ := (mem_unitFracSet zero_lt_one).mp hmem_u i
    have hden1 : (θ i).den = 1 := Nat.eq_one_of_dvd_one hd1
    have hrat : θ i = ((θ i).num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (θ i)]
      rw [hden1, Nat.cast_one, div_one]
    have hnum_nn : 0 ≤ (θ i).num := Rat.num_nonneg.mpr h0
    have hnum_lt : (θ i).num < 1 := by
      have : ((θ i).num : ℚ) < (1 : ℤ) := by simpa using hrat ▸ hlt
      exact Int.cast_lt.mp this
    have hnum0 : (θ i).num = 0 := by omega
    rw [hrat, hnum0, Int.cast_zero]; rfl
  · rintro rfl
    exact mem_iwSet_of_denom_le hρ (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
      (q := 1) le_rfl le_rfl (fun _ ↦ by simp)

/-- Monotonicity of Ionescu–Wainger frequency sets `U_{N₁}^ρ ⊆ U_{N₂}^ρ` for `1 ≤ N₁ ≤ N₂`. -/
theorem iwSet_mono {d N₁ N₂ : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (_hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂) :
    iwSet d N₁ ρ ⊆ iwSet d N₂ ρ := by
  classical
  intro θ hθ
  have hθ' : θ ∈ (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d N₁ ρ) := hθ
  obtain ⟨k, hk, hθk⟩ := Finset.mem_biUnion.mp hθ'
  have hk_le : k ≤ iwMaxLayer ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hθk' : θ ∈ ((largePrimes N₁ ρ).powersetCard k).biUnion
      (blockFreqs d (iwPrimeSystem N₁ ρ)) := hθk
  obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk'
  have hSP : S ⊆ largePrimes N₁ ρ := (Finset.mem_powersetCard.mp hS).1
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hcut_le : iwCutoff N₁ ρ ≤ iwCutoff N₂ ρ := by
    change Nat.floor ((N₁ : ℝ) ^ (ρ / 4)) ≤ Nat.floor ((N₂ : ℝ) ^ (ρ / 4))
    exact Nat.floor_mono
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity))
  let S' : Finset ℕ := S.filter fun p ↦ iwCutoff N₂ ρ + 1 ≤ p
  have hS'P : S' ⊆ (iwPrimeSystem N₂ ρ).P := fun p hp ↦ by
    have hpS := (Finset.mem_filter.mp hp).1
    have hp_gt := (Finset.mem_filter.mp hp).2
    have hpL1 : p ∈ (Finset.Icc (iwCutoff N₁ ρ + 1) N₁).filter Nat.Prime := hSP hpS
    have hpr := (Finset.mem_filter.mp hpL1).2
    have hp_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpL1).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_gt, hp_le.trans hle⟩, hpr⟩
  have hS'card : S'.card ≤ iwMaxLayer ρ :=
    ((Finset.card_filter_le _ _).trans_eq hScard).trans hk_le
  have hmod₁_pos : 0 < (iwPrimeSystem N₁ ρ).blockMod S := (iwPrimeSystem N₁ ρ).blockMod_pos hSP
  have hmod₂_pos : 0 < (iwPrimeSystem N₂ ρ).blockMod S' := (iwPrimeSystem N₂ ρ).blockMod_pos hS'P
  have hdvd : (iwPrimeSystem N₁ ρ).blockMod S ∣ (iwPrimeSystem N₂ ρ).blockMod S' := by
    rw [← Nat.factorization_le_iff_dvd hmod₁_pos.ne' hmod₂_pos.ne']
    intro p
    by_cases hp : p ∈ ((iwPrimeSystem N₁ ρ).blockMod S).primeFactors
    · have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ (iwPrimeSystem N₁ ρ).blockMod S := Nat.dvd_of_mem_primeFactors hp
      have hfac1 : ((iwPrimeSystem N₁ ρ).blockMod S).factorization p ≤ Nat.log p N₁ := by
        have hsmall_ne : smallPrimeMod N₁ ρ ≠ 0 := (iwPrimeSystem N₁ ρ).hQ₀.ne'
        have hS_ne : (∏ q ∈ S, primePowMod N₁ q) ≠ 0 :=
          (Finset.prod_pos fun q hq ↦ (iwPrimeSystem N₁ ρ).q_pos (hSP hq)).ne'
        have hfac_add : ((iwPrimeSystem N₁ ρ).blockMod S).factorization p =
            (smallPrimeMod N₁ ρ).factorization p +
              (∏ q ∈ S, primePowMod N₁ q).factorization p := by
          change (smallPrimeMod N₁ ρ * ∏ q ∈ S, primePowMod N₁ q).factorization p = _
          rw [Nat.factorization_mul hsmall_ne hS_ne, Finsupp.add_apply]
        rw [hfac_add]
        by_cases hcut : p ≤ iwCutoff N₁ ρ
        · have hndvd_S : (∏ q ∈ S, primePowMod N₁ q).factorization p = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
            obtain ⟨q, hqS, hpq⟩ := nat_prime_dvd_finset_prod' hpr h
            have hqL1 : q ∈ (Finset.Icc (iwCutoff N₁ ρ + 1) N₁).filter Nat.Prime := hSP hqS
            have hq_gt : iwCutoff N₁ ρ + 1 ≤ q :=
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hqL1).1).1
            have hqpr := (Finset.mem_filter.mp hqL1).2
            have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
            omega
          rw [hndvd_S, add_zero]
          have hsmall_fac : (smallPrimeMod N₁ ρ).factorization p = Nat.log p N₁ := by
            have hp_mem : p ∈ (Finset.Icc 1 (iwCutoff N₁ ρ)).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hcut⟩, hpr⟩
            have hprod_eq : smallPrimeMod N₁ ρ = p ^ Nat.log p N₁ *
                ∏ q ∈ ((Finset.Icc 1 (iwCutoff N₁ ρ)).filter Nat.Prime).erase p,
                  q ^ Nat.log q N₁ := (Finset.mul_prod_erase _ _ hp_mem).symm
            have hrest_pos : 0 < ∏ q ∈ ((Finset.Icc 1 (iwCutoff N₁ ρ)).filter Nat.Prime).erase p,
                q ^ Nat.log q N₁ :=
              Finset.prod_pos fun q hq ↦
                pow_pos (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.pos _
            rw [hprod_eq, Nat.factorization_mul (pow_pos hpr.pos _).ne' hrest_pos.ne',
              Finsupp.add_apply, hpr.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_, add_zero]
            obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod' hpr h
            have hqne := (Finset.mem_erase.mp hq).1
            have hqpr := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
            exact hqne ((Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)).symm
          exact hsmall_fac.le
        · have hndvd_small : (smallPrimeMod N₁ ρ).factorization p = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
            obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod' hpr h
            have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
            have hqpr := (Finset.mem_filter.mp hq).2
            have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
            omega
          rw [hndvd_small, zero_add]
          have hpdvd_S : p ∣ ∏ q ∈ S, primePowMod N₁ q := by
            have h1 : p ∣ smallPrimeMod N₁ ρ ∨ p ∣ ∏ q ∈ S, primePowMod N₁ q :=
              hpr.dvd_mul.mp hpdvd
            exact h1.resolve_left fun h ↦ by
              have hpos := Nat.Prime.factorization_pos_of_dvd hpr hsmall_ne h
              omega
          obtain ⟨q, hqS, hpq⟩ := nat_prime_dvd_finset_prod' hpr hpdvd_S
          have hqL1 : q ∈ (Finset.Icc (iwCutoff N₁ ρ + 1) N₁).filter Nat.Prime := hSP hqS
          have hqpr := (Finset.mem_filter.mp hqL1).2
          have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
          subst hp_eq_q
          have hp_leN₁ : p ≤ N₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqL1).1).2
          have hprod_eq : ∏ q ∈ S, primePowMod N₁ q =
              primePowMod N₁ p * ∏ q ∈ S.erase p, primePowMod N₁ q :=
            (Finset.mul_prod_erase _ _ hqS).symm
          have hrest_pos : 0 < ∏ q ∈ S.erase p, primePowMod N₁ q :=
            Finset.prod_pos fun q hq ↦
              (iwPrimeSystem N₁ ρ).q_pos (hSP (Finset.mem_erase.mp hq).2)
          have hpp_ne : primePowMod N₁ p ≠ 0 := ((iwPrimeSystem N₁ ρ).q_pos (hSP hqS)).ne'
          have hrest_fac : (∏ q ∈ S.erase p, primePowMod N₁ q).factorization p = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
            obtain ⟨r, hr, hpr'⟩ := nat_prime_dvd_finset_prod' hpr h
            have hrne := (Finset.mem_erase.mp hr).1
            have hrpr := (iwPrimeSystem N₁ ρ).hprime r (hSP (Finset.mem_erase.mp hr).2)
            exact hrne ((Nat.prime_dvd_prime_iff_eq hpr hrpr).mp (hpr.dvd_of_dvd_pow hpr')).symm
          rw [hprod_eq, Nat.factorization_mul hpp_ne hrest_pos.ne', Finsupp.add_apply,
            hrest_fac, add_zero]
          change (p ^ max 1 (Nat.log p N₁)).factorization p ≤ Nat.log p N₁
          rw [hpr.factorization_pow, Finsupp.single_eq_same]
          have hlog1 : 1 ≤ Nat.log p N₁ :=
            Nat.le_log_of_pow_le hpr.one_lt (by simpa using hp_leN₁)
          exact max_le hlog1 le_rfl
      have hp_dvd2 : p ^ Nat.log p N₁ ∣ (iwPrimeSystem N₂ ρ).blockMod S' := by
        have hlog_mono : Nat.log p N₁ ≤ Nat.log p N₂ := Nat.log_mono_right hle
        by_cases hcut2 : p ≤ iwCutoff N₂ ρ
        · have hp_small2 : p ∈ (Finset.Icc 1 (iwCutoff N₂ ρ)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hcut2⟩, hpr⟩
          have hd_small : p ^ Nat.log p N₂ ∣ smallPrimeMod N₂ ρ :=
            Finset.dvd_prod_of_mem (fun q ↦ q ^ Nat.log q N₂) hp_small2
          exact ((Nat.pow_dvd_pow p hlog_mono).trans hd_small).trans (dvd_mul_right _ _)
        · have hpS' : p ∈ S' := by
            have hpdvd_S : p ∣ ∏ q ∈ S, primePowMod N₁ q := by
              have h1 : p ∣ smallPrimeMod N₁ ρ ∨ p ∣ ∏ q ∈ S, primePowMod N₁ q :=
                hpr.dvd_mul.mp hpdvd
              exact h1.resolve_left fun h ↦ by
                obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod' hpr h
                have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
                have hqpr := (Finset.mem_filter.mp hq).2
                have heq : p = q :=
                  (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
                omega
            obtain ⟨q, hqS, hpq⟩ := nat_prime_dvd_finset_prod' hpr hpdvd_S
            have hqpr := (iwPrimeSystem N₁ ρ).hprime q (hSP hqS)
            have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
            exact Finset.mem_filter.mpr ⟨heq ▸ hqS, by omega⟩
          have hd1 : p ^ Nat.log p N₁ ∣ primePowMod N₂ p :=
            Nat.pow_dvd_pow p (hlog_mono.trans (le_max_right _ _))
          exact (hd1.trans (Finset.dvd_prod_of_mem _ hpS')).trans (dvd_mul_left _ _)
      have hfac2 := (Nat.factorization_le_iff_dvd (pow_pos hpr.pos _).ne' hmod₂_pos.ne').mpr
        hp_dvd2 p
      rw [hpr.factorization_pow, Finsupp.single_eq_same] at hfac2
      exact hfac1.trans hfac2
    · have h0 : ((iwPrimeSystem N₁ ρ).blockMod S).factorization p = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        exact hp (Nat.support_factorization _ ▸ hmem)
      rw [h0]; exact Nat.zero_le _
  have hθ_u : θ ∈ unitFracSet d ((iwPrimeSystem N₂ ρ).blockMod S') :=
    unitFracSet_subset_of_dvd hmod₁_pos hmod₂_pos hdvd (Finset.mem_filter.mp hθS).1
  rw [unitFracSet_blockMod_eq_biUnion (iwPrimeSystem N₂ ρ) hS'P] at hθ_u
  obtain ⟨T, hTS', hθT⟩ := Finset.mem_biUnion.mp hθ_u
  have hTS'' : T ⊆ S' := Finset.mem_powerset.mp hTS'
  have hTcard : T.card ≤ iwMaxLayer ρ := (Finset.card_le_card hTS'').trans hS'card
  exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hTcard),
    Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTS''.trans hS'P, rfl⟩, hθT⟩⟩

theorem iwShell_subset_iwSet (d : ℕ) (ρ : ℝ) (s : ℕ) :
    iwShell d ρ s ⊆ iwSet d (2 ^ s) ρ := by
  dsimp only [iwShell]
  split_ifs with hs
  · subst hs; simp
  · exact Finset.sdiff_subset

theorem iwShell_disjoint (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Pairwise fun s₁ s₂ ↦ Disjoint (iwShell d ρ s₁) (iwShell d ρ s₂) := by
  intro s₁ s₂ hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro θ hθ₁ hθ₂
  have hs₂ : s₂ ≠ 0 := by omega
  have hmem₁ : θ ∈ iwSet d (2 ^ s₁) ρ := iwShell_subset_iwSet d ρ s₁ hθ₁
  have hsub : iwSet d (2 ^ s₁) ρ ⊆ iwSet d (2 ^ (s₂ - 1)) ρ :=
    iwSet_mono hρ (Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hnot : θ ∉ iwSet d (2 ^ (s₂ - 1)) ρ := by
    simp only [iwShell, hs₂, ↓reduceIte, Finset.mem_sdiff] at hθ₂
    exact hθ₂.2
  exact hnot (hsub hmem₁)

theorem iwSet_pow_two_eq_biUnion_iwShell (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℕ) :
    iwSet d (2 ^ S) ρ = (Finset.range (S + 1)).biUnion (iwShell d ρ) := by
  induction S with
  | zero => simp [iwShell]
  | succ S ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    have hsub : iwSet d (2 ^ S) ρ ⊆ iwSet d (2 ^ (S + 1)) ρ :=
      iwSet_mono hρ (Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hsh : iwShell d ρ (S + 1) = iwSet d (2 ^ (S + 1)) ρ \ iwSet d (2 ^ S) ρ := by
      simp [iwShell]
    rw [hsh, Finset.sdiff_union_of_subset hsub]

theorem iwShell_denom_gt {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {s : ℕ} (hs : 1 ≤ s)
    {θ : Fin d → ℚ} (hθ : θ ∈ iwShell d ρ s) : 2 ^ (s - 1) < qDen θ := by
  have hs0 : s ≠ 0 := by omega
  simp only [iwShell, hs0, ↓reduceIte, Finset.mem_sdiff] at hθ
  by_contra hle
  push Not at hle
  have hbds := mem_iwSet_bounds hθ.1
  exact hθ.2 (mem_iwSet_of_denom_le hρ (fun i ↦ (hbds i).1) (fun i ↦ (hbds i).2)
    (qDen_pos θ) hle (den_dvd_qDen θ))

theorem exists_iwSet_qDen_bound (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_exp : ℝ≥0, 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ θ ∈ iwSet d N ρ,
        (qDen θ : ℝ) ≤ Real.exp ((C_exp : ℝ) * (N : ℝ) ^ ρ) := by
  obtain ⟨C_exp, hC_pos, hbd⟩ := exists_iwSet_denom_bound hρ
  refine ⟨C_exp, hC_pos, fun N hN θ hθ ↦ ?_⟩
  have hθ' : θ ∈ (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d N ρ) := hθ
  obtain ⟨k, hk, hθk⟩ := Finset.mem_biUnion.mp hθ'
  have hk_le : k ≤ iwMaxLayer ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hθk' : θ ∈ ((largePrimes N ρ).powersetCard k).biUnion
      (blockFreqs d (iwPrimeSystem N ρ)) := hθk
  obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk'
  have hSP : S ⊆ largePrimes N ρ := (Finset.mem_powersetCard.mp hS).1
  have hScard : S.card ≤ iwMaxLayer ρ := ((Finset.mem_powersetCard.mp hS).2).le.trans hk_le
  have hmem_u : θ ∈ unitFracSet d ((iwPrimeSystem N ρ).blockMod S) := (Finset.mem_filter.mp hθS).1
  have hdvd : qDen θ ∣ (iwPrimeSystem N ρ).blockMod S :=
    qDen_dvd_of_forall_dvd fun i ↦
      ((mem_unitFracSet ((iwPrimeSystem N ρ).blockMod_pos hSP)).mp hmem_u i).2.2
  have hle : (qDen θ : ℝ) ≤ ((iwPrimeSystem N ρ).blockMod S : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd ((iwPrimeSystem N ρ).blockMod_pos hSP) hdvd)
  exact hle.trans (hbd N hN S hSP hScard)

theorem exists_arithGaussAt_iwShell_decay (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ (s : ℕ) (θ : Fin d → ℚ), θ ∈ iwShell d ρ s →
        ‖arithGaussAt d isPrime θ‖ ≤ C * (2 : ℝ) ^ (-σ * (s : ℝ)) := by
  obtain ⟨C₀, σ, hC₀, hσ, hdec⟩ := exists_arithGaussAt_decay d hd isPrime
  refine ⟨max (C₀ * (2 : ℝ) ^ σ) 1, σ, by positivity, hσ, fun s θ hθ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    exact (norm_arithGaussAt_le_one d isPrime θ).trans (le_max_right _ _)
  · have hqgt : 2 ^ (s - 1) < qDen θ := iwShell_denom_gt hρ hs hθ
    have hq_ge : ((2 : ℝ) ^ (s - 1)) ≤ (qDen θ : ℝ) := by exact_mod_cast hqgt.le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s - 1) := by positivity
    have hpow : (qDen θ : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ (s - 1)) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos h2pos hq_ge (neg_nonpos.mpr hσ.le)
    have hpow_eq : ((2 : ℝ) ^ (s - 1)) ^ (-σ) = (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (s : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs, Nat.cast_one]
      rw [hcast]; ring
    calc ‖arithGaussAt d isPrime θ‖
        ≤ C₀ * (qDen θ : ℝ) ^ (-σ) := hdec θ
      _ ≤ C₀ * (((2 : ℝ) ^ σ) * (2 : ℝ) ^ (-σ * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hpow_eq) hC₀.le
      _ = (C₀ * (2 : ℝ) ^ σ) * (2 : ℝ) ^ (-σ * (s : ℝ)) := by ring
      _ ≤ max (C₀ * (2 : ℝ) ^ σ) 1 * (2 : ℝ) ^ (-σ * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### 6. Separation and Exact Multiplication of `smoothBump` Sums -/

/-- Any two distinct rationals `θ₁, θ₂ ∈ [0, 1)^d` are separated modulo `ℤ^d` by at least
`1 / (qDen θ₁ * qDen θ₂)`. -/
theorem rat_separated_mod_int {d : ℕ} {θ₁ θ₂ : Fin d → ℚ}
    (h₁ : ∀ i, 0 ≤ θ₁ i ∧ θ₁ i < 1) (h₂ : ∀ i, 0 ≤ θ₂ i ∧ θ₂ i < 1)
    (hne : θ₁ ≠ θ₂) (ℓ : Fin d → ℤ) :
    ∃ i : Fin d, (1 : ℝ) / ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)) ≤
      |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)| := by
  let Q : ℕ := qDen θ₁ * qDen θ₂
  have hQ : 0 < Q := Nat.mul_pos (qDen_pos θ₁) (qDen_pos θ₂)
  have hu₁ : θ₁ ∈ unitFracSet d Q := (mem_unitFracSet hQ).mpr fun i ↦
    ⟨(h₁ i).1, (h₁ i).2, (den_dvd_qDen θ₁ i).trans (dvd_mul_right _ _)⟩
  have hu₂ : θ₂ ∈ unitFracSet d Q := (mem_unitFracSet hQ).mpr fun i ↦
    ⟨(h₂ i).1, (h₂ i).2, (den_dvd_qDen θ₂ i).trans (dvd_mul_left _ _)⟩
  simpa [Q, Nat.cast_mul] using unitFracSet_separated hQ hu₁ hu₂ hne ℓ

private lemma periodize_one_eq_single {d : ℕ} {m : (Fin d → ℝ) → ℂ} {r : ℝ}
    (_hr : 0 < r) (hr4 : 2 * r ≤ 1)
    (hsupp : ∀ ξ, (∃ i, r ≤ |ξ i|) → m ξ = 0)
    (y : Fin d → ℝ) (ℓ₀ : Fin d → ℤ) (hnear : ∀ i, |y i - (ℓ₀ i : ℝ)| < r) :
    periodize 1 m y = m (fun i ↦ y i - (ℓ₀ i : ℝ)) := by
  change ∑' ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) = _
  rw [tsum_eq_single ℓ₀]
  · simp
  · intro ℓ hne
    obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ ℓ₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    refine hsupp _ ⟨i, ?_⟩
    have h1 : (1 : ℝ) ≤ |(ℓ i : ℝ) - (ℓ₀ i : ℝ)| := by
      have : (1 : ℤ) ≤ |ℓ i - ℓ₀ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
      exact_mod_cast this
    have htri : |(ℓ i : ℝ) - (ℓ₀ i : ℝ)| ≤ |y i - (ℓ i : ℝ)| + |y i - (ℓ₀ i : ℝ)| := by
      have heq : (ℓ i : ℝ) - (ℓ₀ i : ℝ) = (y i - (ℓ₀ i : ℝ)) - (y i - (ℓ i : ℝ)) := by ring
      rw [heq]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    simp only [Nat.cast_one, div_one]
    linarith [hnear i]

private lemma periodize_one_eq_zero_of_forall_far {d : ℕ} {m : (Fin d → ℝ) → ℂ} {r : ℝ}
    (hsupp : ∀ ξ, (∃ i, r ≤ |ξ i|) → m ξ = 0)
    (y : Fin d → ℝ) (hfar : ∀ ℓ : Fin d → ℤ, ∃ i, r ≤ |y i - (ℓ i : ℝ)|) :
    periodize 1 m y = 0 := by
  change ∑' ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) = 0
  simp only [Nat.cast_one, div_one]
  have hzero : ∀ ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ)) = 0 := fun ℓ ↦ by
    obtain ⟨i, hi⟩ := hfar ℓ
    exact hsupp _ ⟨i, hi⟩
  simp only [hzero, tsum_zero]

/-- Pointwise norm bound on a separated linear combination of `periodize 1 (smoothBump d r)`. -/
theorem norm_sum_periodize_smoothBump_le {d : ℕ} {Θ : Finset (Fin d → ℚ)} {r : ℝ}
    (hr : 0 < r) (hr4 : 4 * r ≤ 1)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → ∀ ℓ : Fin d → ℤ,
      ∃ i : Fin d, 4 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|)
    (c : (Fin d → ℚ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ θ ∈ Θ, ‖c θ‖ ≤ B)
    (ξ : Fin d → ℝ) :
    ‖∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ B := by
  by_cases hex : ∃ θ₀ ∈ Θ, ∃ ℓ₀ : Fin d → ℤ, ∀ i, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * r
  · obtain ⟨θ₀, hθ₀, ℓ₀, hnear⟩ := hex
    have hsum_single :
        ∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) =
          c θ₀ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ₀ i : ℝ)) := by
      refine Finset.sum_eq_single θ₀ (fun θ hθ hne ↦ ?_) (fun h ↦ absurd hθ₀ h)
      have hfar : ∀ ℓ : Fin d → ℤ, ∃ i, 2 * r ≤ |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| := by
        intro ℓ
        obtain ⟨i, hi⟩ := hsep θ₀ hθ₀ θ hθ hne.symm (fun j ↦ ℓ j - ℓ₀ j)
        refine ⟨i, ?_⟩
        have htri : |(θ₀ i : ℝ) - (θ i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ)| ≤
            |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| + |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| := by
          have heq : (θ₀ i : ℝ) - (θ i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ) =
              (ξ i - (θ i : ℝ) - (ℓ i : ℝ)) - (ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
            push_cast; ring
          rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
        linarith [hnear i]
      rw [periodize_one_eq_zero_of_forall_far (fun _ h ↦ smoothBump_eq_zero hr h) _ hfar,
        mul_zero]
    rw [hsum_single, periodize_one_eq_single (by positivity : 0 < 2 * r) (by linarith)
      (fun _ h ↦ smoothBump_eq_zero hr h) _ ℓ₀ hnear, norm_mul]
    exact (mul_le_mul (hc θ₀ hθ₀) (norm_smoothBump_le_one d r _) (norm_nonneg _) hB).trans_eq
      (mul_one B)
  · push Not at hex
    have hzero : ∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun θ hθ ↦ ?_
      rw [periodize_one_eq_zero_of_forall_far (fun _ h ↦ smoothBump_eq_zero hr h) _ (hex θ hθ),
        mul_zero]
    rw [hzero, norm_zero]; exact hB

/-- Exact algebraic multiplication of a weighted `smoothBump d r₂` sum by a narrower symbol `m`
supported in `(-r₂, r₂)^d` over a `4 r₂`-separated rational set `Θ`. -/
theorem sum_periodize_smoothBump_mul_eq_inter {d : ℕ} {Θ Θ₁ Θ₂ : Finset (Fin d → ℚ)}
    (h₁ : Θ₁ ⊆ Θ) (h₂ : Θ₂ ⊆ Θ) {r₂ : ℝ} (hr₂ : 0 < r₂) (hr4 : 4 * r₂ ≤ 1)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → ∀ ℓ : Fin d → ℤ,
      ∃ i : Fin d, 4 * r₂ ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|)
    (c : (Fin d → ℚ) → ℂ) {m : (Fin d → ℝ) → ℂ}
    (hm : ∀ ξ, (∃ i, r₂ ≤ |ξ i|) → m ξ = 0)
    (ξ : Fin d → ℝ) :
    (∑ θ ∈ Θ₁, c θ * periodize 1 (smoothBump d r₂) (fun i ↦ ξ i - (θ i : ℝ))) *
        (∑ θ ∈ Θ₂, periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))) =
      ∑ θ ∈ Θ₁ ∩ Θ₂, c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)) := by
  classical
  rw [Finset.sum_mul]
  have hterm : ∀ θ₁ ∈ Θ₁,
      (c θ₁ * periodize 1 (smoothBump d r₂) (fun i ↦ ξ i - (θ₁ i : ℝ))) *
          (∑ θ₂ ∈ Θ₂, periodize 1 m (fun i ↦ ξ i - (θ₂ i : ℝ))) =
        if θ₁ ∈ Θ₂ then c θ₁ * periodize 1 m (fun i ↦ ξ i - (θ₁ i : ℝ)) else 0 := by
    intro θ₁ hθ₁
    rw [Finset.mul_sum]
    have hkill : ∀ θ₂ ∈ Θ₂, θ₂ ≠ θ₁ →
        (c θ₁ * periodize 1 (smoothBump d r₂) (fun i ↦ ξ i - (θ₁ i : ℝ))) *
          periodize 1 m (fun i ↦ ξ i - (θ₂ i : ℝ)) = 0 := by
      intro θ₂ hθ₂ hne
      by_cases hex : ∃ ℓ₂ : Fin d → ℤ, ∀ i, |ξ i - (θ₂ i : ℝ) - (ℓ₂ i : ℝ)| < r₂
      · obtain ⟨ℓ₂, hnear₂⟩ := hex
        have hfar₁ : ∀ ℓ₁ : Fin d → ℤ, ∃ i, 2 * r₂ ≤ |ξ i - (θ₁ i : ℝ) - (ℓ₁ i : ℝ)| := by
          intro ℓ₁
          obtain ⟨i, hi⟩ := hsep θ₁ (h₁ hθ₁) θ₂ (h₂ hθ₂) hne.symm (fun j ↦ ℓ₂ j - ℓ₁ j)
          refine ⟨i, ?_⟩
          have htri : |(θ₁ i : ℝ) - (θ₂ i : ℝ) - ((ℓ₂ i - ℓ₁ i : ℤ) : ℝ)| ≤
              |ξ i - (θ₁ i : ℝ) - (ℓ₁ i : ℝ)| + |ξ i - (θ₂ i : ℝ) - (ℓ₂ i : ℝ)| := by
            have heq : (θ₁ i : ℝ) - (θ₂ i : ℝ) - ((ℓ₂ i - ℓ₁ i : ℤ) : ℝ) =
                (ξ i - (θ₂ i : ℝ) - (ℓ₂ i : ℝ)) - (ξ i - (θ₁ i : ℝ) - (ℓ₁ i : ℝ)) := by
              push_cast; ring
            rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
          linarith [hnear₂ i]
        rw [periodize_one_eq_zero_of_forall_far (fun _ h ↦ smoothBump_eq_zero hr₂ h) _ hfar₁,
          mul_zero, zero_mul]
      · push Not at hex
        rw [periodize_one_eq_zero_of_forall_far hm _ hex, mul_zero]
    by_cases hmem : θ₁ ∈ Θ₂
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single θ₁ hkill (fun h ↦ absurd hmem h)]
      by_cases hex : ∃ ℓ₀ : Fin d → ℤ, ∀ i, |ξ i - (θ₁ i : ℝ) - (ℓ₀ i : ℝ)| < r₂
      · obtain ⟨ℓ₀, hnear⟩ := hex
        have hnear2 : ∀ i, |ξ i - (θ₁ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * r₂ := fun i ↦ by
          linarith [hnear i]
        have hper1 : periodize 1 (smoothBump d r₂) (fun i ↦ ξ i - (θ₁ i : ℝ)) = 1 := by
          rw [periodize_one_eq_single (by positivity : 0 < 2 * r₂) (by linarith)
            (fun _ h ↦ smoothBump_eq_zero hr₂ h) _ ℓ₀ hnear2]
          exact smoothBump_eq_one hr₂ fun i _ ↦ abs_le.mp (hnear i).le
        rw [hper1, mul_one]
      · push Not at hex
        rw [periodize_one_eq_zero_of_forall_far hm _ hex, mul_zero, mul_zero]
    · simp only [hmem, ↓reduceIte]
      exact Finset.sum_eq_zero fun θ₂ hθ₂ ↦ hkill θ₂ hθ₂ (fun heq ↦ hmem (heq ▸ hθ₂))
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

end MeasureTheory.PolyArcBridge
